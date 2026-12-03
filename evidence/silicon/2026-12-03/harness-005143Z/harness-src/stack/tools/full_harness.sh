#!/usr/bin/env bash
# full_harness.sh - the whole TAMGARUN verification pipeline in one sequential run, ON THE A8 (native, silicon mode).
# Device: Samsung Galaxy A8 SM-A530F, Exynos 7885 (cpu0-5 Cortex-A53, cpu6-7 Cortex-A73). Nothing here runs on the
# x86-64 build host: the harness refuses to start unless uname -m is aarch64 (see `./stack.sh full`).
#
# Input: the bundle from tools/make_harness_bundle.sh, unpacked on the device, e.g.
#   mkdir -p /root/tamgarun-harness && cd /root/tamgarun-harness && zstd -dc harness-bundle.tar.zst | tar xf -
#   layout: stack/ (this tree), owner/ufa_baremetal/ (owner K-check auditor), eecct/controls/ (EEC-CT controls),
#           MANIFEST.sha256 (every file), BUNDLE_INFO.txt; host-built reference hashes in stack/build/harness-ref/.
# Start detached (survives a dropped tunnel):
#   cd /root/tamgarun-harness/stack && setsid nohup bash tools/full_harness.sh > /root/harness-full.out 2>&1 &
#
# Output: /root/harness/<UTC stamp>/  one log per step (NN-<step>.log), steps.tsv, SUMMARY.txt (table: step, core,
# exit, status, result lines, pass, fail, wall time, note) and SUMMARY.sha256 (sha256 of every file in the run dir,
# work/ excluded). The evidence graph is NOT updated by this script; that is the lead's step.
# Every step runs even when an earlier one failed (FAIL is recorded, the next step starts).
# Each step runs through tools/fh_run.py (python3 only; no taskset/timeout from util-linux/coreutils needed): CPU pin by
# sched_setaffinity (checked), own process group, wall-clock timeout that kills the whole group (exit 124), and removal
# of any process the step left behind. Before the first step the harness checks python3 and both pins; it stops with a
# message if either fails.
#
# Steps (estimated wall time on the A8; estimates, not measurements - SUMMARY.txt records the measured times):
#   00 manifest         bundle MANIFEST.sha256 re-check before anything writes into the tree         ~1 min
#   01 doctor           ./stack.sh doctor                                                              <1 min
#   02 evidence         ./stack.sh evidence (graph traceability + file integrity)                     <1 min
#   03 asm              ./stack.sh asm (gates: unresolved, #85 phantom params, #86 zinit, imports none) ~1 min
#   04 xcheck           ./stack.sh xcheck (python + C assemblers; Rust when UAGL_RS / run_one exists)  ~2 min
#   05 kcheck           owner K-check (tools/asm/kcheck.sh --summary build/tamgarun/build_all.s)       <1 min
#   06 hazards          tests/asm_hazards/run.sh (assembler hazard repros, native; INFO if 8/8 ran)   ~1 min
#   07 hosted-a53       cpu0: ./stack.sh hosted (full differential suite; ML-KEM random N=50)       ~15 min
#   08 hosted-a73       cpu6: ./stack.sh hosted (ML-KEM random N=1000)                               ~18 min
#   09 wycheproof-a53   cpu0: run_wycheproof.py (Wycheproof + C2SP CCTV, --kem-acc 10000)            ~8 min
#   10 wycheproof-a73   cpu6: run_wycheproof.py                                                       ~5 min
#   11 fs               runtime/build_fs.sh + byte identity of device-built objects vs host sha256   ~1 min
#   12 oracle-a53       cpu0: ./stack.sh oracle (golden corpus + ACVP ML-KEM, ACVP ML-DSA)           ~4 min
#   13 oracle-a73       cpu6: ./stack.sh oracle                                                       ~2 min
#   14 panel-a53        cpu0: tamgarun-panel --selftest --cpu 0 (KAT bundle, 4887 lines)             ~3 min
#   15 panel-a73        cpu6: tamgarun-panel --selftest --cpu 6                                      ~2 min
#   16 ct-sweep         tools/ct_full_sweep.sh (EEC-CT mc3, 13 channels, cpu0 A53 + cpu6 A73)  <= budget + one target
#   total estimate ~1 h 10 min before the sweep, plus the sweep (FH_CT_BUDGET_MIN=100: at most ~2 h 05 min). The
#   per-run caps of all 36 TAMGARUN sweep targets sum to ~4 h 10 min (worst case), so with the default budget the
#   sweep stops early; secret-key targets run first, and SUMMARY.txt lists every target not reached as a coverage gap.
#   Set FH_CT_BUDGET_MIN=270 for a sweep that is not budget-bound.
#
# Knobs (environment, all optional):
#   FH_OUT=DIR            run directory (default /root/harness/<UTC stamp>)
#   FH_ONLY=a,b / FH_SKIP=a,b   run only / skip steps by name (e.g. FH_SKIP=ct-sweep)
#   FH_A53_CPU=0 FH_A73_CPU=6   pinned CPUs
#   HOSTED_N=1000         random cases per classical function (hosted)
#   HOSTED_N_PQ=50        random cases per ML-DSA-87 / ML-KEM function (hosted; 1000 alone is ~2 h on the A53)
#   FH_N_KEM_A53=50 FH_N_KEM_A73=1000   random cases per ML-KEM function (512/768/1024 + jade aliases) per core
#                         (HOSTED_N_KEM of tests/test_hosted_diff.py; kyber-py is ~5x cheaper per case than dilithium-py)
#   HOSTED_SEED, HOSTED_X25519_1M   passed through to the hosted suite
#   FH_KEM_ACC=10000      CCTV accumulated ML-KEM-1024 count (10000 has a reference digest; 0 disables)
#   UAGL_RS=PATH          Rust assembler (run_one) for xcheck; otherwise run_one from PATH, if any
#   UFA_BAREMETAL_ROOT    directory holding the ufa_baremetal package (default: <bundle>/owner)
#   W=PATH                EEC-CT witness (default /opt/a8-panels/bin/eecct-panel-mc3; sha256 checked by the sweep)
#   FH_CONTROLS=DIR       EEC-CT control ELFs (default <bundle>/eecct/controls)
#   FH_CT_BUDGET_MIN=100  the sweep starts no new target after this many minutes (clean stop, exit 5; = sweep default)
#   FH_TIMEOUT_SCALE=1    multiplies every per-step timeout
# Status per step (SUMMARY.txt): PASS, FAIL, LEAK (ct-sweep: a TAMGARUN target line with verdict LEAK), INCOMPLETE
# (ct-sweep: a TAMGARUN target without a complete line, e.g. budget stop or witness error), INFO (hazards: all 8
# drivers ran; their expected-vs-got lines document open assembler hazards and are not a pass/fail verdict), SKIP.
set -u
SELF=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")
STACK=$(cd "$(dirname "$SELF")/.." && pwd)
BROOT=$(cd "$STACK/.." && pwd)
B=$STACK/build/tamgarun
REF=$STACK/build/harness-ref
A53=${FH_A53_CPU:-0}; A73=${FH_A73_CPU:-6}
export HOSTED_N=${HOSTED_N:-1000} HOSTED_N_PQ=${HOSTED_N_PQ:-50}
KEM_ACC=${FH_KEM_ACC:-10000}
UFA=${UFA_BAREMETAL_ROOT:-$BROOT/owner}
CTL=${FH_CONTROLS:-$BROOT/eecct/controls}
WIT=${W:-/opt/a8-panels/bin/eecct-panel-mc3}
CT_BUDGET_MIN=${FH_CT_BUDGET_MIN:-100}
NKEM53=${FH_N_KEM_A53:-50}; NKEM73=${FH_N_KEM_A73:-1000}
TS=${FH_TIMEOUT_SCALE:-1}
PANEL=$STACK/panel/target/aarch64-unknown-linux-musl/release/tamgarun-panel

# ------------------------------------------------------------------ substeps (run as: bash full_harness.sh --sub NAME ...)
# Each substep is a separate process so that the pin, the timeout and the process-group kill of tools/fh_run.py apply to it
sub_manifest(){
  cd "$BROOT" || exit 2
  [ -f MANIFEST.sha256 ] || { echo "RESULT bundle-manifest pass=0 fail=1 (MANIFEST.sha256 missing in $BROOT)"; exit 1; }
  sed -n '1,20p' BUNDLE_INFO.txt 2>/dev/null
  sha256sum -c MANIFEST.sha256 > "$1" 2>&1; rc=$?
  ok=$(grep -c ': OK$' "$1"); bad=$(grep -vc ': OK$' "$1")
  grep -v ': OK$' "$1" | head -40
  echo "RESULT bundle-manifest pass=$ok fail=$bad"
  [ "$rc" = 0 ] && [ "$bad" = 0 ]; }

sub_asm(){
  cd "$STACK" && KCHECK= ./stack.sh asm; rc=$?
  if [ -f "$REF/host.sha256" ] && [ -f "$B/all.o" ]; then
    h=$(awk '$2=="build/tamgarun/all.o"{print $1}' "$REF/host.sha256"); d=$(sha256sum "$B/all.o" | cut -c1-64)
    echo "info: device all.o sha256 $d; host all.o sha256 ${h:-?} (identity is checked in step fs)"; fi
  exit $rc; }

sub_xcheck(){
  cd "$STACK" || exit 2
  if [ -z "${UAGL_RS:-}" ] && command -v run_one >/dev/null 2>&1; then export UAGL_RS=$(command -v run_one); fi
  if [ -n "${UAGL_RS:-}" ]; then echo "rust assembler: $UAGL_RS (sha256 $(sha256sum "$UAGL_RS" | cut -c1-16))"
  else echo "rust assembler: not on the device (UAGL_RS unset, run_one not in PATH); measured: python + C"; fi
  ./stack.sh xcheck; }

sub_kcheck(){
  cd "$STACK" || exit 2
  [ -d "$UFA/ufa_baremetal" ] || { echo "owner auditor not found: $UFA/ufa_baremetal"; exit 2; }
  echo "auditor: $UFA/ufa_baremetal ($(cd "$UFA" && find ufa_baremetal -name '*.py' -type f | sort | xargs cat | sha256sum | cut -c1-16) over *.py)"
  echo "target : build/tamgarun/build_all.s sha256 $(sha256sum "$B/build_all.s" | cut -c1-64)"
  UFA_BAREMETAL_ROOT=$UFA sh tools/asm/kcheck.sh --summary "$B/build_all.s"; }

sub_hazards(){
  cd "$STACK" || exit 2
  mkdir -p "$1"; CROSS= W=$1 bash tests/asm_hazards/run.sh; }  # exits 1 on any build error or a driver that did not run

sub_hosted(){ # $1 = copy of build/tamgarun/hosted.log  $2 = HOSTED_N_KEM
  cd "$STACK" || exit 2
  export HOSTED_N_KEM=$2
  echo "HOSTED_N=$HOSTED_N HOSTED_N_PQ=$HOSTED_N_PQ HOSTED_N_KEM=$HOSTED_N_KEM HOSTED_SEED=${HOSTED_SEED:-default} affinity: $(python3 -c 'import os; print(sorted(os.sched_getaffinity(0)))')"
  ./stack.sh hosted; rc=$?
  cp "$B/hosted.log" "$1" 2>/dev/null
  exit $rc; }

sub_wycheproof(){
  cd "$STACK" || exit 2
  H=$B/wp_harness_dev
  if gcc -std=gnu11 -static -O1 -Wall tests/wycheproof/wp_harness.c "$B/all.o" -o "$H" 2>&1 \
     && python3 -I tools/link_gate.py --kind c --obj "$B/all.o" "$H"; then
    echo "harness: device-built $H from device all.o $(sha256sum "$B/all.o" | cut -c1-16) (link gates clean: deny-list + positive)"
  else H=$B/wp_harness; echo "harness: device build or link gate failed; using host-built $H"; fi
  echo "harness sha256 $(sha256sum "$H" | cut -c1-64); host-built wp_harness $(sha256sum "$B/wp_harness" 2>/dev/null | cut -c1-64)"
  python3 -I tests/wycheproof/run_wycheproof.py --harness "$H" --kem-acc "$KEM_ACC"; }

sub_fs(){
  cd "$STACK" || exit 2
  ./runtime/build_fs.sh; rc=$?
  [ -f "$REF/host.sha256" ] || { echo "RESULT fs-object-identity pass=0 fail=1 (no host reference $REF/host.sha256)"; exit 1; }
  p=0; f=0
  for o in build/tamgarun/fs/build_all.o build/tamgarun/fs/build_all.s build/tamgarun/all.o; do
    h=$(awk -v o="$o" '$2==o{print $1}' "$REF/host.sha256"); d=$(sha256sum "$o" 2>/dev/null | cut -c1-64)
    if [ -n "$h" ] && [ "$h" = "$d" ]; then p=$((p+1)); echo "identical $o $d"
    else f=$((f+1)); echo "DIFFERS   $o device ${d:-missing} host ${h:-missing}"; fi
  done
  for s in .text .data .rodata; do  # diagnostic: section bytes (the B10 comparison), independent of ELF metadata
    t=$(mktemp); rm -f "$t"  # objcopy renames onto its output path: never /dev/stdout (it created a regular file there)
    if objcopy -O binary --only-section=$s build/tamgarun/fs/build_all.o "$t" && [ -s "$t" ]; then d=$(sha256sum < "$t" | cut -c1-64); else d=missing; fi; rm -f "$t"
    h=$(awk -v s="fs/build_all.o$s" '$2==s{print $1}' "$REF/host.sections.sha256" 2>/dev/null)
    echo "section fs/build_all.o$s device $d host ${h:-?} $([ "$d" = "$h" ] && echo identical || echo DIFFERS)"
  done
  echo "RESULT fs-object-identity pass=$p fail=$f"
  [ "$rc" = 0 ] && [ "$f" = 0 ]; }

sub_doctor(){ cd "$STACK" && ./stack.sh doctor; }
sub_evidence(){ cd "$STACK" && ./stack.sh evidence; }
sub_oracle(){ cd "$STACK" && ./stack.sh oracle; }

sub_panel(){ # $1 cpu  $2 receipts dir
  [ -x "$PANEL" ] || { echo "panel ELF missing: $PANEL"; exit 2; }
  echo "panel ELF sha256 $(sha256sum "$PANEL" | cut -c1-64); host $(awk '$2 ~ /tamgarun-panel$/{print $1}' "$REF/host.sha256")"
  mkdir -p "$2"; "$PANEL" --selftest --cpu "$1" --out "$2"; }

sub_ctsweep(){ # $1 = sweep output dir
  cd "$STACK" || exit 2
  W=$WIT TD=$STACK/ct-targets/build CD=$CTL OUT=$1 BUDGET_MIN=$CT_BUDGET_MIN sh tools/ct_full_sweep.sh; }

if [ "${1:-}" = --sub ]; then shift; n=$1; shift; "sub_$n" "$@"; exit $?; fi

# ------------------------------------------------------------------ main
[ "$(uname -m)" = aarch64 ] || { echo "full_harness.sh runs on the A8 (aarch64 silicon) only; this host is $(uname -m)"; exit 2; }
STAMP=$(date -u +%Y%m%dT%H%M%SZ)
D=${FH_OUT:-/root/harness/$STAMP}
mkdir -p "$D/work" || exit 2
LOCK=/tmp/tamgarun-full-harness.lock
take_lock(){ mkdir "$LOCK" 2>/dev/null && { echo $$ > "$LOCK/pid"; return 0; }
  op=$(cat "$LOCK/pid" 2>/dev/null)
  if [ -n "$op" ] && kill -0 "$op" 2>/dev/null; then echo "another full_harness run (pid $op) holds $LOCK"; return 1; fi
  echo "stale lock $LOCK (pid ${op:-unknown} not running): removed"; rm -rf "$LOCK"
  mkdir "$LOCK" 2>/dev/null && { echo $$ > "$LOCK/pid"; return 0; }; echo "cannot take $LOCK"; return 1; }
take_lock | tee -a "$D/progress.txt"; [ -f "$LOCK/pid" ] && [ "$(cat "$LOCK/pid")" = $$ ] || exit 2
T0=$(date +%s); N=-1; DONE=0; CUR=""   # first step is 00
RUN=$STACK/tools/fh_run.py; PGIDS=$D/work/pgids; : > "$PGIDS"
command -v python3 >/dev/null 2>&1 || { echo "python3 missing: full_harness needs it (pinning, timeouts, all test oracles)" | tee -a "$D/progress.txt"; rm -rf "$LOCK"; exit 2; }
for c in "$A53" "$A73"; do  # pin check before any step (sched_setaffinity; no taskset needed)
  python3 -I "$RUN" "$c" 30 - true > "$D/work/pin-cpu$c.txt" 2>&1 || {
    echo "cannot pin to cpu$c: $(tail -1 "$D/work/pin-cpu$c.txt"); stopping before step 00 (cpu offline? FH_A53_CPU/FH_A73_CPU)" | tee -a "$D/progress.txt"
    rm -rf "$LOCK"; exit 2; }
done

core_of(){ # cpu -> "cpuN Cortex-A53|A73|part"
  awk -v c="$1" -F: '/^processor/{p=$2+0} /^CPU part/{if(p==c){gsub(/ /,"",$2); print $2; exit}}' /proc/cpuinfo |
    awk -v c="$1" '{n=$1; if(n=="0xd03")n="Cortex-A53"; else if(n=="0xd09")n="Cortex-A73"; print "cpu" c " " n}'; }
C53=$(core_of "$A53"); C73=$(core_of "$A73")

want(){ case ",${FH_SKIP:-}," in *",$1,"*) return 1;; esac
  [ -z "${FH_ONLY:-}" ] && return 0; case ",$FH_ONLY," in *",$1,"*) return 0;; esac; return 1; }

step(){ # name cpu|- timeout_s substep args...
  local name=$1 cpu=$2 to=$3 id log t0 rc core; shift 3
  N=$((N+1)); id=$(printf '%02d' "$N"); log=$D/$id-$name.log
  if [ "$cpu" = - ]; then core=unpinned; else core=$(core_of "$cpu"); fi
  if ! want "$name"; then printf '%s\t%s\t%s\tSKIP\t0\t%s\n' "$id" "$name" "$core" "$(basename "$log")" >> "$D/steps.tsv"
    echo "$(date -u +%H:%M:%SZ) $id $name SKIP" | tee -a "$D/progress.txt"; return; fi
  to=$(awk -v t="$to" -v s="$TS" 'BEGIN{printf "%d", t*s}')
  echo "$(date -u +%H:%M:%SZ) $id $name START core=$core timeout=${to}s" | tee -a "$D/progress.txt"
  { echo "# step $id $name  core: $core  start: $(date -u +%Y-%m-%dT%H:%M:%SZ)  timeout: ${to}s"
    echo "# cmd: python3 tools/fh_run.py $cpu $to (pin, process group, timeout) bash tools/full_harness.sh --sub $*"; } > "$log"
  t0=$(date +%s)
  ( cd "$STACK" && exec python3 -I "$RUN" "$cpu" "$to" "$PGIDS" bash "$SELF" --sub "$@" ) >> "$log" 2>&1 < /dev/null &
  CUR=$!; wait "$CUR"; rc=$?; CUR=""
  case $rc in 124) echo "# TIMEOUT after ${to}s (process group killed)" >> "$log";;
              125) echo "# pin to cpu$cpu failed: nothing ran" >> "$log";;
              130|137|143) echo "# step ended by a signal (exit $rc)" >> "$log";; esac
  echo "# end: $(date -u +%Y-%m-%dT%H:%M:%SZ)  exit: $rc  wall: $(( $(date +%s) - t0 ))s" >> "$log"
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$id" "$name" "$core" "$rc" "$(( $(date +%s) - t0 ))" "$(basename "$log")" >> "$D/steps.tsv"
  echo "$(date -u +%H:%M:%SZ) $id $name END exit=$rc wall=$(( $(date +%s) - t0 ))s" | tee -a "$D/progress.txt"; }

finish(){
  [ "$DONE" = 1 ] && return; DONE=1
  python3 -I - "$D" "$(( $(date +%s) - T0 ))" "$STACK" "$A53" "$A73" > "$D/SUMMARY.txt" 2>&1 <<'PY'
import json, os, re, sys
D, total, STACK, A53, A73 = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
sw = open(os.path.join(STACK, "tools/ct_full_sweep.sh")).read()
CAL = set(re.search(r"^CAL_TAGS='([^']*)'", sw, re.M).group(1).split())
TGTS = [l.split("|")[0] for l in re.search(r"^TARGETS='\n(.*?)^'", sw, re.M | re.S).group(1).splitlines() if "|" in l]
TGTS = [t for t in TGTS if t not in CAL]
RANDOM_PQ = {"mldsa87_keygen", "mldsa87_sign", "mldsa87_sign_internal", "mldsa87_sign_ctx", "mldsa87_sign_mu",
             "mldsa87_hash_sign_sha512", "mldsa87_prehash_sign"} | {"mlkem%d_%s" % (k, n) for k in (512, 768, 1024)
             for n in ("keygen", "encaps", "decaps", "implicit_reject", "key_checks", "jade_alias")}
ct_detail, hosted_n, random_rows = {}, {}, {}
hdr = open(os.path.join(D, "header.txt")).read() if os.path.exists(os.path.join(D, "header.txt")) else ""
rows = []
for ln in open(os.path.join(D, "steps.tsv")):
    sid, name, core, rc, wall, log = ln.rstrip("\n").split("\t")
    p = os.path.join(D, log); txt = open(p, errors="replace").read() if os.path.exists(p) else ""
    L = txt.splitlines(); kind = name.split("-")[0]; nres = npass = nfail = 0; note = ""; need = False
    if rc == "SKIP":
        rows.append((sid, name, core, rc, "SKIP", "0", "-", "-", wall + "s", "")); continue
    if kind in ("manifest", "hosted", "wycheproof", "fs"):
        need = True
        for l in L:
            m = re.match(r"RESULT \S+ pass=(\d+) fail=(\d+)", l)
            if m: nres += 1; npass += int(m.group(1)); nfail += int(m.group(2))
        s = [l for l in L if l.startswith("SUMMARY ")]
        if s: note = s[-1][:70]
        if kind == "hosted":
            h = [l for l in L if l.startswith("hosted differential suite:")]
            if h: hosted_n[name] = h[-1]
            for l in L:
                m = re.match(r"RESULT (\S+) pass=(\d+) fail=(\d+)", l)
                if m and m.group(1) in RANDOM_PQ: random_rows.setdefault(m.group(1), {})[name] = int(m.group(2)) + int(m.group(3))
    elif kind == "oracle":
        need = True
        for l in L:
            m = re.match(r"RESULT (.+?): (\d+)/(\d+) checks passed", l)
            if m: nres += 1; npass += int(m.group(2)); nfail += int(m.group(3)) - int(m.group(2))
            m = re.match(r"RESULT UAGL ML-DSA-87: (\d+) pass, (\d+) FAIL", l)
            if m: nres += 1; npass += int(m.group(1)); nfail += int(m.group(2))
    elif kind == "panel":
        need = True; want_cpu = name.endswith("a53") and A53 or A73
        for l in L:
            m = re.match(r"cpu(\d+) (\S+): (\d+) lines, (\d+) failures", l)
            if m: nres += 1; npass += int(m.group(3)) - int(m.group(4)); nfail += int(m.group(4)); note = "cpu%s %s" % (m.group(1), m.group(2))
        for l in L:                      # receipt JSON (stdout of --selftest)
            if not l.startswith("{"): continue
            try: j = json.loads(l)
            except ValueError: note += " receipt-unparsable"; nfail += 1; continue
            if j.get("kat_bundle_integrity") is not True: nfail += 1; note += " kat_bundle_integrity=false"
            fl = [f for f in j.get("failures", []) if f.startswith("affinity to cpu")]
            if fl: nfail += 1; note += " " + fl[0][:40]
            c = j.get("cpu", {})
            if str(c.get("index")) != want_cpu or str(c.get("index_at_end")) != want_cpu:
                nfail += 1; note += " cpu index %s/%s != %s" % (c.get("index"), c.get("index_at_end"), want_cpu)
    elif kind == "kcheck":
        need = True
        for l in L:
            m = re.search(r"PASS=\s*(\d+) FAIL=\s*(\d+)(?: N/A=\s*(\d+))?", l)
            if m: nres += 1; npass += int(m.group(1)); nfail += int(m.group(2)); note = "N/A=%s" % (m.group(3) or "0")
    elif kind == "hazards":
        ran = [l for l in L if re.match(r"DRIVER \S+ ran exit=", l)]
        fl = [l for l in L if l.startswith("FAILS=")]
        mm = sum(1 for l in L if l.rstrip().endswith("MISMATCH"))
        nres, npass, nfail = len(ran), "-", "-"
        info = len(ran) == 8 and bool(fl)
        note = "drivers ran %d/8; h.c %s; MISMATCH lines %d (open hazards #74-#84, expected-vs-got)" % (len(ran), fl[-1] if fl else "FAILS= missing", mm)
    elif kind == "ct":
        ct = [l.split() for l in L if l.startswith("CT ")]
        cal = [x for x in ct if len(x) > 2 and x[1] in CAL]; tg = [x for x in ct if len(x) > 2 and x[1] not in CAL]
        v = lambda x: " ".join(x).split("verdict=", 1)[-1]
        nl = sum(v(x) == "no leak detected at N" for x in tg); lk = [x[1] + "/" + x[2] for x in tg if v(x) == "LEAK"]
        inc = [x[1] + "/" + x[2] for x in tg if v(x) not in ("LEAK", "no leak detected at N")]
        seen = {(x[1], x[2]) for x in tg}
        missing = [t for t in TGTS if sum(1 for c in ("A53/cpu0", "A73/cpu6") if (t, c) in seen) < 2]
        calpass = any(l.startswith("CAL GATE PASS") for l in L)
        nres = len(tg); npass, nfail = nl, len(lk)
        stops = [l for l in L if l.startswith("STOP")]
        note = "TAMGARUN %d/%d lines: no-leak=%d LEAK=%d INCOMPLETE=%d not-run=%d | cal %d lines, %s%s" % (
            len(tg), 2 * len(TGTS), nl, len(lk), len(inc), len(missing), len(cal), "CAL GATE PASS" if calpass else "CAL GATE not passed",
            ("; " + stops[-1][:50]) if stops else "")
        ct_detail.update(leak=lk, inc=inc, missing=missing, calpass=calpass)
    else:
        body = [l for l in L if l.strip() and not l.startswith("#")]
        note = body[-1][:70] if body else ""
    if rc == "SKIP": st = "SKIP"
    elif rc == "124": st = "FAIL (timeout)"
    elif rc in ("130", "137", "143"): st = "FAIL (signal)"
    elif rc == "125": st = "FAIL (pin)"
    elif kind == "ct":
        if not ct_detail.get("calpass"): st = "FAIL" + ("" if rc == "0" else " (exit %s)" % rc)
        elif ct_detail["leak"]: st = "LEAK"
        elif ct_detail["inc"] or ct_detail["missing"] or rc != "0": st = "INCOMPLETE"
        else: st = "PASS"
    elif rc != "0": st = "FAIL"
    elif kind == "hazards": st = "INFO" if info else "FAIL (drivers missing)"
    elif isinstance(nfail, int) and nfail > 0: st = "FAIL"
    elif need and nres == 0: st = "FAIL (no result lines)"
    else: st = "PASS"
    rows.append((sid, name, core, rc, st, str(nres), str(npass), str(nfail), wall + "s", note))
H = ("#", "step", "core", "exit", "status", "results", "pass", "fail", "wall", "note")
w = [max(len(H[i]), *(len(r[i]) for r in rows)) if rows else len(H[i]) for i in range(9)]
fmt = lambda r: "  ".join(r[i].ljust(w[i]) for i in range(9)) + "  " + r[9]
print(hdr.rstrip()); print()
print(fmt(H)); print(fmt(tuple("-" * w[i] for i in range(9)) + ("-" * 4,)))
for r in rows: print(fmt(r))
c = {k: sum(1 for r in rows if r[4].startswith(k)) for k in ("PASS", "FAIL", "LEAK", "INCOMPLETE", "INFO", "SKIP")}
print(); print("steps: %d  " % len(rows) + "  ".join("%s %d" % kv for kv in c.items()) + "  total wall %dm%02ds" % (total // 60, total % 60))
print("status rule: PASS = exit 0, no fail count, and result lines present where the step prints them. hazards: INFO when all")
print("  8 drivers ran (their lines document open assembler hazards), FAIL otherwise. ct-sweep: PASS only when the")
print("  calibration gate passed and every TAMGARUN target has a complete line on both cores with no LEAK; calibration")
print("  lines (%s) are counted separately and never as TAMGARUN verdicts." % " ".join(sorted(CAL)))
if ct_detail:
    print(); print("ct-sweep coverage (TAMGARUN targets, %d listed in tools/ct_full_sweep.sh, x 2 core types):" % len(TGTS))
    print("  LEAK: " + (", ".join(ct_detail["leak"]) or "none"))
    print("  INCOMPLETE line: " + (", ".join(ct_detail["inc"]) or "none"))
    print("  coverage gap, not measured on both cores (budget stop, disk gate or earlier stop): " + (", ".join(ct_detail["missing"]) or "none"))
if random_rows:
    print(); print("hosted random-case coverage of ML-DSA-87 / ML-KEM functions (official vectors run in full in every step):")
    for k, v in sorted(hosted_n.items()): print("  %s: %s" % (k, v))
    print("  functions whose random differential cases come only from these N (cases per step = RESULT pass+fail):")
    for fn in sorted(random_rows): print("    %-30s %s" % (fn, "  ".join("%s=%d" % kv for kv in sorted(random_rows[fn].items()))))
PY
  echo "end: $(date -u +%Y-%m-%dT%H:%M:%SZ)" >> "$D/SUMMARY.txt"
  ( cd "$D" && find . -path ./work -prune -o -type f ! -name SUMMARY.sha256 -print | sort | xargs sha256sum ) > "$D/SUMMARY.sha256"
  [ "$(cat "$LOCK/pid" 2>/dev/null)" = $$ ] && rm -rf "$LOCK"
  cat "$D/SUMMARY.txt"; echo "run dir: $D"; }
trap finish EXIT
trap 'echo "harness stopped by signal" | tee -a "$D/progress.txt"; [ -n "$CUR" ] && kill -TERM "$CUR" 2>/dev/null && wait "$CUR" 2>/dev/null; exit 130' INT TERM HUP

{ echo "TAMGARUN full harness  start $(date -u +%Y-%m-%dT%H:%M:%SZ)  run dir $D"
  echo "device: $(tr -d '\0' < /sys/firmware/devicetree/base/model 2>/dev/null)  kernel $(uname -r)  $(uname -m)  mode: silicon (native)"
  echo "cores: A53 pin $C53 | A73 pin $C73"
  echo "stack: $STACK  bundle: $(sed -n 's/^bundle_sha256_of_tree_manifest: //p' "$BROOT/BUNDLE_INFO.txt" 2>/dev/null | head -1)"
  echo "knobs: HOSTED_N=$HOSTED_N HOSTED_N_PQ=$HOSTED_N_PQ HOSTED_N_KEM a53=$NKEM53 a73=$NKEM73 FH_KEM_ACC=$KEM_ACC FH_CT_BUDGET_MIN=$CT_BUDGET_MIN witness=$WIT"
  echo "random-case counts: ML-DSA-87 functions N=$HOSTED_N_PQ per step; ML-KEM functions N=$NKEM53 (cpu$A53), N=$NKEM73 (cpu$A73); classical N=$HOSTED_N"
  echo "runner: tools/fh_run.py (sched_setaffinity pin, process-group timeout); pins checked: $(cat "$D"/work/pin-cpu*.txt 2>/dev/null | tr '\n' ' ')"
  echo "python: $(python3 --version 2>&1)  gcc: $(gcc -dumpfullversion 2>/dev/null)  as: $(as --version 2>/dev/null | head -1)"; } > "$D/header.txt"
cat "$D/header.txt"
: > "$D/steps.tsv"

step manifest       -      600 manifest "$D/work/manifest-check.txt"
step doctor         -      300 doctor
step evidence       -      600 evidence
step asm            -      900 asm
step xcheck         -     1200 xcheck
step kcheck         -      600 kcheck
step hazards        -      900 hazards "$D/work/hazards"
step hosted-a53   "$A53"  3600 hosted "$D/hosted-a53.full.log" "$NKEM53"
step hosted-a73   "$A73"  3600 hosted "$D/hosted-a73.full.log" "$NKEM73"
step wycheproof-a53 "$A53" 1800 wycheproof
step wycheproof-a73 "$A73" 1200 wycheproof
step fs             -      900 fs
step oracle-a53   "$A53"  1800 oracle
step oracle-a73   "$A73"  1200 oracle
step panel-a53    "$A53"  1200 panel "$A53" "$D/panel-receipts-a53"
step panel-a73    "$A73"   900 panel "$A73" "$D/panel-receipts-a73"
if want ct-sweep; then  # no process of an earlier step may share cpu0/cpu6 with the sweep
  { echo "$(date -u +%H:%M:%SZ) pre-sweep leftover check:"; python3 -I "$RUN" --leftovers "$PGIDS" --kill; } >> "$D/progress.txt" 2>&1
fi
step ct-sweep       -  $(( (CT_BUDGET_MIN + 45) * 60 )) ctsweep "$D/ct-sweep"
exit 0
