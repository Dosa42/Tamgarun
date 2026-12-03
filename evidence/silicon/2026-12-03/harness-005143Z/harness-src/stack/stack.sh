#!/usr/bin/env bash
# Build/verify pipeline for the UAGL single-source crypto stack.
#
# EXECUTION-ENVIRONMENT POLICY: evidence is produced only by execution on bare-metal ARM silicon (aarch64 host,
# native). Emulated or virtualized execution is rejected and is not part of this project's evidence or audit.
# On a non-aarch64 build host, RUNNER may be set for developer pre-checks only; such runs are labelled
# DEV-PRECHECK (NOT EVIDENCE) and never feed the evidence gate. Constant-time / side-channel claims come only from
# EEC-CT runs on silicon (separate project).
#   ./stack.sh doctor      toolchain + host report (what mode will be used)
#   ./stack.sh asm         UAGL -> .s with the reference assembler, gate on silent-miscompile markers
#   ./stack.sh xcheck      same source through every available assembler; object bytes must be identical
#   ./stack.sh hosted      static glibc harnesses on all.o: every UAGL export vs independent references + official vectors
#   ./stack.sh fs          freestanding (no libc) static ELF via runtime/build_fs.sh
#   ./stack.sh oracle      UAGL ML-KEM-1024 port vs golden corpus + NIST ACVP, UAGL ML-DSA-87 vs NIST ACVP (aarch64 silicon)
#   ./stack.sh evidence    evidence graph: claims -> tests/vectors/oracles, sha256 integrity (tools/evidence/)
#   ./stack.sh all         doctor evidence asm xcheck hosted fs oracle
#   ./stack.sh full        A8 only: tools/full_harness.sh (every stage + K-check, hazards, Wycheproof, panel KAT, EEC-CT sweep; pinned A53/A73)
# TAMGARUN = src/primitives.uagl (owner) + src/mlkem1024.uagl (UAGL ML-KEM-1024 port), concatenated in that order.
# Nothing else is assembled or linked: no shim, no mlkem-native, no C crypto (owner decision 2026-12-02 19:37 UTC).
# The UAGL object must import nothing (undefined-symbol gate: none). Outputs in build/tamgarun/.
# Environment knobs (all optional):
#   UAGL_RS=<run_one bin>  Rust assembler binary (adds a third assembler to xcheck)
#   KCHECK=<ufa-baremetal> K01..K06 structural checker (advisory: it misses arithmetic bugs)
#   RUNNER=...             developer pre-check runner on non-aarch64 build hosts (output is NOT evidence)
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
B=$ROOT/build/tamgarun
mkdir -p "$B"
PYASM=$ROOT/tools/asm/aarch64_assembler.py
CASM_SRC=$ROOT/tools/asm/uagl_assembler.c

say(){ printf '\n== %s\n' "$*"; }
die(){ printf 'FAIL: %s\n' "$*" >&2; exit 1; }

is_silicon(){ case "$(uname -m)" in aarch64|arm64) return 0;; *) return 1;; esac; }
host_mode(){
  if is_silicon && [ -z "${RUNNER:-}" ]; then echo silicon; return; fi
  [ -n "${RUNNER:-}" ] && { echo dev-precheck; return; }
  echo build-only
}
need_exec(){ [ "$(host_mode)" != build-only ] || die "execution requires aarch64 silicon (or RUNNER for a developer pre-check, not evidence)"
  [ "$(host_mode)" = silicon ] || echo "NOTE: DEV-PRECHECK on $(uname -m) - results are NOT evidence"; }
runner(){ [ "$(host_mode)" = silicon ] && echo "" || echo "${RUNNER:-}"; }
cross(){ if is_silicon; then echo ""; else echo aarch64-linux-gnu-; fi; }

sources(){ printf '%s\n' "$ROOT/src/primitives.uagl" "$ROOT/src/mlkem1024.uagl"; }

doctor(){
  say "doctor"
  echo "host: $(uname -m)  run mode: $(host_mode)  sources: primitives.uagl + mlkem1024.uagl"
  local miss=0 X; X=$(cross)
  for t in python3 "${X}gcc" "${X}as" "${X}ld" "${X}objcopy" "${X}nm" "${X}readelf" gcc; do
    command -v "$t" >/dev/null && echo "ok   $t" || { echo "MISS $t"; miss=1; }; done
  if is_silicon; then echo "ok   silicon: $(grep -m1 -i 'CPU part' /proc/cpuinfo 2>/dev/null | tr -s ' ') (evidence-capable)"
  else echo "info build host $(uname -m): build-only; execution needs aarch64 silicon (RUNNER = developer pre-check, not evidence)"; fi
  python3 -c "import cryptography, kyber_py, dilithium_py" 2>/dev/null && echo "ok   python refs (cryptography, kyber-py, dilithium-py)" || { echo "MISS python refs: pip install cryptography kyber-py dilithium-py==1.1.0"; miss=1; }
  [ -n "${UAGL_RS:-}" ] && echo "ok   rust assembler: $UAGL_RS" || echo "info rust assembler not set (UAGL_RS) - xcheck uses python + C"
  [ $miss = 0 ] || die "missing tools (Debian/Ubuntu build host: apt-get install gcc-aarch64-linux-gnu)"
}

lint_depth(){ # advisory: the language contract says a block closer N must equal its nesting depth; the assembler ignores N
  python3 -I - "$@" <<'PY'
import re,sys
bad=0
for f in sys.argv[1:]:
    for i,l in enumerate(open(f,encoding="utf-8"),1):
        m=re.match(r'^((?:║\s*)*)╚═══ (\d+) ═══╝',l.rstrip())
        if m and int(m.group(2))!=m.group(1).count("║")+1:
            bad+=1; print(f"  lint {f.split('/')[-1]}:{i}: closer {m.group(2)} at depth {m.group(1).count('║')+1}")
print(f"depth-lint: {bad} mismatched block closers (advisory)")
PY
}

gate_s(){ # $1 = .s file
  if grep -nE '^\s*// unresolved' "$1"; then die "assembler left unresolved expressions in $1 (silent miscompile)"; fi
  # COMPILER_BUGS #85: a stray type token in a signature becomes a parameter named after the type
  if grep -nE "// params: .*(\('(U8|U16|U32|U64|S8|S16|S32|S64|INT8|INT16|INT32|INT64|UINT8|UINT16|UINT32|UINT64|BOOL|CHAR|PTR|FLOAT|DOUBLE|VOID)',|\('[@][^']*',|\('[^']*\[[^']*',|'UINT64'\))" "$1"; then die "phantom parameter named like a type in $1 (stray type token in a signature)"; fi
  python3 -I "$ROOT/tools/asm/zinit_gate.py" "$1" || die "struct zero-init overruns the frame record in $1 (COMPILER_BUGS #86)"
}

asm(){
  say "asm (primitives.uagl + mlkem1024.uagl)"
  local f; for f in $(sources); do [ -f "$f" ] || die "missing $f"; done
  lint_depth $(sources)
  cat $(sources) > "$B/build_all.uagl"
  python3 -I "$PYASM" "$B/build_all.uagl" | tail -1
  gate_s "$B/build_all.s"
  "$(cross)as" "$B/build_all.s" -o "$B/all.o"
  local und; und=$("$(cross)nm" -u "$B/all.o" | awk '{print $2}' | sort | tr '\n' ' ')
  [ -z "$und" ] || die "undefined symbols in the UAGL object: '$und' (expected none)"
  echo "gate: no unresolved markers; no phantom params; zinit ok; undefined symbols = none"
  if [ -n "${KCHECK:-}" ]; then "$KCHECK" --summary "$B/build_all.s" | tail -3 || echo "K-check reported findings (advisory)"; fi
}

secbytes(){ # objcopy renames a temp file onto its output path, so it cannot write to /dev/stdout (on this device that
  # created a regular file /dev/stdout and every hash was sha256("")); dump each section to a temp file instead.
  # Prints three 16-hex prefixes; any error prints ERR (callers check the format with secbytes_ok).
  local s t out=""; t=$(mktemp) || { echo ERR; return 1; }
  for s in .text .data .rodata; do rm -f "$t"
    if "$(cross)objcopy" -O binary --only-section=$s "$1" "$t" && [ -s "$t" ]; then out="$out$(sha256sum < "$t" | cut -c1-16) "
    else out="${out}ERR "; fi
  done; rm -f "$t"; printf '%s' "$out"; }
secbytes_ok(){ echo "$1" | grep -Eq '^[0-9a-f]{16} [0-9a-f]{16} [0-9a-f]{16} $' && [ "${1%% *}" != e3b0c44298fc1c14 ]; }

xcheck(){
  say "xcheck (assembler agreement on machine code)"
  [ -f "$B/build_all.uagl" ] || asm
  mkdir -p "$B/x/c" "$B/x/rs"
  [ "$B/uagl_c" -nt "$CASM_SRC" ] || gcc -O2 -o "$B/uagl_c" "$CASM_SRC"
  cp "$B/build_all.uagl" "$B/x/c/"; (cd "$B/x/c" && "$B/uagl_c" build_all.uagl >/dev/null)
  gate_s "$B/x/c/build_all.s"; "$(cross)as" "$B/x/c/build_all.s" -o "$B/x/c/all.o"
  local ref c; ref=$(secbytes "$B/all.o"); c=$(secbytes "$B/x/c/all.o")
  echo "python: $ref"; echo "C     : $c"
  secbytes_ok "$ref" && secbytes_ok "$c" || die "xcheck: section hashes missing or of empty data (python '$ref', C '$c')"
  [ "$ref" = "$c" ] || die "C assembler machine code differs"
  if [ -n "${UAGL_RS:-}" ]; then
    "$UAGL_RS" "$B/build_all.uagl" build_all.uagl > "$B/x/rs/build_all.s"; gate_s "$B/x/rs/build_all.s"
    "$(cross)as" "$B/x/rs/build_all.s" -o "$B/x/rs/all.o"; local r; r=$(secbytes "$B/x/rs/all.o")
    echo "rust  : $r"; secbytes_ok "$r" || die "xcheck: rust section hashes missing"; [ "$ref" = "$r" ] || die "Rust assembler machine code differs"
    cmp -s "$B/build_all.s" "$B/x/rs/build_all.s" && echo "rust .s text byte-identical to python"
  fi
  echo "xcheck: identical .text/.data/.rodata"
}

hosted(){ # full differential suite on the UAGL object; the harnesses link build/tamgarun/all.o and libc, nothing else
  say "hosted tests (mode: $(host_mode))"
  [ -f "$B/all.o" ] || asm
  local cc="$(cross)gcc" h
  for h in prim_harness:prim_test edv_batch:edv_test; do
    "$cc" -std=gnu11 -static -O1 -Wall "$ROOT/tests/${h%%:*}.c" "$B/all.o" -o "$B/${h##*:}"
  done
  # link gates (tools/link_gate.py): deny-list of reference/third-party/not-owner names, and the positive gate (every
  # text symbol is in all.o, in the libc/libgcc runtime, or an allow-listed harness helper)
  python3 -I "$ROOT/tools/link_gate.py" --kind c --obj "$B/all.o" "$B/prim_test" "$B/edv_test" || die "link gate: hosted harnesses"
  echo "built: $B/prim_test $B/edv_test (static aarch64; all.o + libc only)"
  vecsums
  if [ "${HOSTED_BUILD_ONLY:-0}" = 1 ]; then echo "HOSTED_BUILD_ONLY=1: build and link gate done, nothing executed"; return 0; fi
  need_exec
  export RUNNER="$(runner)"
  # knobs: HOSTED_N (random cases per classical function, default 1000), HOSTED_N_PQ (per ML-DSA-87/ML-KEM function,
  # default HOSTED_N), HOSTED_SEED, HOSTED_ONLY (comma list of test-name substrings), HOSTED_X25519_1M=1
  local log="$B/hosted.log" fail=0 tot
  : > "$log"
  python3 -I "$ROOT/tests/test_ed_strict.py" "$B/edv_test" >> "$log" 2>&1 || fail=1                # Ed25519 strict encoding
  python3 -I "$ROOT/tests/test_mldsa.py" "$B/prim_test" "$B/tw_dsa" >> "$log" 2>&1 || fail=1      # ML-DSA-87 legacy + FIPS 204 edge cases
  python3 -I "$ROOT/tests/test_hosted_diff.py" "$B/prim_test" >> "$log" 2>&1 || fail=1            # every export, random + official vectors
  grep -E '^(RESULT|FAIL|SUMMARY|hosted differential suite)' "$log" || true
  tot=$(awk '/^RESULT /{split($3,p,"=");split($4,f,"=");P+=p[2];F+=f[2];n++} END{printf "%d %d %d",n,P,F}' "$log")
  set -- $tot
  echo "hosted: $1 RESULT lines, pass=$2 fail=$3 (full log: $log)"
  [ "$fail" = 0 ] && [ "$3" = 0 ] && [ "$1" -gt 0 ] || die "hosted differential suite: failures or missing RESULT lines (see $log)"
}

vecsums(){ # integrity of every vector file a TAMGARUN step reads (portable: GNU coreutils and BusyBox sha256sum)
  local V=$ROOT/tests/vectors f
  for f in SHA256SUMS SHA256SUMS.owner_primitives SHA256SUMS.acvp SHA256SUMS.wycheproof; do
    ( cd "$V" && sha256sum -c "$f" > /dev/null ) || die "vector integrity: tests/vectors/$f does not match (sha256sum -c)"
  done
  echo "vectors: SHA256SUMS, SHA256SUMS.owner_primitives, SHA256SUMS.acvp, SHA256SUMS.wycheproof all match"
}

fs(){
  say "freestanding object (build/tamgarun/fs/build_all.o)"
  [ -x "$ROOT/runtime/build_fs.sh" ] || die "runtime/build_fs.sh missing"
  "$ROOT/runtime/build_fs.sh"
}

oracle(){ say "oracle lane (UAGL object vs golden corpus + NIST ACVP)"; need_exec
  # aarch64 harnesses linked to build/tamgarun/all.o only (ML-KEM-1024 = UAGL port inside it); no reference implementation
  # is built or linked here. The x86-64 reference oracles of oracle/build_oracle.sh are not part of this pipeline.
  [ -f "$B/all.o" ] || asm
  local O=$ROOT/oracle V=$ROOT/tests/vectors cc="$(cross)gcc"
  vecsums
  "$cc" -static -O1 -DSLOT_NAME='"uagl-tamgarun-all.o"' "$O/slot_protocol_harness.c" "$B/all.o" -o "$B/slot_a64"
  "$cc" -static -O1 "$O/dsa_acvp_harness.c" "$B/all.o" -o "$B/dsa_a64"
  python3 -I "$ROOT/tools/link_gate.py" --kind c --obj "$B/all.o" "$B/slot_a64" "$B/dsa_a64" || die "link gate: oracle harnesses"
  python3 -I "$V/check_mlkem_impl.py" --runner "$(runner)" -- "$B/slot_a64" | tail -1
  python3 -I "$O/run_acvp_mldsa.py" --runner "$(runner)" "$B/dsa_a64" | tail -1
}
full(){ # whole pipeline on the A8 in one sequential run; logs in /root/harness/<UTC stamp>/ (see tools/full_harness.sh)
  say "full harness (mode: $(host_mode))"
  [ "$(host_mode)" = silicon ] || die "full runs natively on the A8 only (build the bundle here with tools/make_harness_bundle.sh)"
  exec bash "$ROOT/tools/full_harness.sh"
}
evidence(){
  say "evidence graph (traceability + file integrity; runs no crypto tests)"
  # both commands always run (their output is in the log); the stage fails if either fails
  local rc=0 out
  out=$(python3 -I "$ROOT/tests/evidence/test_evidence_graph.py" 2>&1) || rc=1
  printf '%s\n' "$out" | tail -1
  python3 -I "$ROOT/tools/evidence/evidence_graph.py" check || rc=1
  [ "$rc" = 0 ] || die "evidence graph: test_evidence_graph.py or evidence_graph.py check failed (output above)"
}

cmd=${1:-all}
case "$cmd" in
  doctor|asm|xcheck|hosted|fs|oracle|evidence|full) "$cmd";;
  all) doctor; evidence; asm; xcheck; hosted; fs; oracle;;
  *) sed -n "2,24p" "$0"; exit 2;;
esac
