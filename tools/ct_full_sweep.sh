#!/bin/sh
# ct_full_sweep.sh - EEC-CT sweep over every secret-handling TAMGARUN function (UAGL only) plus the calibration set.
# Runs ON THE A8 (SM-A530F, Exynos 7885: cpu0 = Cortex-A53, cpu6 = Cortex-A73). Nothing here runs on the build host.
#
# Witness: eecct-panel-mc3 (b901b6e3: dc civac of input + source lines, dsb sy; isb before each window; 13 PMU channels;
# agents die with the witness via PR_SET_PDEATHSIG). The witness itself has no time budget and no sample cap; all
# sizing lives in THIS script (owner rule): per run it stops the witness with SIGTERM once both classes reach N, or,
# as a safety bound, once the per-run cap (seconds) has passed AND both classes hold at least 1000 samples (the
# witness's minimum for a verdict). The capsule then seals what was measured; the printed N is the measured N.
#
# Per target and per core (cpu0 A53, cpu6 A73, measured separately, one after the other) two runs are made:
# --group A (cycles + inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_cache_refill) and
# --group B (cycles + l1i_cache_refill, l1i_tlb_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access),
# so each core type covers all 13 channels. One line per target per core combines both runs:
#   CT <target> <core> N=<n>/class maxabs_t=<x> channel=<worst> verdict=<no leak detected at N|LEAK|INCOMPLETE>
# N = smallest per-class count over the two runs; maxabs_t / channel = largest |t| over all channels of both runs
# ("inf" = deterministic difference); INCOMPLETE = a run without a complete verdict (witness error, < 1000/class).
#
# Disk gate: before each target and each run, >= 6 GB (6144 MB) free on the capsule store, otherwise a clean stop
# (exit 3). Rawpack: after each run the raw record files named by its capsule are compressed losslessly (zstd -3)
# and removed only when the decompressed stream re-hashes to the capsule's raw_sha256 (same rule as rawpack.sh).
# Calibration gate: A/A and clean must show no leak, early-exit/mulx/udiv/table must leak, on both core types;
# otherwise a clean stop (exit 4) before any TAMGARUN target (CTFS_IGNORE_CAL=1 continues).
#
# Sizing (N per class; per-run caps A53/A73 in s) from the mc3 capsules 00118-00129 (all-core load) per-sample time:
# A53 2.8 us + cycles/813 MHz, A73 1.66 us + cycles/1005 MHz; median cycles measured where earlier sweeps exist
# (calibration, ML-DSA blocks, AES-GCM encrypt, ML-KEM decaps), estimated from the UAGL code otherwise.
# Order (2026-12-03): calibration gate, then the secret-key targets (whole-operation sign / scalar mult / decaps /
# keygen, key-varying first), then the 512/768 entry points, then the block and hash targets. The budget is checked
# only before a target starts, so a budget stop drops the cheapest targets. Worst case (every run reaching its cap,
# + ~8 s per run): calibration ~15 min, 36 TAMGARUN targets ~4 h 10 min; a run normally stops earlier, at N.
# Start detached:  setsid nohup sh tools/ct_full_sweep.sh > /root/ct-full.out 2>&1 &
set -u
P=${P:-/opt/a8-panels}
W=${W:-$P/bin/eecct-panel-mc3}
TD=${TD:-$P/eecct/targets}
CD=${CD:-$P/eecct/controls}
STORE=${STORE:-/var/lib/eecct/capsules}
OUT=${OUT:-/root/ct-full-$(date -u +%Y%m%dT%H%M%SZ)}
DISK_MIN_MB=${DISK_MIN_MB:-6144}
BUDGET_MIN=${BUDGET_MIN:-100}       # no new target is started after this many minutes (clean stop, remaining listed)
W_SHA=b901b6e345f7d29ef32a3b03cc7ba57d6e6a7fb25f866c9f7be20b21bc47aaa7

# tag | directory | file | sha256 | N per class | cap A53 s | cap A73 s
TARGETS='
aa|TD|tamgarun_mldsa_ntt_aa.elf|7ae5a24dc748530ab744712d7671efeded370a0f1c6c7a7cdc926bd9767b614b|20000|30|30
clean|CD|control_clean.elf|e71e6ce23ffe5631d632a52a74fb4b503bd0193d0e6330182f06dd509e5ded14|200000|30|30
earlyexit|CD|control_earlyexit.elf|8f6c1f7eb71855c685d3e445aeb1f559193288134f7f5cd115d8cc4f90b023a1|1000000|30|30
mulx|CD|control_mulx.elf|2f97d2702248db91284094fa5a0ae2696fa6c4565fb9aa9406bddbc1344524c1|1000000|30|30
udiv|CD|control_udiv.elf|266ca3725209f9e63dbd29a2777795a6a7b5882ea618980bae0e9ed258057421|1000000|30|30
table|CD|control_table.elf|fe64dfad7a406353ebc34f913b50a4e02224bc0f47cd1077d0efc657206c6989|1000000|30|30
ed25519_sign|TD|tamgarun_ed25519_sign.elf|92323fefadf1c74145ac34e32c84be528be0cd39d51f476d28447def5905391a|1000|645|290
mldsa_sign_sk|TD|tamgarun_mldsa_sign_sk.elf|dfd015ec48324ac622df328f254d3fec0704ff231d4792d0be0ae47c62c49421|1500|415|270
mldsa_sign|TD|tamgarun_mldsa_sign.elf|3bab10f1af756ea71e4774911c815ca1a102fbf06cab070f090b896e359ffdfd|1500|415|270
x25519|TD|tamgarun_x25519.elf|94fbb25c7b3fe10da2077bf5a92297cc41f6117ec952f9cb35e1e3ab8dc26ccb|1500|175|80
x25519_dh|TD|tamgarun_x25519_dh.elf|442d2ba1853fe3e356509eb955d8b8970a0504334fd045f8f9c60d552e4c0d59|1500|175|80
mlkem_dec_dk|TD|tamgarun_mlkem_dec_dk.elf|eceadb4fb2518024e29e172f389849f53752a8a1c7e5852caf259bb5dfc6d780|1500|190|130
mlkem_dec|TD|tamgarun_mlkem_dec.elf|fc78fd50a9c27404b87b3e1147eb3c9909551a1d3bffc901852c90d8147b7ab4|1500|190|130
mlkem_keygen|TD|tamgarun_mlkem_keygen.elf|963fc5dcfbcf2e9b490a6e1c5cd9bcdf73e21098cd865113656b7efad8a28a1d|1500|130|90
mldsa_keygen|TD|tamgarun_mldsa_keygen.elf|9fdc49cf85620eaa8fcc7edd446989dd5d365d36ccc025f50eab24fe85aadabb|3000|165|105
aesgcm|TD|tamgarun_aesgcm.elf|ba97d3c8fcc2d1a2caedd759909e0ae588ad4b02e883449f90d6f54d667bde69|3000|95|55
aesgcm0|TD|tamgarun_aesgcm0.elf|57b29b3deda74ab997029fbbe58becfb398af9255acd71ad490323ade0b16847|3000|95|55
aesgcm_dec|TD|tamgarun_aesgcm_dec.elf|63d94ec06bd91565b57528e44d76d617139130055e3e31768369b1843976c648|3000|190|105
aesgcm_tagcmp|TD|tamgarun_aesgcm_tagcmp.elf|03afb13df3f3d20e362385a4b7994cbc12f394cd793c000152c64ad3a4cd487d|6000|55|30
aesgcm0_tagcmp|TD|tamgarun_aesgcm0_tagcmp.elf|101b93a9b8baae277b4298d1aaefb5f79e54b91a9963723ecd542015cd2b0e69|6000|55|30
mlkem_check_sk|TD|tamgarun_mlkem_check_sk.elf|dbcd3176b60f1ac7f001ad8182f45d9092bfeecd1fc6b56a76ea69ef0712dc37|20000|30|30
mlkem_enc|TD|tamgarun_mlkem_enc.elf|8326fef7076333a88770d88f27f092afef578ab02ad9634e7e6589965a1489c0|1500|150|100
mlkem768_dec|TD|tamgarun_mlkem768_dec.elf|a531970d8b0617cba1a5d4bc8bbfc442d3add9a0e9d5eb1ca0fd592aa491f398|1500|145|100
mlkem768_keygen|TD|tamgarun_mlkem768_keygen.elf|60819e6eab38cf46277b37317e748327a32577294c98ee5c2d57216cac1dd624|1500|100|70
mlkem768_enc|TD|tamgarun_mlkem768_enc.elf|1221c384d804cd73a0c87fedac317bb6ce4e96f668d71e5bc54dc73f7aae90bd|1500|115|80
mlkem512_dec|TD|tamgarun_mlkem512_dec.elf|da3b395abad5a232041d462acc323790893a5d2df8c4d810286d61b0336805a5|1500|100|70
mlkem512_keygen|TD|tamgarun_mlkem512_keygen.elf|20048612de8747042a860356f76dabc092bf663708a66c75e4599ee1dc854570|1500|70|50
mlkem512_enc|TD|tamgarun_mlkem512_enc.elf|66be8946108f9161a6b0dec7f2b6c2f11f569535634b3bc3213d7139094b54b1|1500|80|55
hmac256|TD|tamgarun_hmac256.elf|70d7e34752d37f649d1b5e47a79c32f72f21b76f2321eb3c086a55301e047a82|50000|30|30
hkdf_extract|TD|tamgarun_hkdf_extract.elf|906f290a3c80fb1a8fb0fc3e76e0f2c71848ba5b9a0b5b2dc28e6995dbce9bbe|75000|30|30
hkdf_expand|TD|tamgarun_hkdf_expand.elf|fdc55443814c3830c0942adfc6d5d731f7a9abef922af6536335ffde4b595cff|40000|30|30
sha256|TD|tamgarun_sha256.elf|11f954c3a019acb827a1533a27cced72c766c195850bf4da1cf8f98064ec3579|160000|30|30
sha512|TD|tamgarun_sha512.elf|28b767b8007c640b480106ed1aaa22362743eee415df4f903a2ee69e70b80cc1|200000|30|30
shake256|TD|tamgarun_shake256.elf|ebd29d73df859f5194bb189eb7b72b4317aa8e28af8595fd392c87071ef6ef48|200000|30|30
mldsa_uniform_eta|TD|tamgarun_mldsa_uniform_eta.elf|f9a75603dcd94f83f4c0b35a00422daba01b89c9213651d1b2ee54857f26e386|65000|30|30
mldsa_ntt|TD|tamgarun_mldsa_ntt.elf|814f7f4b5dec8b93ab9e5c38752ac05f171488278b804a5143938471babd3c9d|20000|30|30
mldsa_ntt_r|TD|tamgarun_mldsa_ntt_r.elf|39e8bdad1cdc0e4994e2c98bc48e733f0cc528b3bde50d27c48308b787362f98|20000|30|30
mldsa_ntt_s|TD|tamgarun_mldsa_ntt_s.elf|ad72d4c8e4bfbefb0765a9e2c45c8b66d28b392c53655d95ff84f5a7312386be|20000|30|30
mldsa_p2r_r|TD|tamgarun_mldsa_p2r_r.elf|9ec500fd7436bd30888810146926534bbe05bdbebeba39bdf9b7948a8e29407f|125000|30|30
mldsa_decomp_r|TD|tamgarun_mldsa_decomp_r.elf|9acdd56d10aaccf81b172670b2d574e410c69774c05340e93c4b32a97e978d84|80000|30|30
mldsa_hint_r|TD|tamgarun_mldsa_hint_r.elf|4d4edccff223025d2ed861f268dc3a56ede9a9cfe9902eb46dd4dcfacf1e6b0b|40000|30|30
mldsa_chknorm|TD|tamgarun_mldsa_chknorm.elf|980013223700db99afe7f196007958953ac9ec1f9cbc6d93a0bac0ca08381036|350000|30|30
'
CAL_TAGS='aa clean earlyexit mulx udiv table'

mkdir -p "$OUT/runs" || exit 1
L=$OUT/sweep.log; R=$OUT/results.txt; PY=$OUT/ctfs_parse.py
T0=$(date +%s)
log(){ echo "$(date -u +%Y-%m-%dT%H:%M:%SZ) $*" | tee -a "$L" >&2; }
res(){ echo "$*" | tee -a "$R"; }
CUR=""
on_sig(){ [ -n "$CUR" ] && kill -TERM "$CUR" 2>/dev/null && wait "$CUR" 2>/dev/null; log "STOP operator signal"; exit 130; }
trap on_sig INT TERM HUP

# ---- run parser / combiner (python3 on the device; reads capsules only) ----
cat > "$PY" <<'EOF'
import json, sys, math
def load(base):
    try:
        txt = open(base + ".json").read()
        dec = json.JSONDecoder(); i = 0; caps = []
        while True:
            while i < len(txt) and txt[i].isspace(): i += 1
            if i >= len(txt): break
            o, i = dec.raw_decode(txt, i); caps.append(o)
        return caps[-1] if caps else None
    except Exception:
        return None
def run_summary(c):
    if not c: return None
    s = c.get("samples", {}); n = min(s.get("class0", 0), s.get("class1", 0))
    best, bch = -1.0, "-"
    for name, ch in (c.get("channels") or {}).items():
        v = str(ch.get("verdict", ""))
        if "differs" in v: t = math.inf
        else:
            try: t = abs(float((ch.get("t") or {}).get("max_abs") or 0))
            except Exception: t = 0.0
        if t > best: best, bch = t, name
    leak = list(c.get("leaking_channels") or [])
    v = str(c.get("verdict", "")); err = c.get("error") or ""
    complete = (not err) and n >= 1000 and "INSUFFICIENT" not in v and "without a complete verdict" not in v and "NO VERDICT" not in v
    return dict(n=n, t=best, ch=bch, leak=leak, complete=complete, verdict=v, seq=c.get("seq"))
mode = sys.argv[1]
if mode == "raw":                      # list raw files + sha of one run's capsule
    c = load(sys.argv[2])
    for e in (c or {}).get("per_cpu", []):
        if e.get("raw") and e.get("raw_sha256"): print(e["raw"], e["raw_sha256"])
elif mode == "n":
    r = run_summary(load(sys.argv[2])); print(r["n"] if r else 0)
elif mode == "line":                   # line TAG CORE base_A base_B
    tag, core = sys.argv[2], sys.argv[3]; rs = [run_summary(load(b)) for b in sys.argv[4:]]
    detail = []
    if any(r is None for r in rs):
        n = min([r["n"] for r in rs if r] or [0]); t = max([r["t"] for r in rs if r] or [0]); ch = "-"; verdict = "INCOMPLETE"
    else:
        n = min(r["n"] for r in rs); top = max(rs, key=lambda r: r["t"]); t, ch = top["t"], top["ch"]
        leak = sorted(set(x for r in rs for x in r["leak"]))
        verdict = "LEAK" if leak else ("no leak detected at N" if all(r["complete"] for r in rs) else "INCOMPLETE")
        detail = ["leaking=" + (",".join(leak) or "-"), "capsules=" + ",".join("%05d" % r["seq"] if isinstance(r["seq"], int) else "?" for r in rs)]
    ts = "inf" if t == math.inf else "%.2f" % t
    print("CT %s %s N=%d/class maxabs_t=%s channel=%s verdict=%s" % (tag, core, n, ts, ch, verdict))
    print("CTD %s %s %s" % (tag, core, " ".join(detail)))
EOF

disk_free(){ df -Pm "$STORE" 2>/dev/null | awk 'NR==2{print $4}'; }
disk_gate(){ f=$(disk_free); f=${f:-0}
  if [ "$f" -lt "$DISK_MIN_MB" ]; then log "STOP disk gate: ${f} MB free on $STORE < ${DISK_MIN_MB} MB before $1"; res "STOP disk gate before $1 (${f} MB free)"; exit 3; fi; }

rawpack_run(){ # $1 = run base; pack the raw files its capsule seals
  python3 -I "$PY" raw "$1" | while read -r raw want; do
    [ -f "$raw" ] || continue
    if ! zstd -q -f -3 -T0 "$raw" -o "$raw.zst"; then log "rawpack FAIL zstd $raw"; rm -f "$raw.zst"; continue; fi
    got=$(zstd -dc "$raw.zst" | sha256sum | cut -c1-64)
    if [ "$got" = "$want" ]; then rm -f "$raw"; log "rawpack ok $raw (sha matches capsule)"
    else rm -f "$raw.zst"; log "rawpack MISMATCH $raw kept"; fi
  done; }

run_one(){ # tag file N cap cpu group -> run base path in $RB (no subshell: the disk gate exits the sweep, the trap sees $CUR)
  b=$OUT/runs/$1-cpu$5-$6; RB=$b
  disk_gate "$1 cpu$5 group $6"
  log "START $1 cpu$5 group $6 N=$3/class cap=${4}s"
  "$W" --run "$2" --cpu "$5" --group "$6" --store "$STORE" > "$b.json" 2> "$b.log" &
  CUR=$!; s0=$(date +%s)
  while kill -0 "$CUR" 2>/dev/null; do
    sleep 2
    nm=$(grep -o 'n=[0-9]*+[0-9]*' "$b.log" | tail -1 | sed 's/n=//; s/+/ /' | awk '{print ($1<$2?$1:$2)}')
    nm=${nm:-0}; el=$(( $(date +%s) - s0 ))
    if [ "$nm" -ge "$3" ]; then kill -TERM "$CUR" 2>/dev/null; break; fi
    if [ "$el" -ge "$4" ] && [ "$nm" -ge 1000 ]; then log "cap reached $1 cpu$5 group $6 at n=$nm/class (planned $3)"; kill -TERM "$CUR" 2>/dev/null; break; fi
  done
  wait "$CUR"; rc=$?; CUR=""
  log "END $1 cpu$5 group $6 exit $rc n=$(python3 -I "$PY" n "$b")/class $(( $(date +%s) - s0 ))s"
  tail -2 "$b.log" >> "$L"
  rawpack_run "$b"; }

# ---- preflight (read-only checks; nothing on the device is changed) ----
[ "$(uname -m)" = aarch64 ] || { log "STOP not aarch64"; exit 2; }
[ "$(sha256sum "$W" | cut -c1-64)" = "$W_SHA" ] || { log "STOP witness sha256 differs from $W_SHA ($W)"; exit 2; }
[ "$(cat /proc/sys/kernel/perf_user_access 2>/dev/null)" = 1 ] || { log "STOP kernel.perf_user_access != 1"; exit 2; }
[ "$(cat /sys/devices/system/cpu/cpu6/online 2>/dev/null)" = 1 ] || { log "STOP cpu6 offline"; exit 2; }
if pgrep -f 'eecct-panel.* --run' >/dev/null 2>&1; then log "STOP another EEC-CT run is active (cores would be shared)"; exit 2; fi
command -v zstd >/dev/null 2>&1 || log "WARN zstd missing: raw files stay unpacked (disk gate still applies)"
bad=0
echo "$TARGETS" | while IFS='|' read -r tag dir file sha n c53 c73; do
  [ -n "$tag" ] || continue; eval d=\$$dir
  got=$(sha256sum "$d/$file" 2>/dev/null | cut -c1-64)
  [ "$got" = "$sha" ] || { log "STOP $d/$file sha256 '${got:-missing}' != $sha"; echo x; }
done > "$OUT/.shacheck"
[ -s "$OUT/.shacheck" ] && exit 2
log "SWEEP START witness $W_SHA store $STORE out $OUT device $(cat /sys/firmware/devicetree/base/model 2>/dev/null | tr -d '\0') kernel $(uname -r) disk $(disk_free) MB"
res "# ct_full_sweep $(date -u +%Y-%m-%dT%H:%M:%SZ) witness ${W_SHA%${W_SHA#????????}} cores cpu0 Cortex-A53, cpu6 Cortex-A73; groups A+B per core"

cal_ok=1; cal_done=0
echo "$TARGETS" | grep -v '^$' > "$OUT/.targets"
while IFS='|' read -r tag dir file sha n c53 c73; do
  case " $CAL_TAGS " in *" $tag "*) ;; *)
    if [ "$cal_done" = 0 ]; then cal_done=1
      if [ "$cal_ok" != 1 ]; then res "CAL GATE FAIL"; log "CAL GATE FAIL"; [ "${CTFS_IGNORE_CAL:-0}" = 1 ] || { log "STOP calibration gate"; exit 4; }
      else res "CAL GATE PASS"; log "CAL GATE PASS"; fi
    fi;;
  esac
  el=$(( ($(date +%s) - T0) / 60 ))
  if [ "$el" -ge "$BUDGET_MIN" ]; then log "STOP budget ${BUDGET_MIN} min reached before $tag"; res "STOP budget before $tag"; exit 5; fi
  disk_gate "$tag"
  eval d=\$$dir
  for cc in "0 $c53 A53/cpu0" "6 $c73 A73/cpu6"; do
    set -- $cc; cpu=$1; cap=$2; core=$3
    run_one "$tag" "$d/$file" "$n" "$cap" "$cpu" A; ba=$RB
    run_one "$tag" "$d/$file" "$n" "$cap" "$cpu" B; bb=$RB
    out=$(python3 -I "$PY" line "$tag" "$core" "$ba" "$bb")
    line=$(echo "$out" | grep '^CT '); res "$line"; echo "$out" | grep '^CTD ' >> "$L"
    case " $CAL_TAGS " in *" $tag "*)
      v=${line##*verdict=}
      case "$tag" in aa|clean) [ "$v" = "no leak detected at N" ] || cal_ok=0;; *) [ "$v" = LEAK ] || cal_ok=0;; esac;;
    esac
  done
done < "$OUT/.targets"
log "SWEEP DONE $(( ($(date +%s) - T0) / 60 )) min, disk $(disk_free) MB"
res "# done $(( ($(date +%s) - T0) / 60 )) min"
