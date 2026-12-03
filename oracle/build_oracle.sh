#!/usr/bin/env bash
# TAMGARUN oracle lane: reference ML-KEM-1024 builds used to judge the coming UAGL port.
# Idempotent (rebuilds only when an input is newer than its output). Everything lands in oracle/build/.
#   x86-64 host oracles (NOT shipped, NOT aarch64):
#     jade_slot_x86   libjade (formosa) mlkem1024 amd64 AVX2, prebuilt Jasmin asm, slot protocol + CPK/CSK
#     mlkn_slot_x86   mlkem-native v1.3.0 (pinned 398050c8) portable C, slot protocol + CPK/CSK
#     jade_x86        legacy one-shot harness (oracle/jade_harness.c, used by oracle/chk.py)
#   aarch64 (executed natively on aarch64 silicon):
#     slot_a64        MLKEM=shim (default): slot protocol harness on the test-only stand-in
#                     tests/mlkem_slot_shim.c + mlkref.o (mlkem-native) linked with build/all.o
#     slot_a64_uagl   MLKEM=uagl: slot protocol harness on build/mlkem-uagl/all.o (UAGL port, no shim)
#     dsa_a64[_uagl]  ML-DSA-87 ACVP harness on the same object (needs MLKEM=<mode> ./stack.sh asm first)
#                     The object is chosen by MLKEM, never by probing: shim requires mlkem1024_* undefined in
#                     build/all.o, uagl requires them defined in build/mlkem-uagl/all.o; any mismatch is fatal.
# Env: MLKEM=shim|uagl, ALLO=<object> (override; still asserted against MLKEM), LIBJADE=<libjade checkout>
#      (default: vendored subset in ext/libjade), CC, ACC.
# 2026-12-03: the pre-decision objects (build/all.o, build/mlkem-uagl/all.o, build/mlkref.o) moved to build/not-owner/;
# this script is not part of the TAMGARUN pipeline (stack.sh oracle links build/tamgarun/all.o only).
set -euo pipefail
O=$(cd "$(dirname "$0")" && pwd); ROOT=$(dirname "$O"); B=$O/build; mkdir -p "$B"
LIBJADE=${LIBJADE:-$(cd "$(dirname "$0")/.." && pwd)/ext/libjade}
MLKN=$ROOT/ext/mlkem-native; MLKN_REV=398050c877ff4353c96305c6434b63528accfc37
CC=${CC:-gcc}; ACC=${ACC:-aarch64-linux-gnu-gcc}
JASM=$LIBJADE/asm/mlkem/avx2/mlkem1024_avx2_sct.s; JINC=$LIBJADE/src/include
MLKFLAGS=(-O2 -std=c99 -DMLK_CONFIG_PARAMETER_SET=1024 -DMLK_CONFIG_NAMESPACE_PREFIX=mlkref -DMLK_CONFIG_NO_RANDOMIZED_API -I"$MLKN/mlkem")

stale(){ local out=$1; shift; [ -e "$out" ] || return 0; for f in "$@"; do [ "$f" -nt "$out" ] && return 0; done; return 1; }
build(){ local out=$1; shift; local deps=(); while [ "$1" != -- ]; do deps+=("$1"); shift; done; shift
  if stale "$out" "${deps[@]}"; then echo "build  ${out#$ROOT/}"; "$@"; else echo "fresh  ${out#$ROOT/}"; fi; }

[ "$(uname -m)" = x86_64 ] || { echo "x86-64 host required for the libjade oracle" >&2; exit 1; }
grep -q avx2 /proc/cpuinfo || { echo "host lacks AVX2 (libjade avx2 code)" >&2; exit 1; }
[ -f "$JASM" ] || { echo "libjade asm missing: $JASM (set LIBJADE=)" >&2; exit 1; }
[ "$(git -C "$MLKN" rev-parse HEAD)" = "$MLKN_REV" ] || { echo "mlkem-native not at pinned $MLKN_REV" >&2; exit 1; }

H=$O/slot_protocol_harness.c
build "$B/jade_slot_x86" "$H" "$O/slot_jade.c" "$JASM" -- \
  $CC -O2 -DSLOT_HAS_CHECKS -DSLOT_NAME='"libjade-avx2-x86_64"' -I"$JINC" "$H" "$O/slot_jade.c" "$JASM" -o "$B/jade_slot_x86"
build "$B/mlkref_x86.o" "$MLKN/mlkem/mlkem_native.c" -- \
  $CC "${MLKFLAGS[@]}" -c "$MLKN/mlkem/mlkem_native.c" -o "$B/mlkref_x86.o"
build "$B/mlkn_slot_x86" "$H" "$O/slot_mlkn.c" "$B/mlkref_x86.o" -- \
  $CC -O2 -DSLOT_HAS_CHECKS -DSLOT_NAME='"mlkem-native-v1.3.0-x86_64"' "$H" "$O/slot_mlkn.c" "$B/mlkref_x86.o" -o "$B/mlkn_slot_x86"
build "$O/jade_x86" "$O/jade_harness.c" "$JASM" -- \
  $CC -O2 -I"$JINC" "$O/jade_harness.c" "$JASM" -o "$O/jade_x86"

if command -v "$ACC" >/dev/null; then
  MODE=${MLKEM:-shim}
  case "$MODE" in
    shim) ALLO=${ALLO:-$ROOT/build/not-owner/all.o}; SFX=;;
    uagl) ALLO=${ALLO:-$ROOT/build/not-owner/mlkem-uagl/all.o}; SFX=_uagl;;
    *) echo "MLKEM must be shim or uagl (got '$MODE')" >&2; exit 1;;
  esac
  [ -f "$ALLO" ] || { echo "$ALLO missing: run MLKEM=$MODE ./stack.sh asm" >&2; exit 1; }
  # slot provenance assertion: the defined slot must equal the requested mode
  NDEF=$(aarch64-linux-gnu-nm "$ALLO" | grep -cE ' T mlkem1024_(keypair_derand|enc_derand|dec)$' || true)
  NUND=$(aarch64-linux-gnu-nm -u "$ALLO" | grep -cE ' U mlkem1024_(keypair_derand|enc_derand|dec)$' || true)
  if [ "$MODE" = uagl ]; then
    [ "$NDEF" = 3 ] && [ "$NUND" = 0 ] || { echo "FAIL: MLKEM=uagl but $ALLO defines $NDEF/3 slot exports ($NUND undefined)" >&2; exit 1; }
    SLOT=("$ALLO"); NAME='"uagl-port-mlkem-uagl-all.o"'; DX=()
  else
    [ "$NDEF" = 0 ] && [ "$NUND" = 3 ] || { echo "FAIL: MLKEM=shim but $ALLO defines $NDEF slot exports ($NUND/3 undefined)" >&2; exit 1; }
    MREF=$ROOT/build/not-owner/mlkref.o
    if [ ! -f "$MREF" ]; then MREF=$B/mlkref_a64.o
      build "$MREF" "$MLKN/mlkem/mlkem_native.c" -- $ACC "${MLKFLAGS[@]}" -c "$MLKN/mlkem/mlkem_native.c" -o "$MREF"; fi
    SLOT=("$ROOT/tests/mlkem_slot_shim.c" "$MREF"); NAME='"shim-mlkem-native-aarch64"'
    DX=("$ROOT/tests/mlkem_slot_shim.c" "$MREF")
  fi
  # always relink: the output name is per mode, but ALLO may be overridden, so staleness by mtime is not enough
  echo "build  oracle/build/slot_a64$SFX ($MODE: ${ALLO#$ROOT/})"
  $ACC -static -O1 -DSLOT_NAME="$NAME" "$H" "${SLOT[@]}" -o "$B/slot_a64$SFX"
  echo "build  oracle/build/dsa_a64$SFX ($MODE: ${ALLO#$ROOT/})"
  $ACC -static -O1 "$O/dsa_acvp_harness.c" "${DX[@]}" "$ALLO" -o "$B/dsa_a64$SFX"
  # post-link assertion: the slot in the harness is the one the mode asked for
  NREF=$(aarch64-linux-gnu-nm "$B/slot_a64$SFX" | grep -cE ' (mlkref|mlk_)' || true)   # -c, not -q: no SIGPIPE under pipefail
  if [ "$MODE" = uagl ]; then
    [ "$NREF" = 0 ] || { echo "FAIL: $NREF mlkem-native symbols in slot_a64$SFX" >&2; exit 1; }
  else
    [ "$NREF" -gt 0 ] || { echo "FAIL: stand-in missing from slot_a64$SFX" >&2; exit 1; }
  fi
  echo "slot   $MODE -> oracle/build/slot_a64$SFX, oracle/build/dsa_a64$SFX"
else echo "skip   aarch64 targets ($ACC not found)"; fi
echo "oracle build ok"
