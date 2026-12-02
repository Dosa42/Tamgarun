#!/usr/bin/env bash
# One-shot oracle lane: build oracles, check corpus hash, validate every ML-KEM-1024 implementation
# against golden corpus + ACVP, then ACVP ML-DSA-87 against the UAGL exports.
#   MLKEM=shim|uagl selects the aarch64 harnesses (slot_a64/dsa_a64 or slot_a64_uagl/dsa_a64_uagl)
#   SLOT=<aarch64 slot harness> DSA=<aarch64 ML-DSA harness> override them   RUNNER (default: native aarch64)
set -euo pipefail
O=$(cd "$(dirname "$0")" && pwd); ROOT=$(dirname "$O"); V=$ROOT/tests/vectors
"$O/build_oracle.sh"
( cd "$V" && sha256sum -c SHA256SUMS )
R=${RUNNER-}
for h in "$O/build/jade_slot_x86" "$O/build/mlkn_slot_x86" "python3 -I $O/kyberpy_slot.py"; do
  python3 -I "$V/check_mlkem_impl.py" --runner "" -- $h | tail -1
done
case "${MLKEM:-shim}" in shim) SFX=;; uagl) SFX=_uagl;; *) echo "MLKEM must be shim or uagl" >&2; exit 1;; esac
echo "aarch64 slot (${MLKEM:-shim}): ${SLOT:-$O/build/slot_a64$SFX}"
python3 -I "$V/check_mlkem_impl.py" --runner "$R" -- "${SLOT:-$O/build/slot_a64$SFX}" | tail -1
python3 -I "$O/run_acvp_mldsa.py" --runner "$R" "${DSA:-$O/build/dsa_a64$SFX}" | tail -1
