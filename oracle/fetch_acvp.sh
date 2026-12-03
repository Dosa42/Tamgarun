#!/usr/bin/env bash
# Fetch NIST ACVP-Server gen-val JSON for ML-KEM / ML-DSA at a pinned commit and store the
# ML-KEM-1024 and ML-DSA-87 subsets under tests/vectors/acvp/ (+ SOURCE.txt with sha256s). ML-KEM-512/768 subsets
# under tests/vectors/acvp_mlkem512_768/.
#   ACVP_REV=<commit>   (default: pinned below)   ACVP_CLONE=<dir> reuse an existing sparse clone
set -euo pipefail
O=$(cd "$(dirname "$0")" && pwd); ROOT=$(dirname "$O")
URL=https://github.com/usnistgov/ACVP-Server.git
REV=${ACVP_REV:-c719d09ba78c58c8a2083f0967c23fafb2e088bc}   # RELEASE/v1.1.0.44, 2026-12-01
D=${ACVP_CLONE:-$(mktemp -d)/ACVP-Server}
if [ ! -d "$D/.git" ]; then
  git clone -q --filter=blob:none --no-checkout "$URL" "$D"
  git -C "$D" sparse-checkout set --no-cone '/gen-val/json-files/ML-KEM-*' '/gen-val/json-files/ML-DSA-*'
fi
git -C "$D" fetch -q --depth 1 origin "$REV" 2>/dev/null || true
git -C "$D" checkout -q "$REV"
[ "$(git -C "$D" rev-parse HEAD)" = "$REV" ] || { echo "ACVP clone not at $REV" >&2; exit 1; }
python3 -I "$O/extract_acvp.py" "$D/gen-val/json-files" "$ROOT/tests/vectors/acvp" "$URL" "$REV"
# ML-KEM-512 / ML-KEM-768 (entry points exported by src/mlkem1024.uagl; tested by tests/test_hosted_diff.py mlkem{512,768}_acvp)
K=$(mktemp -d); cp -r "$D"/gen-val/json-files/ML-KEM-* "$K/"
ACVP_KEEP="ML-KEM=ML-KEM-512,ML-KEM-768" python3 -I "$O/extract_acvp.py" "$K" "$ROOT/tests/vectors/acvp_mlkem512_768" "$URL" "$REV"
