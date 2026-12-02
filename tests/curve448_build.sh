#!/usr/bin/env bash
# Build the Curve448 test binary: primitives.uagl ++ curve448.uagl -> .s (gated) -> static aarch64 ELF.
#   tests/curve448_build.sh [OUTDIR]   (default build/c448); prints the harness path.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd); B=${1:-$ROOT/build/c448}; mkdir -p "$B"
X=aarch64-linux-gnu-; case "$(uname -m)" in aarch64|arm64) X="";; esac
cat "$ROOT/src/primitives.uagl" "$ROOT/src/curve448.uagl" > "$B/c448_all.uagl"
python3 -I "$ROOT/tools/asm/aarch64_assembler.py" "$B/c448_all.uagl" >/dev/null
if grep -nE '^\s*// unresolved' "$B/c448_all.s"; then echo "FAIL: unresolved expressions" >&2; exit 1; fi
"${X}as" "$B/c448_all.s" -o "$B/c448_all.o"
und=$("${X}nm" -u "$B/c448_all.o" | awk '{print $2}' | tr '\n' ' ')
[ -z "$und" ] || { echo "FAIL: undefined symbols: $und" >&2; exit 1; }
"${X}gcc" -static -O1 -Wno-unused-result "$ROOT/tests/curve448_harness.c" "$B/c448_all.o" -o "$B/c448_test"
echo "$B/c448_test"
