#!/usr/bin/env bash
# build_fs.sh — build the freestanding TAMGARUN object build/tamgarun/fs/build_all.o (linked by the panel and the ct-targets).
# TAMGARUN = src/primitives.uagl (owner) + src/mlkem1024.uagl (UAGL ML-KEM-1024 port), concatenated in that order, the same
# concatenation as `./stack.sh asm`. Nothing else is assembled or linked (owner decision 2026-12-02 19:37 UTC).
# The UAGL object must import nothing. The stackcli ELF (runtime/cli.uagl) is not built: its only commands are the
# wire-v1 seal/open of not-owner/src/seal_v1.uagl, which is outside TAMGARUN.
# Env overrides: UAGL_ASM (python assembler), CROSS (toolchain prefix).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
UAGL_ASM=${UAGL_ASM:-$ROOT/tools/asm/aarch64_assembler.py}   # same assembler as ./stack.sh asm
# no prefix on native aarch64 silicon (the A8 builds with its own gcc/as), the cross prefix on a build host
if [ -n "${CROSS+x}" ]; then :; else case "$(uname -m)" in aarch64|arm64) CROSS="";; *) CROSS=aarch64-linux-gnu-;; esac; fi
O=$ROOT/build/tamgarun/fs
mkdir -p "$O"

gate_s(){ # the assembler leaves "// unresolved" lines for constructs it could not lower
  if grep -nE '^\s*// unresolved' "$1"; then echo "FATAL: unresolved lines in $1" >&2; exit 1; fi
  if grep -nE "// params: .*(\('(U8|U16|U32|U64|S8|S16|S32|S64|INT8|INT16|INT32|INT64|UINT8|UINT16|UINT32|UINT64|BOOL|CHAR|PTR|FLOAT|DOUBLE|VOID)',|\('[@][^']*',|\('[^']*\[[^']*',|'UINT64'\))" "$1"; then echo "FATAL: phantom type-named parameter in $1 (COMPILER_BUGS #85)" >&2; exit 1; fi
  python3 -I "$ROOT/tools/asm/zinit_gate.py" "$1" || { echo "FATAL: struct zero-init overruns the frame record in $1 (COMPILER_BUGS #86)" >&2; exit 1; }
}

SRCS=("$ROOT/src/primitives.uagl" "$ROOT/src/mlkem1024.uagl")
for f in "${SRCS[@]}"; do [ -f "$f" ] || { echo "FATAL: missing $f" >&2; exit 1; }; done
cat "${SRCS[@]}" > "$O/build_all.uagl"
python3 -I "$UAGL_ASM" "$O/build_all.uagl"
gate_s "$O/build_all.s"
"${CROSS}as" "$O/build_all.s" -o "$O/build_all.o"
und=$("${CROSS}nm" -u "$O/build_all.o" | awk '{print $2}' | tr '\n' ' ')
[ -z "$und" ] || { echo "FATAL: build_all.o imports '$und' (expected nothing)" >&2; exit 1; }
sha256sum "$O/build_all.uagl" "$O/build_all.s" "$O/build_all.o"
