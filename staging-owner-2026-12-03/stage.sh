#!/usr/bin/env bash
# Staged TAMGARUN build (owner fixes of 2026-12-03). Same gates as ../../stack.sh asm + xcheck, copied here and
# pointed at the staged sources; hosted harnesses are cross-built and link-gated only (BUILD ONLY: nothing executed).
#   ./stage.sh asm | xcheck | harness | extra | hashes | all
# Baseline sources in /home/user/stack/src are not read by the build (only by tools/make_stage.py to generate src/).
set -euo pipefail
S=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$S/../.." && pwd)           # /home/user/stack (tools, tests, link gate)
B=$S/build; mkdir -p "$B"
PYASM=$ROOT/tools/asm/aarch64_assembler.py
CASM_SRC=$ROOT/tools/asm/uagl_assembler.c
say(){ printf '\n== %s\n' "$*"; }
die(){ printf 'FAIL: %s\n' "$*" >&2; exit 1; }
is_silicon(){ case "$(uname -m)" in aarch64|arm64) return 0;; *) return 1;; esac; }
cross(){ if is_silicon; then echo ""; else echo aarch64-linux-gnu-; fi; }
sources(){ printf '%s\n' "$S/src/primitives.uagl" "$S/src/mlkem1024.uagl"; }

lint_depth(){ python3 -I - "$@" <<'PY'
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
gate_s(){
  if grep -nE '^\s*// unresolved' "$1"; then die "assembler left unresolved expressions in $1 (silent miscompile)"; fi
  if grep -nE "// params: .*(\('(U8|U16|U32|U64|S8|S16|S32|S64|INT8|INT16|INT32|INT64|UINT8|UINT16|UINT32|UINT64|BOOL|CHAR|PTR|FLOAT|DOUBLE|VOID)',|\('[@][^']*',|\('[^']*\[[^']*',|'UINT64'\))" "$1"; then die "phantom parameter named like a type in $1"; fi
  python3 -I "$ROOT/tools/asm/zinit_gate.py" "$1" || die "struct zero-init overruns the frame record in $1 (COMPILER_BUGS #86)"
}
secbytes(){ local s t out=""; t=$(mktemp) || { echo ERR; return 1; }
  for s in .text .data .rodata; do rm -f "$t"
    if "$(cross)objcopy" -O binary --only-section=$s "$1" "$t" && [ -s "$t" ]; then out="$out$(sha256sum < "$t" | cut -c1-16) "
    else out="${out}ERR "; fi
  done; rm -f "$t"; printf '%s' "$out"; }
secbytes_ok(){ echo "$1" | grep -Eq '^[0-9a-f]{16} [0-9a-f]{16} [0-9a-f]{16} $' && [ "${1%% *}" != e3b0c44298fc1c14 ]; }
undef_none(){ local und; und=$("$(cross)nm" -u "$1" | awk '{print $2}' | sort | tr '\n' ' '); [ -z "$und" ] || die "undefined symbols in $1: '$und'"; }

# build_pair <dir> <files...>: python + C on the concatenation, all gates, section agreement
build_pair(){ local D=$1; shift; mkdir -p "$D/x/c"
  lint_depth "$@"
  cat "$@" > "$D/build_all.uagl"
  python3 -I "$PYASM" "$D/build_all.uagl" | tail -1
  gate_s "$D/build_all.s"; "$(cross)as" "$D/build_all.s" -o "$D/all.o"; undef_none "$D/all.o"
  echo "gate (python): no unresolved markers; no phantom params; zinit ok; undefined symbols = none"
  [ "$B/uagl_c" -nt "$CASM_SRC" ] || gcc -O2 -o "$B/uagl_c" "$CASM_SRC"
  cp "$D/build_all.uagl" "$D/x/c/"; (cd "$D/x/c" && "$B/uagl_c" build_all.uagl >/dev/null)
  gate_s "$D/x/c/build_all.s"; "$(cross)as" "$D/x/c/build_all.s" -o "$D/x/c/all.o"; undef_none "$D/x/c/all.o"
  echo "gate (C): no unresolved markers; no phantom params; zinit ok; undefined symbols = none"
  local ref c; ref=$(secbytes "$D/all.o"); c=$(secbytes "$D/x/c/all.o")
  echo "python: $ref"; echo "C     : $c"
  secbytes_ok "$ref" && secbytes_ok "$c" || die "xcheck: section hashes missing or empty"
  [ "$ref" = "$c" ] || die "C assembler machine code differs"
  echo "xcheck: identical .text/.data/.rodata"
}
asm_xcheck(){ say "asm + xcheck (staged primitives.uagl + mlkem1024.uagl)"; build_pair "$B" $(sources); }

harness(){ say "cross-build hosted harnesses against staged all.o (BUILD ONLY, nothing executed)"
  [ -f "$B/all.o" ] || asm_xcheck
  local cc="$(cross)gcc" h
  for h in prim_harness:prim_test edv_batch:edv_test; do
    "$cc" -std=gnu11 -static -O1 -Wall "$ROOT/tests/${h%%:*}.c" "$B/all.o" -o "$B/${h##*:}"; done
  "$cc" -std=gnu11 -static -O1 -Wall "$ROOT/tests/wycheproof/wp_harness.c" "$B/all.o" -o "$B/wp_harness"
  python3 -I "$ROOT/tools/link_gate.py" --kind c --obj "$B/all.o" "$B/prim_test" "$B/edv_test" "$B/wp_harness" || die "link gate"
  echo "built: $B/prim_test $B/edv_test $B/wp_harness (static aarch64; staged all.o + libc only)"
}

extra(){ say "extra modules (NOT part of the staged TAMGARUN object)"
  python3 -I "$S/tools/symclash.py" "$S/src/primitives.uagl" "$S/src/mlkem1024.uagl" -- "$S"/src/extra/1*.uagl
  python3 -I "$S/tools/symclash.py" "$S/src/primitives.uagl" "$S/src/mlkem1024.uagl" -- "$S"/src/extra/20_mldsa65.uagl || true
  say "candidate object: staged TAMGARUN + ChaCha20-Poly1305 (build check only)"
  build_pair "$B/cand_chacha" $(sources) "$S"/src/extra/10_chacha20.uagl "$S"/src/extra/11_poly1305.uagl "$S"/src/extra/12_chacha20_poly1305.uagl
  say "ML-DSA-65 alone (build check only; clashes with TAMGARUN names)"
  build_pair "$B/alone_mldsa65" "$S"/src/extra/20_mldsa65.uagl || true
}
hashes(){ say "hashes"; ( cd "$B" && sha256sum build_all.uagl build_all.s all.o x/c/build_all.s x/c/all.o prim_test edv_test wp_harness 2>/dev/null ); }
cmd=${1:-all}
case "$cmd" in
  asm|xcheck) asm_xcheck;; harness) harness;; extra) extra;; hashes) hashes;;
  all) asm_xcheck; harness; extra; hashes;;
  *) sed -n 2,5p "$0"; exit 2;;
esac
