#!/bin/sh
# usage: sh rebuild.sh
#
# src/primitives.uagl -> asm/primitives.s -> build/libtamgarun.a
#
# Runs the UAGL assembler in Rust, Python and C on the source, GNU as on each result, and clang on the
# assembly if it is installed. Every step is compared. Needs cargo, python3, cc and binutils for AArch64.
# Exit code 1 if a step differs.
cd "$(dirname "$0")" || exit 2
R=$(pwd); T=$(mktemp -d) || exit 2; trap 'rm -rf "$T"' EXIT; bad=0
P=aarch64-linux-gnu-; command -v ${P}as > /dev/null 2>&1 || P=
want=$(cut -d' ' -f1 asm/primitives.o.sha256)
say() { if [ "$1" = 0 ]; then echo "identical  $2"; else echo "DIFFERENT  $2"; bad=1; fi; }

CARGO_TARGET_DIR="$T/target" cargo build -q --release --manifest-path assembler/rust/Cargo.toml || exit 2
cc -O2 -w -o "$T/uagl-c" assembler/c/uagl_assembler.c -lm || exit 2
for a in Rust Python C; do
  mkdir "$T/$a" && cp src/primitives.uagl "$T/$a/" && cd "$T/$a" || exit 2
  case $a in
    Rust)   "$T/target/release/uagl-asm" primitives.uagl ;;
    Python) python3 -I "$R/assembler/python/aarch64_assembler.py" primitives.uagl ;;
    C)      "$T/uagl-c" primitives.uagl ;;
  esac > /dev/null || exit 2
  ${P}as -o primitives.o primitives.s || exit 2
  test "$(sha256sum < primitives.o | cut -d' ' -f1)" = "$want"; say $? "object from the $a assembler"
  cd "$R" || exit 2
done
cmp -s "$T/Rust/primitives.s" asm/primitives.s; say $? "asm/primitives.s"

if command -v clang > /dev/null 2>&1; then
  clang --target=aarch64-linux-gnu -c -o "$T/llvm.o" asm/primitives.s || exit 2
  for s in .text .data .rodata; do
    for o in llvm Rust/primitives; do ${P}objcopy -O binary --only-section=$s "$T/$o.o" "$T/$(basename $o)$s"; done
    cmp -s "$T/llvm$s" "$T/primitives$s"; say $? "$s from LLVM"
  done
fi

mkdir -p build && cp "$T/Rust/primitives.o" build/ && rm -f build/libtamgarun.a
${P}ar rcsD build/libtamgarun.a build/primitives.o
echo "object     $(sha256sum < build/primitives.o | cut -d' ' -f1)"
echo "library    build/libtamgarun.a"
exit $bad
