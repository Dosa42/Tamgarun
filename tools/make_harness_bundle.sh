#!/usr/bin/env bash
# make_harness_bundle.sh - runs on the x86-64 BUILD HOST. Builds every host-side artifact the A8 full harness uses or
# compares against, then packs the tree into build/harness-bundle.tar.zst. Nothing aarch64 is executed here.
#   1. ./stack.sh asm                    build/tamgarun/{build_all.uagl,build_all.s,all.o}
#   2. runtime/build_fs.sh               build/tamgarun/fs/build_all.{uagl,s,o}   (the object panel + ct-targets link)
#   3. HOSTED_BUILD_ONLY=1 ./stack.sh hosted   prim_test, edv_test (reference hashes; the A8 rebuilds them natively)
#   4. wp_harness (Wycheproof), slot_a64 + dsa_a64 (oracle lane) cross-built as reference hashes, same link gates
#   5. panel/build_uagl.sh               tamgarun-panel static ELF (the A8 runs this ELF; no cargo there)
#   6. ct-targets/build.sh               EEC-CT target ELFs; each sha256 must equal the TARGETS table of ct_full_sweep.sh
#   7. build-tree purity: every ELF / object under build/ (except build/not-owner/), ct-targets/build and panel/target
#      passes the deny-list gate, so no binary linked with not-owner or reference code sits next to the harness ELFs
#   8. stage + pack: stack/ (TAMGARUN only: no not-owner/, no legacy/, no ext/, no build caches, panel/target = final ELF),
#      owner/ufa_baremetal/ (owner K-check auditor), eecct/controls/ (EEC-CT controls), MANIFEST.sha256 (every file),
#      BUNDLE_INFO.txt; reference hashes of the host-built objects in stack/build/harness-ref/.
# Output: build/harness-bundle.tar.zst (+ .sha256) and build/harness-bundle.manifest.sha256.
# Unpack on the A8:  mkdir -p /root/tamgarun-harness && zstd -dc harness-bundle.tar.zst | tar -C /root/tamgarun-harness -xf -
# Env: UFA_BAREMETAL_ROOT (dir holding ufa_baremetal/), EECCT_CONTROLS (control ELF dir), ZSTD_LEVEL (default 19).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
B=$ROOT/build/tamgarun; X=aarch64-linux-gnu-
REF=$ROOT/build/harness-ref; STAGE=$ROOT/build/harness-stage; OUTB=$ROOT/build/harness-bundle.tar.zst
UFA_SRC=${UFA_BAREMETAL_ROOT:-/home/user/owner-uploads/2026-12-02b/57de9249-ufa_baremetal}
CTL_SRC=${EECCT_CONTROLS:-/home/user/eec-ct/controls/build}
LG="python3 -I $ROOT/tools/link_gate.py"   # one gate for every ELF: full deny-list + positive gate (tools/link_gate.py)
say(){ printf '\n== %s\n' "$*"; }
die(){ printf 'FATAL: %s\n' "$*" >&2; exit 1; }
for t in ${X}gcc ${X}as ${X}nm ${X}objcopy zstd tar sha256sum cargo python3; do command -v "$t" >/dev/null || die "missing $t"; done
[ -d "$UFA_SRC/ufa_baremetal" ] || die "owner auditor not found in $UFA_SRC"
cd "$ROOT"

say "1-3 asm, freestanding object, hosted harnesses (build only)"
./stack.sh asm | tail -2
./runtime/build_fs.sh
HOSTED_BUILD_ONLY=1 ./stack.sh hosted | tail -2

say "4 wycheproof + oracle-lane harnesses (reference hashes)"
mkdir -p "$REF"
${X}gcc -std=gnu11 -static -O1 -Wall tests/wycheproof/wp_harness.c "$B/all.o" -o "$B/wp_harness"
${X}gcc -static -O1 -DSLOT_NAME='"uagl-tamgarun-all.o"' oracle/slot_protocol_harness.c "$B/all.o" -o "$REF/slot_a64"
${X}gcc -static -O1 oracle/dsa_acvp_harness.c "$B/all.o" -o "$REF/dsa_a64"
$LG --kind c --obj "$B/all.o" "$B/wp_harness" "$REF/slot_a64" "$REF/dsa_a64" || die "link gate: harnesses"

say "5 panel (cargo, aarch64 musl static)"
./panel/build_uagl.sh | tail -3
PANEL=panel/target/aarch64-unknown-linux-musl/release/tamgarun-panel
$LG --kind rust --obj "$B/fs/build_all.o" "$PANEL" || die "link gate: panel"

say "6 ct-targets"
./ct-targets/build.sh > /dev/null
bad=0
while IFS='|' read -r tag dir file sha n a b; do
  [ -n "$tag" ] || continue
  case $dir in TD) f=ct-targets/build/$file;; CD) f=$CTL_SRC/$file;; *) continue;; esac
  got=$(sha256sum "$f" 2>/dev/null | cut -c1-64)
  [ "$got" = "$sha" ] || { echo "MISMATCH $f ${got:-missing} != $sha (ct_full_sweep.sh TARGETS)"; bad=1; }
done < <(sed -n "/^TARGETS='/,/^'/p" tools/ct_full_sweep.sh | sed '1d;$d')
[ "$bad" = 0 ] || die "ct ELF hashes differ from the sweep table"
echo "all sweep targets and controls match the ct_full_sweep.sh TARGETS table"

say "7 build-tree purity (deny-list on every ELF / object outside build/not-owner)"
mapfile -t ELFS < <(find build ct-targets/build panel/target -path build/not-owner -prune -o -path build/harness-stage -prune -o \
  -type f \( -name '*.o' -o -name '*.elf' -o -perm -u+x \) -print 2>/dev/null | while read -r f; do
    [ "$(head -c 4 "$f" | od -An -tx1 | tr -d ' ')" = 7f454c46 ] && echo "$f"; done | grep -v '/deps/\|/build/[^/]*-[0-9a-f]\{16\}/' | sort)
$LG --kind deny "${ELFS[@]}" | tail -3 || die "build tree holds an ELF with deny-list symbols outside build/not-owner"
DBG=$(${X}nm --defined-only "$B/all.o" | awk '{print $3}' | grep -cE '_dbg_|_debug_|dump_state' || true)
echo "advisory: $DBG debug symbols (_dbg_|_debug_|dump_state) defined in build/tamgarun/all.o (src/primitives.uagl; removal is an owner decision)"

say "reference hashes (host-built)"
{ for f in build/tamgarun/build_all.uagl build/tamgarun/build_all.s build/tamgarun/all.o \
           build/tamgarun/fs/build_all.uagl build/tamgarun/fs/build_all.s build/tamgarun/fs/build_all.o \
           build/tamgarun/prim_test build/tamgarun/edv_test build/tamgarun/wp_harness \
           build/harness-ref/slot_a64 build/harness-ref/dsa_a64 "$PANEL" panel/kat/tamgarun.kat; do sha256sum "$f"; done
  (cd ct-targets/build && sha256sum *.elf | sed 's#  #  ct-targets/build/#'); } > "$REF/host.sha256"
{ for o in all.o fs/build_all.o; do for s in .text .data .rodata; do
    printf '%s  %s\n' "$(${X}objcopy -O binary --only-section=$s "$B/$o" /dev/stdout | sha256sum | cut -c1-64)" "$o$s"; done; done; } > "$REF/host.sections.sha256"
{ echo "built: $(date -u +%Y-%m-%dT%H:%M:%SZ) on $(uname -m) (build host; nothing aarch64 executed)"
  echo "gcc: $(${X}gcc -dumpfullversion)  as: $(${X}as --version | head -1)  rustc: $(rustc --version 2>/dev/null)"; } > "$REF/host-toolchain.txt"
cat "$REF/host.sha256" | head -13

say "8 stage + pack"
rm -rf "$STAGE"; mkdir -p "$STAGE/stack" "$STAGE/owner" "$STAGE/eecct/controls"
tar -C "$ROOT" -cf - \
  --exclude=./ext --exclude=./build --exclude=./panel/target --exclude=./panel/target-uagl \
  --exclude=./oracle/build --exclude=./oracle/jade_x86 --exclude=./ct-targets/build \
  --exclude=./not-owner --exclude=./legacy \
  --exclude='__pycache__' --exclude='*.pyc' --exclude='.pytest_cache' . | tar -C "$STAGE/stack" -xf -
( cd "$ROOT" && tar -cf - build/tamgarun/build_all.uagl build/tamgarun/build_all.s build/tamgarun/all.o \
    build/tamgarun/prim_test build/tamgarun/edv_test build/tamgarun/wp_harness build/tamgarun/fs/build_all.uagl \
    build/tamgarun/fs/build_all.s build/tamgarun/fs/build_all.o build/harness-ref "$PANEL" \
    ct-targets/build/SHA256SUMS $(cd "$ROOT" && ls ct-targets/build/*.elf) ) | tar -C "$STAGE/stack" -xf -
( cd "$UFA_SRC" && tar -cf - --exclude='__pycache__' --exclude='*.pyc' ufa_baremetal K03_REFINEMENT_2026-12-02.md ) | tar -C "$STAGE/owner" -xf -
cp "$CTL_SRC"/control_*.elf "$STAGE/eecct/controls/"; (cd "$STAGE/eecct/controls" && sha256sum control_*.elf > SHA256SUMS)
( cd "$STAGE" && find . -type f ! -name MANIFEST.sha256 ! -name BUNDLE_INFO.txt -print0 | sort -z | xargs -0 sha256sum ) > "$STAGE/MANIFEST.sha256"
M=$(sha256sum "$STAGE/MANIFEST.sha256" | cut -c1-64)
{ echo "TAMGARUN full-harness bundle"
  echo "bundle_sha256_of_tree_manifest: $M"
  echo "files: $(wc -l < "$STAGE/MANIFEST.sha256")  uncompressed: $(du -sk "$STAGE" | cut -f1) KiB"
  cat "$REF/host-toolchain.txt"
  echo "all.o: $(awk '$2=="build/tamgarun/all.o"{print $1}' "$REF/host.sha256")"
  echo "fs/build_all.o: $(awk '$2=="build/tamgarun/fs/build_all.o"{print $1}' "$REF/host.sha256")"
  echo "tamgarun-panel: $(awk '$2 ~ /tamgarun-panel$/{print $1}' "$REF/host.sha256")"
  echo "kat bundle: $(cat panel/kat/tamgarun.kat.sha256 | head -c 64)"
  echo "EEC-CT witness expected on the device: eecct-panel-mc3 $(sed -n 's/^W_SHA=//p' tools/ct_full_sweep.sh)"
  echo "unpack: mkdir -p /root/tamgarun-harness && zstd -dc harness-bundle.tar.zst | tar -C /root/tamgarun-harness -xf -"
  echo "run:    cd /root/tamgarun-harness/stack && setsid nohup bash tools/full_harness.sh > /root/harness-full.out 2>&1 &"
} > "$STAGE/BUNDLE_INFO.txt"
tar -C "$STAGE" --sort=name --owner=0 --group=0 --numeric-owner -cf - . | zstd -q -f -T0 "-${ZSTD_LEVEL:-19}" -o "$OUTB"
cp "$STAGE/MANIFEST.sha256" "$ROOT/build/harness-bundle.manifest.sha256"
(cd "$ROOT/build" && sha256sum harness-bundle.tar.zst > harness-bundle.tar.zst.sha256)
rm -rf "$STAGE"
echo "bundle: $OUTB  $(stat -c %s "$OUTB") bytes  sha256 $(cut -c1-64 "$OUTB.sha256")"
echo "tree manifest: $M ($(wc -l < "$ROOT/build/harness-bundle.manifest.sha256") files)"
