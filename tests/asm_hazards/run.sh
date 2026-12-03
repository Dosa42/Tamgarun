#!/usr/bin/env bash
# Re-run every assembler-hazard repro cited in docs/COMPILER_BUGS.md #74-#84 and docs/UAGL_LANG.md §10.
# Output: what each repro prints when executed (native aarch64; RUNNER for developer pre-checks). Expected-vs-got is printed by
# the C drivers themselves; the lines document open hazards and are not a pass/fail verdict. Exit 1 = a build error or a
# driver that did not run (tools/full_harness.sh then records FAIL; all 8 drivers run = INFO).
set -u
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../.." && pwd); W=${W:-$(mktemp -d)}; mkdir -p "$W" || exit 1
A="python3 -I $ROOT/tools/asm/aarch64_assembler.py"
# toolchain prefix: none on native aarch64 silicon, the cross prefix on a build host (override with CROSS=...)
if [ -n "${CROSS+x}" ]; then X=$CROSS; else case "$(uname -m)" in aarch64|arm64) X="";; *) X=aarch64-linux-gnu-;; esac; fi
cp "$D"/*.uagl "$D"/*.c "$W"/; cd "$W"
# Every assemble / gas / link failure is counted; the script exits 1 when any occurs or a driver did not run, so a run
# in which nothing executed cannot look like a pass. One line per driver: "DRIVER <name> ran exit=<rc>" (or NOT RUN).
# HZ_BUILD_ONLY=1: assemble and link only (build host), no driver is executed.
errs=0; ran=0; DRIVERS="h ovf wh vh sh lh mh ph"
for f in t w v v2 s l l2 m p strlit_0_8 strlit_300_8; do
  $A $f.uagl >/dev/null 2>&1 || { echo "[$f] assembler exit $?"; errs=$((errs+1)); }
  n=$(grep -c '// unresolved' $f.s 2>/dev/null); [ "${n:-0}" -gt 0 ] && echo "[$f] // unresolved lines: $n ($(grep -m3 '// unresolved' $f.s | tr -s '\t' ' ' | tr '\n' ';'))"
  if ${X}as $f.s -o $f.o > $f.gas 2>&1; then [ $f = strlit_300_8 ] && echo "[$f] gas accepted it: #80 (offset > 255) no longer reproduces"
  elif [ $f = strlit_300_8 ]; then echo "[$f] gas rejects it as expected (#80 repro): $(grep -m1 Error $f.gas)"
  else errs=$((errs+1)); sed "s/^/[$f] gas: /" $f.gas | head -3; fi
done
drv(){ # name objects... [extra link args]: link, then run (unless HZ_BUILD_ONLY=1)
  local n=$1 rc; shift
  if ! ${X}gcc -static -O1 $n.c "$@" -o $n > $n.ld 2>&1; then errs=$((errs+1)); grep -v '^$' $n.ld | head -3 | sed "s/^/[$n] link: /"; echo "DRIVER $n NOT RUN (link failed)"; return; fi
  if [ "${HZ_BUILD_ONLY:-0}" = 1 ]; then echo "DRIVER $n built (HZ_BUILD_ONLY=1, not run)"; return; fi
  ${RUNNER:-} ./$n; rc=$?; ran=$((ran+1)); echo "DRIVER $n ran exit=$rc"
}
drv h t.o; drv ovf t.o; drv wh w.o; drv vh v.o v2.o; drv sh s.o; drv lh l.o l2.o -Wl,--defsym,k=0; drv mh m.o; drv ph p.o
echo "HAZARDS drivers=8 ran=$ran build_errors=$errs work_dir=$W"
[ "$errs" = 0 ] || exit 1
[ "${HZ_BUILD_ONLY:-0}" = 1 ] || [ "$ran" = 8 ] || exit 1
exit 0
