#!/usr/bin/env bash
# Re-run every assembler-hazard repro cited in docs/COMPILER_BUGS.md #74-#84 and docs/UAGL_LANG.md §10.
# Output: what each repro prints when executed (native aarch64; RUNNER for developer pre-checks). Expected-vs-got is printed by the C drivers themselves.
set -u
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../.." && pwd); W=${W:-$(mktemp -d)}
A="python3 -I $ROOT/tools/asm/aarch64_assembler.py"; X=aarch64-linux-gnu-
cp "$D"/*.uagl "$D"/*.c "$W"/; cd "$W"
for f in t w v v2 s l l2 m p strlit_0_8 strlit_300_8; do
  $A $f.uagl >/dev/null 2>&1 || echo "[$f] assembler exit $?"
  n=$(grep -c '// unresolved' $f.s); [ "$n" -gt 0 ] && echo "[$f] // unresolved lines: $n ($(grep -m3 '// unresolved' $f.s | tr -s '\t' ' ' | tr '\n' ';'))"
  ${X}as $f.s -o $f.o 2>&1 | sed "s/^/[$f] gas: /" | head -3
done
run(){ ${X}gcc -static -O1 "$@" 2>&1 | grep -v '^$' | head -3; }
run h.c t.o -o h && ${RUNNER:-} ./h
run ovf.c t.o -o ovf && ${RUNNER:-} ./ovf
run wh.c w.o -o wh && ${RUNNER:-} ./wh
run vh.c v.o v2.o -o vh && ${RUNNER:-} ./vh
run sh.c s.o -o sh && ${RUNNER:-} ./sh
run lh.c l.o l2.o -Wl,--defsym,k=0 -o lh && ${RUNNER:-} ./lh
run mh.c m.o -o mh && ${RUNNER:-} ./mh
run ph.c p.o -o ph && ${RUNNER:-} ./ph
echo "work dir: $W"
