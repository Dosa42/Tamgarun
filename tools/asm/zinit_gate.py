"""COMPILER_BUGS #86 gate: a struct `= 0` zero-init loop stores 16 bytes per step, so a struct whose size is not a
multiple of 16 is over-written by up to 15 bytes. Fatal when that reaches the saved X29/X30 frame record."""
import re, sys
L = open(sys.argv[1]).read().split('\n'); fn = None; alloc = 0; bad = []
def imm(l):
    m = re.search(r'#(\d+)(?:, LSL #(\d+))?', l); return (int(m.group(1)) << int(m.group(2) or 0)) if m else None
for i, l in enumerate(L):
    m = re.match(r'^([A-Za-z_]\w*):$', l)
    if m: fn, alloc = m.group(1), 0
    if 'SUB' in l and 'SP, SP' in l and '#' in l: alloc += imm(l)
    if '// zero-init cursor' in l:
        s, e, k = imm(l) or 0, 0, i + 1
        while not L[k].startswith('.'):
            if re.search(r'ADD\s+X11, X1[01]', L[k]) and imm(L[k]) is not None: e += imm(L[k])
            k += 1
        if (s + (e + 15) // 16 * 16) > alloc: bad.append(f"{fn}: struct at +{s} size {e} zero-filled to +{s + (e + 15) // 16 * 16} > frame {alloc}")
for b in bad: print("FATAL #86:", b)
sys.exit(1 if bad else 0)
