"""kyber-py (pure Python FIPS 203) behind the TAMGARUN slot protocol (see tests/vectors/check_mlkem_impl.py).
Rejections (kyber-py raises ValueError) are reported as rc=1 with zero-filled outputs."""
import sys
from kyber_py.ml_kem import ML_KEM_1024 as K
Z = lambda n: "00" * n
out = sys.stdout
for line in sys.stdin:
    f = line.split()
    if not f:
        continue
    try:
        c, a = f[0], [bytes.fromhex(x) for x in f[1:]]
        if c == "I":
            r = "ID kyber-py-1.2.0 1"
        elif c == "K" and len(a) == 2 and len(a[0]) == len(a[1]) == 32:
            ek, dk = K._keygen_internal(a[0], a[1]); r = f"0 {ek.hex()} {dk.hex()}"
        elif c == "E" and len(a) == 2 and len(a[0]) == 1568 and len(a[1]) == 32:
            try:
                k, ct = K._encaps_internal(a[0], a[1]); r = f"0 {ct.hex()} {k.hex()}"
            except ValueError:
                r = f"1 {Z(1568)} {Z(32)}"
        elif c == "D" and len(a) == 2 and len(a[0]) == 3168 and len(a[1]) == 1568:
            try:
                r = f"0 {K._decaps_internal(a[0], a[1]).hex()}"
            except ValueError:
                r = f"1 {Z(32)}"
        elif c == "CPK" and len(a) == 1 and len(a[0]) == 1568:
            try:
                K._encaps_internal(a[0], bytes(32)); r = "0"
            except ValueError:
                r = "1"
        elif c == "CSK" and len(a) == 1 and len(a[0]) == 3168:
            try:
                K._decaps_internal(a[0], bytes(1568)); r = "0"
            except ValueError:
                r = "1"
        else:
            r = "ERR args" if c in ("K", "E", "D", "CPK", "CSK") else "ERR unsupported"
    except ValueError:
        r = "ERR hex"
    out.write(r + "\n"); out.flush()
