"""Curve448 tests for src/curve448.uagl (X448 RFC 7748, Ed448 RFC 8032 §5.2).

Usage: python3 -I tests/test_curve448.py <aarch64 harness from tests/curve448_build.sh> [N_RANDOM]
Env:   RUNNER  optional developer pre-check runner (default: native aarch64 silicon)
       C448_SEED    RNG seed (default 448)

Oracles: RFC vectors (tests/curve448_vectors.json, parsed from the RFC texts), the `cryptography`
package (X448, Ed448 without context), and a pure-Python RFC 8032 Ed448 / RFC 7748 X448 reference
below (needed for contexts, which `cryptography` cannot express).  The Python reference is itself
checked against the RFC vectors and `cryptography` before it is used as an oracle.
"""
import hashlib, json, os, random, subprocess, sys, time
from cryptography.hazmat.primitives.asymmetric.x448 import X448PrivateKey, X448PublicKey
from cryptography.hazmat.primitives.asymmetric.ed448 import Ed448PrivateKey, Ed448PublicKey
from cryptography.hazmat.primitives import serialization
from cryptography.exceptions import InvalidSignature

# ───────────────────────────── pure-Python reference ─────────────────────────────
p = 2**448 - 2**224 - 1
L = 2**446 - 13818066809895115352007386748515426880336692474882178609894547503885
d = -39081 % p
GX = 224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710
GY = 298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660


def ref_x448(k, u):
    k = bytearray(k); k[0] &= 252; k[55] |= 128
    k = int.from_bytes(k, 'little'); x1 = int.from_bytes(u, 'little') % p
    x2, z2, x3, z3, sw = 1, 0, x1, 1, 0
    for t in range(447, -1, -1):
        kt = (k >> t) & 1; sw ^= kt
        if sw: x2, x3, z2, z3 = x3, x2, z3, z2
        sw = kt
        A = (x2 + z2) % p; AA = A * A % p; B = (x2 - z2) % p; BB = B * B % p; E = (AA - BB) % p
        C = (x3 + z3) % p; D = (x3 - z3) % p; DA = D * A % p; CB = C * B % p
        x3 = (DA + CB) ** 2 % p; z3 = x1 * (DA - CB) ** 2 % p; x2 = AA * BB % p; z2 = E * (AA + 39081 * E) % p
    if sw: x2, x3, z2, z3 = x3, x2, z3, z2
    return (x2 * pow(z2, p - 2, p) % p).to_bytes(56, 'little')


def padd(P, Q):
    x1, y1, z1 = P; x2, y2, z2 = Q
    A = z1 * z2 % p; B = A * A % p; C = x1 * x2 % p; D = y1 * y2 % p; E = d * C * D % p
    F = (B - E) % p; G = (B + E) % p; H = (x1 + y1) * (x2 + y2) % p
    return (A * F * (H - C - D) % p, A * G * (D - C) % p, F * G % p)


def pmul(s, P):
    Q = (0, 1, 1)
    while s:
        if s & 1: Q = padd(Q, P)
        P = padd(P, P); s >>= 1
    return Q


def penc(P):
    x, y, z = P; zi = pow(z, p - 2, p); x = x * zi % p; y = y * zi % p
    return y.to_bytes(56, 'little') + bytes([(x & 1) << 7])


def pdec(b):
    """RFC 8032 §5.2.3 strict decoding; None on failure"""
    if len(b) != 57 or b[56] & 0x7f: return None
    sgn = b[56] >> 7; y = int.from_bytes(b[:56], 'little')
    if y >= p: return None
    u = (y * y - 1) % p; v = (d * y * y - 1) % p
    x = u ** 3 * v * pow(u ** 5 * v ** 3 % p, (p - 3) // 4, p) % p
    if v * x * x % p != u: return None
    if x == 0 and sgn: return None
    if x & 1 != sgn: x = p - x
    return (x, y, 1)


BASE = (GX, GY, 1)


def shake(b): return hashlib.shake_256(b).digest(114)
def dom4(ctx): return b'SigEd448' + bytes([0, len(ctx)]) + ctx


def ref_expand(sk):
    h = bytearray(shake(sk)); a = bytearray(h[:57]); a[0] &= 252; a[56] = 0; a[55] |= 128
    return int.from_bytes(a, 'little'), bytes(h[57:])


def ref_pk(sk): return penc(pmul(ref_expand(sk)[0], BASE))


def ref_sign(sk, msg, ctx=b''):
    s, prefix = ref_expand(sk); A = penc(pmul(s, BASE))
    r = int.from_bytes(shake(dom4(ctx) + prefix + msg), 'little') % L
    R = penc(pmul(r, BASE))
    k = int.from_bytes(shake(dom4(ctx) + R + A + msg), 'little') % L
    return R + ((r + k * s) % L).to_bytes(57, 'little')


def ref_verify(sig, msg, ctx, pk):
    """strict, cofactorless (encoding of [S]B - [k]A compared with R), like the UAGL code"""
    if len(ctx) > 255 or len(sig) != 114: return -1
    A = pdec(pk); R = pdec(sig[:57]); S = int.from_bytes(sig[57:], 'little')
    if A is None or R is None or S >= L: return -1
    k = int.from_bytes(shake(dom4(ctx) + sig[:57] + pk + msg), 'little') % L
    negA = ((p - A[0]) % p, A[1], A[2])
    return 0 if penc(padd(pmul(S, BASE), pmul(k, negA))) == sig[:57] else -1


# ───────────────────────────── harness driver ─────────────────────────────
def hx(b): return b.hex() if b else '-'


class Batch:
    def __init__(self): self.cmds, self.checks = [], []

    def add(self, cmd, check):
        self.cmds.append(cmd); self.checks.append(check)

    def run(self, binary, runner):
        argv = ([runner] if runner and runner != 'env' else []) + [binary]
        r = subprocess.run(argv, input='\n'.join(self.cmds) + '\n', capture_output=True, text=True)
        out = r.stdout.split('\n')
        if r.returncode != 0 or len(out) < len(self.cmds):
            sys.exit(f"harness failed rc={r.returncode} lines={len(out)}/{len(self.cmds)} stderr={r.stderr[:500]}")
        return [chk(line) for chk, line in zip(self.checks, out)]


class Tally:
    def __init__(self): self.groups = {}; self.fail = []

    def rec(self, group, ok, what):
        g = self.groups.setdefault(group, [0, 0]); g[0 if ok else 1] += 1
        if not ok: self.fail.append(f"{group}: {what}")


def main():
    if len(sys.argv) < 2: sys.exit(__doc__)
    binary = sys.argv[1]; nrand = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    runner = os.environ.get('RUNNER', '')
    rng = random.Random(int(os.environ.get('C448_SEED', '448')))
    V = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'curve448_vectors.json')))
    T = Tally()

    # 0. the Python reference against RFC vectors and `cryptography` (before trusting it)
    for v in V['x448']:
        T.rec('pyref-selfcheck', ref_x448(bytes.fromhex(v['k']), bytes.fromhex(v['u'])).hex() == v['out'], 'x448 vec')
    for v in V['ed448']:
        sk, msg, ctx = (bytes.fromhex(v[k]) for k in ('sk', 'msg', 'ctx'))
        T.rec('pyref-selfcheck', ref_pk(sk).hex() == v['pk'], v['name'] + ' pk')
        T.rec('pyref-selfcheck', ref_sign(sk, msg, ctx).hex() == v['sig'], v['name'] + ' sig')
        T.rec('pyref-selfcheck', ref_verify(bytes.fromhex(v['sig']), msg, ctx, bytes.fromhex(v['pk'])) == 0, v['name'] + ' ver')
    for _ in range(8):
        sk = rng.randbytes(57); msg = rng.randbytes(rng.randrange(0, 200))
        c = Ed448PrivateKey.from_private_bytes(sk)
        T.rec('pyref-selfcheck', ref_sign(sk, msg) == c.sign(msg), 'vs cryptography')

    b = Batch()
    # 1. RFC 7748 §5.2 single-shot, iterations, §6.2 DH
    for i, v in enumerate(V['x448']):
        b.add(f"x {v['k']} {v['u']}", lambda o, v=v, i=i: T.rec('rfc7748-5.2', o == v['out'], f'vector {i}'))
    five = (b'\x05' + bytes(55)).hex()
    for n, key in ((1, 'one'), (1000, '1,000')):
        b.add(f"xi {five} {five} {n}", lambda o, key=key: T.rec('rfc7748-5.2-iter', o == V['x448_iter'][key], key))
    dh = V['x448_dh']
    b.add(f"xb {dh['a']}", lambda o: T.rec('rfc7748-6.2', o == dh['A'], 'A = X448(a,5)'))
    b.add(f"xb {dh['b']}", lambda o: T.rec('rfc7748-6.2', o == dh['B'], 'B = X448(b,5)'))
    b.add(f"x {dh['a']} {dh['B']}", lambda o: T.rec('rfc7748-6.2', o == dh['K'], 'K = X448(a,B)'))
    b.add(f"x {dh['b']} {dh['A']}", lambda o: T.rec('rfc7748-6.2', o == dh['K'], 'K = X448(b,A)'))

    # 2. RFC 8032 §7.4
    for v in V['ed448']:
        b.add(f"pk {v['sk']}", lambda o, v=v: T.rec('rfc8032-7.4', o == v['pk'], v['name'] + ' pk'))
        b.add(f"s {v['sk']} {v['msg'] or '-'} {v['ctx'] or '-'}",
              lambda o, v=v: T.rec('rfc8032-7.4', o == '0 ' + v['sig'], v['name'] + ' sig ' + o[:20]))
        b.add(f"v {v['sig']} {v['msg'] or '-'} {v['ctx'] or '-'} {v['pk']}",
              lambda o, v=v: T.rec('rfc8032-7.4', o == '0', v['name'] + ' verify'))

    # 3. random differential
    lowres = {}
    for i in range(2 * nrand):
        k, u = rng.randbytes(56), rng.randbytes(56)
        if i % 10 == 0: u = (int.from_bytes(u, 'little') % (2**448 - p) + p).to_bytes(56, 'little')  # non-canonical u
        try: exp = X448PrivateKey.from_private_bytes(k).exchange(X448PublicKey.from_public_bytes(u)).hex()
        except ValueError: exp = ref_x448(k, u).hex()
        b.add(f"x {k.hex()} {u.hex()}", lambda o, exp=exp: T.rec('random-x448-vs-cryptography', o == exp, exp[:16]))
    for _ in range(nrand):
        k = rng.randbytes(56)
        exp = X448PrivateKey.from_private_bytes(k).public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw).hex()
        b.add(f"xb {k.hex()}", lambda o, exp=exp: T.rec('random-x448_base-vs-cryptography', o == exp, exp[:16]))
    lens = [0, 1, 2, 56, 57, 113, 114, 135, 136, 137, 271, 272, 1000, 5000]
    signed = []
    for i in range(2 * nrand):
        sk = rng.randbytes(57); mlen = lens[i] if i < len(lens) else rng.randrange(0, 600)
        msg = rng.randbytes(mlen); c = Ed448PrivateKey.from_private_bytes(sk)
        pk = c.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw); sig = c.sign(msg)
        b.add(f"pk {sk.hex()}", lambda o, pk=pk: T.rec('random-ed448-pk-vs-cryptography', o == pk.hex(), pk.hex()[:16]))
        b.add(f"s {sk.hex()} {hx(msg)} -", lambda o, sig=sig: T.rec('random-ed448-sign-vs-cryptography', o == '0 ' + sig.hex(), o[:20]))
        b.add(f"v {sig.hex()} {hx(msg)} - {pk.hex()}", lambda o: T.rec('random-ed448-verify-valid', o == '0', o))
        signed.append((sk, msg, b'', pk, sig))
    for i in range(nrand + 20):
        sk = rng.randbytes(57); msg = rng.randbytes(rng.randrange(0, 400))
        clen = [1, 255, 254, 136, 135][i] if i < 5 else rng.randrange(1, 256)
        ctx = rng.randbytes(clen); sig = ref_sign(sk, msg, ctx); pk = ref_pk(sk)
        b.add(f"s {sk.hex()} {hx(msg)} {ctx.hex()}", lambda o, sig=sig: T.rec('random-ed448ctx-sign-vs-pyref', o == '0 ' + sig.hex(), o[:20]))
        b.add(f"v {sig.hex()} {hx(msg)} {ctx.hex()} {pk.hex()}", lambda o: T.rec('random-ed448ctx-verify-valid', o == '0', o))
        signed.append((sk, msg, ctx, pk, sig))

    # 4. negative tests (each also checked against the Python strict reference)
    openssl_info = {}

    def neg(group, sig, msg, ctx, pk, want=-1):
        r = ref_verify(sig, msg, ctx, pk)
        if not ctx and not group.startswith(('tampered', 'truncated', 'extended', 'added', 'S-plus')):
            try: Ed448PublicKey.from_public_bytes(pk).verify(sig, msg); c = 0
            except (InvalidSignature, ValueError): c = -1
            openssl_info[group] = c
        T.rec('negative-pyref-agrees', r == want, f'{group} ref={r}')
        b.add(f"v {sig.hex()} {hx(msg)} {hx(ctx)} {pk.hex()}", lambda o, g=group, w=want: T.rec('negative-' + g, o == str(w), o))

    for sk, msg, ctx, pk, sig in signed[:: max(1, len(signed) // 60)]:
        for _ in range(2):
            j = rng.randrange(114 * 8); s2 = bytearray(sig); s2[j // 8] ^= 1 << (j % 8)
            if bytes(s2) != sig: neg('tampered-sig', bytes(s2), msg, ctx, pk)
        if msg:
            j = rng.randrange(len(msg) * 8); m2 = bytearray(msg); m2[j // 8] ^= 1 << (j % 8)
            neg('tampered-msg', sig, bytes(m2), ctx, pk)
            neg('truncated-msg', sig, msg[:-1], ctx, pk)
        neg('extended-msg', sig, msg + b'\x00', ctx, pk)
        j = rng.randrange(456); p2 = bytearray(pk); p2[j // 8] ^= 1 << (j % 8)
        neg('tampered-pk', sig, msg, ctx, bytes(p2))
        if ctx:
            c2 = bytearray(ctx); c2[0] ^= 0x40
            neg('tampered-ctx', sig, msg, bytes(c2), pk)
            neg('dropped-ctx', sig, msg, b'', pk)
            neg('truncated-ctx', sig, msg, ctx[:-1], pk)
        else:
            neg('added-ctx', sig, msg, b'\x00', pk)
        S = int.from_bytes(sig[57:], 'little')
        neg('S-plus-L', sig[:57] + (S + L).to_bytes(57, 'little'), msg, ctx, pk)
    sk, msg, ctx, pk, sig = signed[0]
    neg('S-equals-L', sig[:57] + L.to_bytes(57, 'little'), msg, ctx, pk)
    neg('S-all-ff', sig[:57] + b'\xff' * 57, msg, ctx, pk)
    neg('S-2^446', sig[:57] + (2**446).to_bytes(57, 'little'), msg, ctx, pk)
    neg('pk-byte56-lowbits', sig, msg, ctx, pk[:56] + bytes([pk[56] | 1]))
    neg('R-byte56-lowbits', sig[:56] + bytes([sig[56] | 0x40]) + sig[57:], msg, ctx, pk)

    # crafted points: identity O = (0, 1); low-order (0, -1)
    ident = (1).to_bytes(56, 'little') + b'\x00'
    msg = b'curve448 crafted'
    r = 0x1234567 * 1000003 % L; Rb = penc(pmul(r, BASE)); sig_id = Rb + r.to_bytes(57, 'little')
    neg('identity-pk-canonical-accepted', sig_id, msg, b'', ident, want=0)          # A = O: [S]B = R
    for name, y, sgn in (('pk-noncanonical-y=p+1', p + 1, 0), ('pk-y=p', p, 0), ('pk-y=2^448-1', 2**448 - 1, 0),
                         ('pk-x0-sign1-y=1', 1, 1), ('pk-x0-sign1-y=p-1', p - 1, 1)):
        neg(name, sig_id, msg, b'', y.to_bytes(56, 'little') + bytes([sgn << 7]))
    sk = rng.randbytes(57); s, _ = ref_expand(sk); pk = ref_pk(sk)
    for name, Rbytes, want in (('R-identity-canonical-accepted', ident, 0),
                               ('R-noncanonical-y=p+1', (p + 1).to_bytes(56, 'little') + b'\x00', -1),
                               ('R-x0-sign1-y=1', (1).to_bytes(56, 'little') + b'\x80', -1),
                               ('R-x0-sign1-y=p-1', (p - 1).to_bytes(56, 'little') + b'\x80', -1)):
        k = int.from_bytes(shake(dom4(b'') + Rbytes + pk + msg), 'little') % L
        neg(name, Rbytes + (k * s % L).to_bytes(57, 'little'), msg, b'', pk, want=want)  # r = 0: R = O

    # context length handling (> 255 rejected by both sign and verify)
    sk, msg, ctx, pk, sig = signed[0]
    for cl, want in ((255, 0), (256, -1), (1000, -1), (2**32, -1), (2**63 + 5, -1)):
        ok_sig = ref_sign(sk, msg, bytes(cl)) if cl <= 255 else None
        b.add(f"sl {sk.hex()} {hx(msg)} {cl}", lambda o, w=want, cl=cl: T.rec('ctxlen-sign', o == str(w), f'{cl}: {o}'))
        if ok_sig:
            b.add(f"vl {ok_sig.hex()} {hx(msg)} {cl} {pk.hex()}", lambda o, cl=cl: T.rec('ctxlen-verify', o == '0', f'{cl}: {o}'))
        else:
            b.add(f"vl {sig.hex()} {hx(msg)} {cl} {pk.hex()}", lambda o, cl=cl: T.rec('ctxlen-verify', o == '-1', f'{cl}: {o}'))

    # 5. X448 low-order / special u: must match the reference; whether the output is all-zero is reported
    special = {'u=0': 0, 'u=1': 1, 'u=p-1': p - 1, 'u=p (nc 0)': p, 'u=p+1 (nc 1)': p + 1}
    for name, uval in special.items():
        k = rng.randbytes(56)
        b.add(f"x {k.hex()} {uval.to_bytes(56, 'little').hex()}",
              lambda o, name=name, k=k, uval=uval: (lowres.__setitem__(name, o),
                                                    T.rec('x448-special-u-vs-pyref', o == ref_x448(k, uval.to_bytes(56, 'little')).hex(), name)))

    # 6. secret residue on the stack after ed448_sign (seed expansion, nonce, scalar limbs)
    residue = {}
    for i in range(3):
        sk = rng.randbytes(57); msg = rng.randbytes(40); h = shake(sk); s_, prefix = ref_expand(sk)
        r_ = int.from_bytes(shake(dom4(b'') + prefix + msg), 'little') % L
        pats = [h[j:j + 8] for j in range(0, 106, 8)]                      # expanded seed (h, prefix)
        pats += [((s_ >> (28 * j)) & 0xfffffff).to_bytes(8, 'little') for j in range(16)]   # scalar limbs
        pats += [((r_ >> (28 * j)) & 0xfffffff).to_bytes(8, 'little') for j in range(16)]   # nonce limbs
        pats = [q for q in pats if q.count(0) < 5]
        def chk(o, pats=pats, i=i):
            rc, dump = o.split(' '); mem = bytes.fromhex(dump)
            hits = sum(mem.count(q) for q in pats); residue[i] = (hits, sum(1 for x in mem if x))
            T.rec('stack-residue-after-sign(weak-pattern-check)', rc == '0' and hits == 0, f'{hits} secret 8-byte patterns found')
        b.add(f"w {sk.hex()} {msg.hex()}", chk)

    t0 = time.time(); b.run(binary, runner); dt = time.time() - t0
    tot_ok = tot_bad = 0
    for g, (ok, bad) in sorted(T.groups.items()):
        print(f"  {g:42s} {ok:5d} pass {bad:4d} fail"); tot_ok += ok; tot_bad += bad
    for name, o in lowres.items():
        print(f"  x448 {name:14s} -> {'all-zero' if o == '00' * 56 else o}")
    for i, (hits, nz) in sorted(residue.items()):
        print(f"  stack residue after ed448_sign #{i}: {hits} secret patterns, {nz}/16384 nonzero bytes")
    for g, c in sorted(openssl_info.items()):
        print(f"  info: cryptography/OpenSSL Ed448 verify on crafted case {g}: {c}")
    print(f"  harness: {len(b.cmds)} commands in one {runner or 'native'} process, {dt:.1f}s wall")
    for f in T.fail[:30]: print("  FAIL", f)
    print(f"curve448: {tot_ok} checks passed, {tot_bad} failed")
    sys.exit(1 if tot_bad else 0)


if __name__ == '__main__':
    main()
