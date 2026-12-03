"""Ed25519 strict-encoding test: UAGL ed25519_verify (via batch harness) vs a pure-Python
strict RFC 8032 reference (cofactorless, R compared by encoding, like the UAGL code / OpenSSL)
and the 'cryptography' library. Usage: test_ed_strict.py HARNESS [HARNESS_ORIG]"""
import sys, os, hashlib, subprocess, random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.hazmat.primitives import serialization
from cryptography.exceptions import InvalidSignature

p = 2**255 - 19
L = 2**252 + 27742317777372353535851937790883648493
d = -121665 * pow(121666, p - 2, p) % p
I = pow(2, (p - 1) // 4, p)
def inv(x): return pow(x, p - 2, p)
def H(b): return int.from_bytes(hashlib.sha512(b).digest(), 'little')
def add(P, Q):
    x1, y1, z1, t1 = P; x2, y2, z2, t2 = Q
    A = (y1 - x1) * (y2 - x2) % p; B = (y1 + x1) * (y2 + x2) % p
    C = t1 * 2 * d * t2 % p; D = z1 * 2 * z2 % p
    E, F, G, Hh = B - A, D - C, D + C, B + A
    return (E * F % p, G * Hh % p, F * G % p, E * Hh % p)
def mul(s, P):
    Q = (0, 1, 1, 0)
    while s:
        if s & 1: Q = add(Q, P)
        P = add(P, P); s >>= 1
    return Q
def enc(P):
    x, y, z, _ = P; zi = inv(z); x = x * zi % p; y = y * zi % p
    return (y | ((x & 1) << 255)).to_bytes(32, 'little')
def recover_x(y, sign, strict):
    if strict and y >= p: return None
    y %= p
    x2 = (y * y - 1) * inv(d * y * y + 1) % p
    if x2 == 0:
        if sign and strict: return None
        return 0
    x = pow(x2, (p + 3) // 8, p)
    if (x * x - x2) % p: x = x * I % p
    if (x * x - x2) % p: return None
    if (x & 1) != sign: x = p - x
    return x
def dec(b, strict=True):
    v = int.from_bytes(b, 'little'); y = v & ((1 << 255) - 1); s = v >> 255
    x = recover_x(y, s, strict)
    if x is None: return None
    return (x, y % p, 1, x * y % p)
gy = 4 * inv(5) % p
G = (recover_x(gy, 0, True), gy, 1, recover_x(gy, 0, True) * gy % p)
def verify(sig, msg, pk, strict=True):
    """strict=True: RFC 8032 §5.1.3 decoding of A and R + S<L; R compared by encoding (cofactorless).
       strict=False: lax decoding of A (y mod p, x=0 sign ignored) = the pre-fix UAGL behaviour."""
    if len(sig) != 64 or len(pk) != 32: return False
    S = int.from_bytes(sig[32:], 'little')
    if S >= L: return False
    A = dec(pk, strict)
    if A is None: return False
    if strict and dec(sig[:32], True) is None: return False
    k = H(sig[:32] + pk + msg) % L
    x, y, z, t = A
    Rc = add(mul(S, G), mul(k, ((p - x) % p, y, z, (p - t) % p)))  # [S]B + [k](-A), valid for any-order A
    return enc(Rc) == sig[:32]
def crypt_verify(sig, msg, pk):
    try:
        Ed25519PublicKey.from_public_bytes(pk).verify(sig, msg); return True
    except (InvalidSignature, ValueError): return False

rng = random.Random(20261201)
cases = []  # (label, sig, pk, msg)
# RFC 8032 §7.1 tests 1-3 (sk, pk, msg); signature produced deterministically and checked against RFC sig prefix
RFC = [("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a", "",
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"),
       ("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c", "72",
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"),
       ("c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
        "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025", "af82", None)]
for i, (skh, pkh, mh, sigh) in enumerate(RFC):
    sk = Ed25519PrivateKey.from_private_bytes(bytes.fromhex(skh))
    pk = sk.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    assert pk.hex() == pkh, "RFC pk mismatch"
    sig = sk.sign(bytes.fromhex(mh))
    if sigh: assert sig.hex() == sigh, "RFC sig mismatch"
    cases.append((f"rfc{i+1}", sig, pk, bytes.fromhex(mh)))
    cases.append((f"rfc{i+1}-tamper", sig[:5] + bytes([sig[5] ^ 1]) + sig[6:], pk, bytes.fromhex(mh)))
valid = []
for i in range(200):
    sk = Ed25519PrivateKey.generate()
    pk = sk.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    msg = os.urandom(rng.randrange(0, 300))
    sig = sk.sign(msg)
    valid.append((sig, pk, msg))
    cases.append(("random-valid", sig, pk, msg))
for sig, pk, msg in valid[:60]:
    j = rng.randrange(64); cases.append(("tamper-sig", sig[:j] + bytes([sig[j] ^ (1 << rng.randrange(8))]) + sig[j+1:], pk, msg))
    j = rng.randrange(32); cases.append(("tamper-pk", sig, pk[:j] + bytes([pk[j] ^ (1 << rng.randrange(8))]) + pk[j+1:], msg))
    cases.append(("tamper-msg", sig, pk, msg + b"x"))
# S >= L
for sig, pk, msg in valid[:40]:
    S = int.from_bytes(sig[32:], 'little')
    if S + L < 2**256: cases.append(("S+L", sig[:32] + (S + L).to_bytes(32, 'little'), pk, msg))
cases.append(("S=L", valid[0][0][:32] + L.to_bytes(32, 'little'), valid[0][1], valid[0][2]))
cases.append(("S=2^256-1", valid[0][0][:32] + b"\xff" * 32, valid[0][1], valid[0][2]))

def benc(y, sign): return (y | (sign << 255)).to_bytes(32, 'little')
ident_c = benc(1, 0)
# Non-canonical A: y = p + k (k = 0..18), both sign bits; random message, signature forged so a
# LAX verifier would accept where possible (small-order lax point: R = [S]B with k*A == identity).
for k in range(19):
    for sgn in (0, 1):
        pk = benc(p + k, sgn)
        Alax = dec(pk, strict=False)
        forged = None
        if Alax is not None:
            for _ in range(64):
                S = rng.randrange(L); R = enc(mul(S, G)); msg = os.urandom(16)
                sig = R + S.to_bytes(32, 'little')
                if verify(sig, msg, pk, strict=False): forged = (sig, msg); break
        if forged: cases.append((f"nonc-A y=p+{k} s={sgn} forged", forged[0], pk, forged[1]))
        sig, _, msg = valid[k]
        cases.append((f"nonc-A y=p+{k} s={sgn} rnd", sig, pk, msg))
# x = 0 with sign bit 1 for A: y=1 (identity) and y=p-1 (order 2); forge so lax accepts
for y in (1, p - 1):
    pk = benc(y, 1)
    for t in range(4):
        for _ in range(64):
            S = rng.randrange(L); msg = os.urandom(8); sig = enc(mul(S, G)) + S.to_bytes(32, 'little')
            if verify(sig, msg, pk, strict=False): break
        cases.append((f"A x=0 sign=1 y={'1' if y == 1 else 'p-1'} forged", sig, pk, msg))
    # same y with sign 0 (canonical, small order): strict-valid by RFC 8032 cofactorless rules
    pk0 = benc(y, 0)
    for _ in range(64):
        S = rng.randrange(L); msg = os.urandom(8); sig = enc(mul(S, G)) + S.to_bytes(32, 'little')
        if verify(sig, msg, pk0, strict=True): break
    cases.append((f"A small-order canonical y={'1' if y == 1 else 'p-1'}", sig, pk0, msg))
# Non-canonical R and x=0/sign-1 R, with A = canonical identity, S = 0: [0]B - [k]O = O,
# so any R decoding to the identity would pass a verifier that decodes R; strict must reject.
for Rb, lab in ((benc(p + 1, 0), "R y=p+1"), (benc(p + 1, 1), "R y=p+1 s=1"), (benc(1, 1), "R x=0 sign=1 (y=1)"),
                (ident_c, "R canonical identity (control)")):
    cases.append((lab, Rb + bytes(32), ident_c, b"abc"))
for k in range(19):
    for sgn in (0, 1):
        sig, pk, msg = valid[50 + k]
        cases.append((f"nonc-R y=p+{k} s={sgn}", benc(p + k, sgn) + sig[32:], pk, msg))

def run(h):
    inp = "".join(f"{s.hex()} {pk.hex()} {m.hex() or '-'}\n" for _, s, pk, m in cases)
    out = subprocess.run(os.environ.get("RUNNER", "").split() + [h], input=inp, capture_output=True, text=True, check=True).stdout.split()
    assert len(out) == len(cases), (len(out), len(cases))
    return [o == "0" for o in out]
new = run(sys.argv[1]); old = run(sys.argv[2]) if len(sys.argv) > 2 else None
fails = 0; stats = {}
for i, (lab, s, pk, m) in enumerate(cases):
    exp = verify(s, m, pk, True); cr = crypt_verify(s, m, pk); lax = verify(s, m, pk, False)
    if new[i] != exp: fails += 1; print("MISMATCH", lab, "uagl", new[i], "strict-ref", exp)
    if not lab.startswith(("nonc", "A x=0", "R ", "A small")) and new[i] != cr:
        fails += 1; print("MISMATCH vs cryptography", lab, new[i], cr)
    if old is not None and old[i] != lax: print("NOTE orig != lax-ref", lab, old[i], lax)
    key = lab.split(" s=")[0].split(" y=")[0] if lab.startswith("nonc") else lab
    st = stats.setdefault(key, [0, 0, 0, 0, 0])
    st[0] += 1; st[1] += new[i]; st[2] += exp; st[3] += cr; st[4] += (old[i] if old else 0)
print(f"{'group':42s} n  new_acc strict_acc crypto_acc orig_acc")
for k, v in stats.items(): print(f"{k:42s} {v[0]:3d} {v[1]:4d} {v[2]:8d} {v[3]:9d} {v[4]:8d}")
print("TOTAL", len(cases), "FAILS", fails)
print(f"RESULT ed25519_strict pass={len(cases) - fails} fail={fails}")
sys.exit(1 if fails else 0)
