"""Validate tamgarun.kat itself with independent Python references (no UAGL code runs here). DEV check, not evidence:
it shows that the bundle's mapping of the official vectors is right, so a silicon mismatch points at the machine code.
References: hashlib / hmac (SHA-256, SHA-512, HMAC-SHA-256, SHAKE128/256), `cryptography` (HKDF-SHA-256, X25519,
Ed25519, AES-256-GCM), a strict RFC 8032 verifier written here (Ed25519 negatives), dilithium-py (ML-DSA-87),
kyber-py + FIPS 203 7.2/7.3 checks (ML-KEM-1024). Every line must be checked; exit 0 iff all agree."""
import hashlib, hmac, os, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.exceptions import InvalidSignature, InvalidTag
from dilithium_py.ml_dsa import ML_DSA_87 as D
from kyber_py.ml_kem import ML_KEM_1024 as K
HERE = os.path.dirname(os.path.abspath(__file__))
B = lambda s: b"" if s == "-" else bytes.fromhex(s)
def eq(exp, out): return (exp[1:] == hashlib.sha256(out).hexdigest()) if exp.startswith("#") else exp == out.hex()

# strict RFC 8032 Ed25519 verify (5.1.7 with 5.1.3 decoding: y < p, x = 0 with sign bit rejected, S < L; cofactorless)
p = 2**255 - 19; L = 2**252 + 27742317777372353535851937790883648493
d = -121665 * pow(121666, p - 2, p) % p; I = pow(2, (p - 1) // 4, p)
def _add(P, Q):
    x1, y1, z1, t1 = P; x2, y2, z2, t2 = Q
    A = (y1 - x1) * (y2 - x2) % p; Bb = (y1 + x1) * (y2 + x2) % p; C = t1 * 2 * d * t2 % p; Dd = z1 * 2 * z2 % p
    E, F, G, Hh = Bb - A, Dd - C, Dd + C, Bb + A
    return (E * F % p, G * Hh % p, F * G % p, E * Hh % p)
def _mul(s, P):
    Q = (0, 1, 1, 0)
    while s:
        if s & 1: Q = _add(Q, P)
        P = _add(P, P); s >>= 1
    return Q
def _enc(P):
    x, y, z, _ = P; zi = pow(z, p - 2, p); x = x * zi % p; y = y * zi % p
    return (y | ((x & 1) << 255)).to_bytes(32, "little")
def _dec(b):
    v = int.from_bytes(b, "little"); y = v & ((1 << 255) - 1); s = v >> 255
    if y >= p: return None
    x2 = (y * y - 1) * pow(d * y * y + 1, p - 2, p) % p
    if x2 == 0:
        if s: return None
        return (0, y, 1, 0)
    x = pow(x2, (p + 3) // 8, p)
    if (x * x - x2) % p: x = x * I % p
    if (x * x - x2) % p: return None
    if (x & 1) != s: x = p - x
    return (x, y, 1, x * y % p)
gy = 4 * pow(5, p - 2, p) % p; G = _dec(gy.to_bytes(32, "little"))
def ed_strict_verify(sig, msg, pk):
    if len(sig) != 64 or len(pk) != 32: return False
    S = int.from_bytes(sig[32:], "little")
    A, R = _dec(pk), _dec(sig[:32])
    if S >= L or A is None or R is None: return False
    k = int.from_bytes(hashlib.sha512(sig[:32] + pk + msg).digest(), "little") % L
    x, y, z, t = A
    return _enc(_add(_mul(S, G), _mul(k, ((p - x) % p, y, z, (p - t) % p)))) == sig[:32]

def x25519(k, u): return X25519PrivateKey.from_private_bytes(k).exchange(X25519PublicKey.from_public_bytes(u))
OID512 = bytes.fromhex("0609608648016503040203")
def mprime(lane, args):
    if lane == "I": return B(args[0])
    if lane in "CS":
        c, m = (B(args[0]), B(args[1])) if lane == "C" else (b"", B(args[0])); return b"\0" + bytes([len(c)]) + c + m
    if lane == "H":
        c, m = B(args[0]), B(args[1]); return b"\1" + bytes([len(c)]) + c + OID512 + hashlib.sha512(m).digest()
    if lane == "P": c = B(args[0]); return b"\1" + bytes([len(c)]) + c + B(args[1])

n = bad = 0; per = {}; info = []
for line in open(os.path.join(HERE, "tamgarun.kat")):
    f = line.split(); op = f[0]; ok = None
    if op == "H2": ok = eq(f[2], hashlib.sha256(B(f[1])).digest())
    elif op == "S5": ok = eq(f[2], hashlib.sha512(B(f[1])).digest())
    elif op == "HS": ok = hmac.new(B(f[1]), B(f[2]), hashlib.sha256).hexdigest().startswith(f[3])
    elif op == "HD":
        Ln, s, ikm, inf = int(f[1]), B(f[2]), B(f[3]), B(f[4])
        prk = hmac.new(s or bytes(32), ikm, hashlib.sha256).digest()
        okm = HKDF(algorithm=hashes.SHA256(), length=Ln, salt=s or None, info=inf).derive(ikm)
        ok = eq(f[5], prk) and eq(f[6], okm)
    elif op == "K1": ok = eq(f[3], hashlib.shake_128(B(f[2])).digest(int(f[1])))
    elif op == "SK": ok = eq(f[3], hashlib.shake_256(B(f[2])).digest(int(f[1])))
    elif op == "X2": ok = eq(f[3], x25519(B(f[1]), B(f[2])))
    elif op == "XI":
        k = u = bytes([9]) + bytes(31)
        for _ in range(int(f[1])): k, u = x25519(k, u), k
        ok = eq(f[2], k)
    elif op == "E2":
        e = Ed25519PrivateKey.from_private_bytes(B(f[1])); m = B(f[3])
        ok = eq(f[2], e.public_key().public_bytes_raw()) and eq(f[4], e.sign(m)) and ed_strict_verify(B(f[4]), m, B(f[2]))
    elif op == "EV":
        pk, m, sig, want = B(f[1]), B(f[2]), B(f[3]), f[4] == "1"
        ok = ed_strict_verify(sig, m, pk) == want
        try: Ed25519PublicKey.from_public_bytes(pk).verify(sig, m); lib = True
        except (InvalidSignature, ValueError): lib = False
        if lib != want: info.append(f"note: cryptography (OpenSSL) verify={lib} where strict RFC 8032 expects {want}: {line[:60]}")
    elif op == "GE":
        k, iv, pt, aad, ct, tag = (B(x) for x in f[1:7])
        ok = AESGCM(k).encrypt(iv, pt, aad or None) == ct + tag
    elif op == "GD":
        k, iv, ct, aad, tag = (B(x) for x in f[1:6])
        try: out = AESGCM(k).decrypt(iv, ct + tag, aad or None)
        except InvalidTag: out = None
        ok = (out is None) if f[6] == "FAIL" else (out == B(f[6]))
    elif op == "DG":
        pk, sk = D._keygen_internal(B(f[1])); ok = eq(f[2], pk) and eq(f[3], sk)
    elif op == "DS":
        lane, key, rnd, args, exp = f[1], f[2], B(f[3]), f[4:-1], f[-1]
        sk = D._keygen_internal(B(key[5:]))[1] if key.startswith("seed:") else B(key)
        sig = D._sign_internal(sk, B(args[0]), rnd, external_mu=True) if lane == "U" else D._sign_internal(sk, mprime(lane, args), rnd)
        ok = eq(exp, sig)
    elif op == "DV" and f[1] != "U":   # dilithium-py 1.1.0 has no external-mu verify; U lines carry the ACVP verdict only
        try: v = D._verify_internal(B(f[2]), mprime(f[1], f[4:-1]), B(f[3]))
        except Exception: v = False
        ok = bool(v) == (f[-1] == "1")
    elif op == "MG":
        ek, dk = K._keygen_internal(B(f[1]), B(f[2])); ok = eq(f[3], ek) and eq(f[4], dk)
    elif op == "ME":
        k, c = K._encaps_internal(B(f[1]), B(f[2])); ok = eq(f[3], c) and eq(f[4], k)
    elif op == "MD":
        ok = eq(f[3], K._decaps_internal(B(f[1]), B(f[2])))
    elif op == "MK":   # FIPS 203 7.3 hash check H(ek) == dk[3104:3136]
        dk = B(f[1]); ok = (hashlib.sha3_256(dk[1536:3104]).digest() == dk[3104:3136]) == (f[2] == "1")
    elif op == "MC":   # FIPS 203 7.2 modulus check: every 12-bit coefficient < q
        ek = B(f[1])[:1536]
        cs = [x for i in range(0, 1536, 3) for x in (ek[i] | (ek[i+1] & 15) << 8, ek[i+1] >> 4 | ek[i+2] << 4)]
        ok = all(c < 3329 for c in cs) == (f[2] == "1")
    key = op if not (op == "DV" and f[1] == "U") else "DV(U, not checked)"
    c = per.setdefault(key, [0, 0])
    if ok is None: continue
    n += 1; c[0] += 1
    if not ok: bad += 1; c[1] += 1; print("MISMATCH", line[:120])
for k in sorted(per): print(f"  {k:20s} checked {per[k][0]:5d}  mismatches {per[k][1]}")
for i in info: print(i)
total = sum(1 for _ in open(os.path.join(HERE, "tamgarun.kat")))
print(f"reference check: {n - bad}/{n} checked lines agree (bundle {total} lines; DEV check, not evidence)")
sys.exit(1 if bad else 0)
