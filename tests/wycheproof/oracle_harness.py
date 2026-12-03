#!/usr/bin/env python3
"""Host-side ORACLE stand-in for wp_harness: same stdin/stdout line protocol, answered by independent
references (python cryptography, kyber-py, dilithium-py, hashlib/hmac, an RFC 7748 ladder).

Purpose: check run_wycheproof.py and the vector files on the x86-64 build host before the A8 run.
It is a test oracle only; it never stands in for the device object, and its RESULT lines are not evidence
about TAMGARUN. Usage: run_wycheproof.py --harness "python3 tests/wycheproof/oracle_harness.py"
"""
import hashlib, hmac, sys
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.exceptions import InvalidSignature, InvalidTag
from kyber_py.ml_kem import ML_KEM_1024
from dilithium_py.ml_dsa import ML_DSA_87

P = 2**255 - 19


def x25519(k, u):
    k = bytearray(k); k[0] &= 248; k[31] &= 127; k[31] |= 64
    k = int.from_bytes(k, "little"); x1 = int.from_bytes(u, "little") & ((1 << 255) - 1)
    x2, z2, x3, z3, sw = 1, 0, x1, 1, 0
    for t in reversed(range(255)):
        b = (k >> t) & 1; sw ^= b
        if sw: x2, x3, z2, z3 = x3, x2, z3, z2
        sw = b
        A = (x2 + z2) % P; AA = A * A % P; B = (x2 - z2) % P; BB = B * B % P; E = (AA - BB) % P
        C = (x3 + z3) % P; D = (x3 - z3) % P; DA = D * A % P; CB = C * B % P
        x3 = (DA + CB) ** 2 % P; z3 = x1 * (DA - CB) ** 2 % P; x2 = AA * BB % P; z2 = E * (AA + 121665 * E) % P
    if sw: x2, z2 = x3, z3
    return (x2 * pow(z2, P - 2, P) % P).to_bytes(32, "little")


def kem_check_pk(ek):
    if len(ek) != 1568: return -1
    for i in range(0, 1536, 3):
        a, b, c = ek[i], ek[i + 1], ek[i + 2]
        if (a | (b & 15) << 8) >= 3329 or (b >> 4 | c << 4) >= 3329: return -1
    return 0


def kem_check_sk(dk):
    if len(dk) != 3168: return -1
    return 0 if hashlib.sha3_256(dk[1536:3104]).digest() == dk[3104:3136] else -1


def hkdf(ikm, salt, info, n):
    if n > 255 * 32: return -1, b""
    prk = hmac.new(salt or bytes(32), ikm, hashlib.sha256).digest()
    t, out, i = b"", b"", 1
    while len(out) < n:
        t = hmac.new(prk, t + info + bytes([i]), hashlib.sha256).digest(); out += t; i += 1
    return 0, out[:n]


def dsa_mp(msg, ctx):
    return bytes([0, len(ctx)]) + ctx + msg


def answer(f):
    op = f[0]
    a = [bytes.fromhex("" if x == "-" else x) for x in (f[1:4] if op == "HKDF" else f[1:])]
    hx = lambda b: b.hex() if b else "-"
    if op == "GCME":
        key, iv, aad, pt = a
        o = AESGCM(key).encrypt(iv, pt, aad)
        return "0 %s %s" % (hx(o[:-16]), o[-16:].hex())
    if op == "GCMD":
        key, iv, aad, ct, tag = a
        try:
            return "0 %s" % hx(AESGCM(key).decrypt(iv, ct + tag, aad))
        except InvalidTag:
            return "-1 %s" % hx(bytes(len(ct)))
    if op == "X25519":
        return x25519(a[0], a[1]).hex()
    if op == "EDV":
        pk, sig, msg = a
        try:
            Ed25519PublicKey.from_public_bytes(pk).verify(sig, msg); return "0"
        except (InvalidSignature, ValueError):
            return "-1"
    if op == "HMAC":
        return hmac.new(a[0], a[1], hashlib.sha256).hexdigest()
    if op == "HKDF":
        ikm, salt, info = (bytes.fromhex("" if x == "-" else x) for x in f[1:4])
        rc, okm = hkdf(ikm, salt, info, int(f[4]))
        return "%d %s" % (rc, hx(okm))
    if op == "KEMKG":
        ek, dk = ML_KEM_1024._keygen_internal(a[0][:32], a[0][32:])
        return "0 %s %s" % (ek.hex(), dk.hex())
    if op == "KEMCPK":
        return str(kem_check_pk(a[0]))
    if op == "KEMCSK":
        return str(kem_check_sk(a[0]))
    if op == "KEMENC":
        if kem_check_pk(a[0]): return "-1 %s %s" % ("00" * 1568, "00" * 32)
        K, c = ML_KEM_1024._encaps_internal(a[0], a[1])
        return "0 %s %s" % (c.hex(), K.hex())
    if op == "KEMDEC":
        dk, c = a
        if kem_check_sk(dk): return "-1 %s" % ("00" * 32)
        return "0 %s" % ML_KEM_1024._decaps_internal(dk, c).hex()
    if op == "DSAKG":
        pk, sk = ML_DSA_87._keygen_internal(a[0])
        return "%s %s" % (pk.hex(), sk.hex())
    if op == "DSAS":
        sk, msg, ctx, rnd = a
        if len(ctx) > 255: return "-1 %s" % ("00" * 4627)
        return "0 %s" % ML_DSA_87._sign_internal(sk, dsa_mp(msg, ctx), rnd).hex()
    if op == "DSASMU":
        sk, mu, rnd = a
        return "0 %s" % ML_DSA_87._sign_internal(sk, mu, rnd, external_mu=True).hex()
    if op == "DSAV":
        pk, sig, msg, ctx = a
        if len(ctx) > 255 or len(sig) != 4627: return "-1"
        try:
            return "0" if ML_DSA_87._verify_internal(pk, dsa_mp(msg, ctx), sig) else "-1"
        except Exception:
            return "-1"
    return "ERR op"


for line in sys.stdin:
    f = line.split()
    if not f: continue
    try:
        r = answer(f)
    except Exception as e:
        r = "ERR %s" % type(e).__name__
    sys.stdout.write(r + "\n"); sys.stdout.flush()
