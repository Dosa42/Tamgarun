"""Independent Python reference for the two IETF composite constructions TAMGARUN uses.

  KEM: id-MLKEM1024-X448-SHA3-256  (draft-ietf-lamps-pq-composite-kem-23, IESG-approved, RFC Editor queue)
       ss = SHA3-256(mlkemSS || tradSS || tradCT || tradPK || "MLKEM1024-X448")
       ek = mlkem_ek(1568) || x448_pk(56) ; dk = mlkem_seed d||z (64) || x448_sk(56) ; ct = mlkem_ct(1568) || x448_eph_pk(56)
  SIG: id-MLDSA87-Ed448-SHAKE256 (RFC 10073)
       M' = Prefix || Label || len(ctx) || ctx || SHAKE256(M, 64)
       sig = ML-DSA-87.Sign(sk, M', ctx=Label) || Ed448.Sign(sk, M')     (4627 + 114)
       pk = mldsa_pk(2592) || ed448_pk(57) ; sk = mldsa_seed xi (32) || ed448_sk (57)

Validated against the official IETF test vectors (tests/vectors/ietf/) by test_ref_composite.py.
Built only on cryptography (X448, Ed448, SHA3, SHAKE), kyber-py and dilithium-py: no shared code with UAGL."""
import hashlib
from cryptography.hazmat.primitives.asymmetric.x448 import X448PrivateKey, X448PublicKey
from cryptography.hazmat.primitives.asymmetric.ed448 import Ed448PrivateKey, Ed448PublicKey
from cryptography.hazmat.primitives import serialization
from cryptography.exceptions import InvalidSignature
from kyber_py.ml_kem import ML_KEM_1024 as KEM
from dilithium_py.ml_dsa import ML_DSA_87 as DSA

RAW = dict(encoding=serialization.Encoding.Raw, format=serialization.PublicFormat.Raw)
KEM_LABEL = b"MLKEM1024-X448"
SIG_PREFIX = bytes.fromhex("436F6D706F73697465416C676F726974686D5369676E61747572657332303235")
SIG_LABEL = b"COMPSIG-MLDSA87-Ed448-SHAKE256"
EK_LEN, DK_LEN, CT_LEN = 1568 + 56, 64 + 56, 1568 + 56
SPK_LEN, SSK_LEN, SIG_LEN = 2592 + 57, 32 + 57, 4627 + 114


# ---------------- composite KEM ----------------
def kem_keygen(dk: bytes):
    assert len(dk) == DK_LEN
    ek_m, _ = KEM._keygen_internal(dk[:32], dk[32:64])
    x_pk = X448PrivateKey.from_private_bytes(dk[64:]).public_key().public_bytes(**RAW)
    return ek_m + x_pk


def kem_combiner(ss_m, ss_t, ct_t, pk_t):
    return hashlib.sha3_256(ss_m + ss_t + ct_t + pk_t + KEM_LABEL).digest()


def kem_encaps(ek: bytes, m: bytes, eph_sk: bytes):
    """Deterministic encapsulation (m: 32-byte ML-KEM coins, eph_sk: 56-byte X448 ephemeral)."""
    ek_m, pk_t = ek[:1568], ek[1568:]
    ss_m, ct_m = KEM._encaps_internal(ek_m, m)
    e = X448PrivateKey.from_private_bytes(eph_sk)
    ct_t = e.public_key().public_bytes(**RAW)
    ss_t = e.exchange(X448PublicKey.from_public_bytes(pk_t))
    return ct_m + ct_t, kem_combiner(ss_m, ss_t, ct_t, pk_t)


def kem_decaps(dk: bytes, ct: bytes):
    ek_m, dk_m = KEM._keygen_internal(dk[:32], dk[32:64])
    xs = X448PrivateKey.from_private_bytes(dk[64:])
    pk_t = xs.public_key().public_bytes(**RAW)
    ss_m = KEM._decaps_internal(dk_m, ct[:1568])
    ct_t = ct[1568:]
    ss_t = xs.exchange(X448PublicKey.from_public_bytes(ct_t))
    return kem_combiner(ss_m, ss_t, ct_t, pk_t)


# ---------------- composite signature ----------------
def sig_mprime(m: bytes, ctx: bytes = b"") -> bytes:
    if len(ctx) > 255:
        raise ValueError("ctx > 255")
    return SIG_PREFIX + SIG_LABEL + bytes([len(ctx)]) + ctx + hashlib.shake_256(m).digest(64)


def sig_keygen(sk: bytes):
    assert len(sk) == SSK_LEN
    pk_m, _ = DSA._keygen_internal(sk[:32])
    pk_t = Ed448PrivateKey.from_private_bytes(sk[32:]).public_key().public_bytes(**RAW)
    return pk_m + pk_t


def sig_sign(sk: bytes, m: bytes, ctx: bytes = b"", rnd: bytes = bytes(32)) -> bytes:
    mp = sig_mprime(m, ctx)
    _, sk_m = DSA._keygen_internal(sk[:32])
    # FIPS 204 Alg. 2 with ctx = Label: M'' = 0 || len(Label) || Label || M'
    s_m = DSA._sign_internal(sk_m, b"\x00" + bytes([len(SIG_LABEL)]) + SIG_LABEL + mp, rnd)
    s_t = Ed448PrivateKey.from_private_bytes(sk[32:]).sign(mp)
    return s_m + s_t


def sig_verify(pk: bytes, m: bytes, s: bytes, ctx: bytes = b"") -> bool:
    if len(s) != SIG_LEN or len(pk) != SPK_LEN or len(ctx) > 255:
        return False
    mp = sig_mprime(m, ctx)
    if not DSA.verify(pk[:2592], mp, s[:4627], SIG_LABEL):
        return False
    try:
        Ed448PublicKey.from_public_bytes(pk[2592:]).verify(s[4627:], mp)
    except InvalidSignature:
        return False
    return True
