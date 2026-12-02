"""Independent Python reference model of TAMGARUN SEAL v1 (wire format in src/seal_v1.uagl header).
Built only on third-party libraries: cryptography (X25519, Ed25519, AES-GCM, HKDF),
kyber-py (ML-KEM-1024, FIPS 203) and dilithium-py (ML-DSA-87, FIPS 204). Shares no code with the UAGL build."""
import hashlib
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.exceptions import InvalidSignature, InvalidTag
from kyber_py.ml_kem import ML_KEM_1024 as KEM
from dilithium_py.ml_dsa import ML_DSA_87 as DSA

LABEL_CTX = b"TAMGARUN/1 ctx X25519+ML-KEM-1024"
LABEL_KEY = b"TAMGARUN/1 aead-key AES-256-GCM"
LABEL_COINS = b"TAMGARUN/1 coins hedge"
MAX_PT = (1 << 28) - 1
HDR = 1620
FIXED = 6327
MAGIC = b"TMGR\x01\x01\x00\x00"
RAW = dict(encoding=serialization.Encoding.Raw, format=serialization.PublicFormat.Raw)


def ek_modulus_ok(ek: bytes) -> bool:
    """FIPS 203 §7.2: every 12-bit coefficient of the encoded t-hat must be < q."""
    b = ek[:1536]
    for i in range(0, 1536, 3):
        a0 = b[i] | ((b[i + 1] & 0x0F) << 8); a1 = (b[i + 1] >> 4) | (b[i + 2] << 4)
        if a0 >= 3329 or a1 >= 3329:
            return False
    return True


def dk_hash_ok(dk: bytes) -> bool:
    """FIPS 203 §7.3: H(ek) stored in dk must match."""
    return hashlib.sha3_256(dk[1536:3104]).digest() == dk[3104:3136]


def x25519(sk: bytes, pk: bytes) -> bytes:
    return X25519PrivateKey.from_private_bytes(sk).exchange(X25519PublicKey.from_public_bytes(pk))


def x25519_base(sk: bytes) -> bytes:
    return X25519PrivateKey.from_private_bytes(sk).public_key().public_bytes(**RAW)


def keygen_sender(coins: bytes):
    seed, xi = coins[:32], coins[32:64]
    ed_pk = Ed25519PrivateKey.from_private_bytes(seed).public_key().public_bytes(**RAW)
    dsa_pk, dsa_sk = DSA._keygen_internal(xi)
    priv = seed + ed_pk + dsa_pk + dsa_sk
    assert len(priv) == 7552
    return priv, priv[32:2656]


def keygen_recipient(coins: bytes):
    x_sk = coins[:32]
    ek, dk = KEM._keygen_internal(coins[32:64], coins[64:96])
    priv = x_sk + x25519_base(x_sk) + dk
    assert len(priv) == 3232
    return priv, priv[32:64] + ek


def derive_key(hdr, rx_xpk, rx_kempk, snd_pub, ss_k, ss_x):
    ctx = hashlib.sha256(LABEL_CTX + hdr + rx_xpk + rx_kempk + snd_pub).digest()
    return HKDF(algorithm=hashes.SHA256(), length=32, salt=ctx, info=LABEL_KEY).derive(ss_k + ss_x)


def hedge(coins, pt, rcp_pub, snd_pub):
    return hashlib.shake_256(LABEL_COINS + coins + hashlib.sha256(pt).digest() + rcp_pub + snd_pub).digest(108)


def seal(pt: bytes, snd_priv: bytes, rcp_pub: bytes, coins: bytes) -> bytes:
    if len(pt) > MAX_PT:
        raise ValueError("plaintext too long")
    hc = hedge(coins, pt, rcp_pub, snd_priv[32:2656])
    eph, m, nonce, rnd = hc[:32], hc[32:64], hc[64:76], hc[76:108]
    ss_x = x25519(eph, rcp_pub[:32])
    if ss_x == bytes(32):
        raise ValueError("low-order recipient key")
    if not ek_modulus_ok(rcp_pub[32:]):
        raise ValueError("ML-KEM encapsulation key fails modulus check")
    ss_k, kem_ct = KEM._encaps_internal(rcp_pub[32:], m)
    hdr = MAGIC + x25519_base(eph) + kem_ct + nonce
    key = derive_key(hdr, rcp_pub[:32], rcp_pub[32:], snd_priv[32:2656], ss_k, ss_x)
    body = AESGCM(key).encrypt(nonce, pt, hdr)
    signed = hdr + body
    ed = Ed25519PrivateKey.from_private_bytes(snd_priv[:32]).sign(signed)
    dsa = DSA._sign_internal(snd_priv[2656:], b"\x00\x00" + signed, rnd)
    return signed + ed + dsa


def open_(wire: bytes, rcp_priv: bytes, snd_pub: bytes):
    """Returns plaintext, or None on any failure."""
    if len(wire) < FIXED or len(wire) - FIXED > MAX_PT or wire[:8] != MAGIC:
        return None
    s = len(wire) - 4691
    signed, ed, dsa = wire[:s], wire[s:s + 64], wire[s + 64:]
    try:
        Ed25519PublicKey.from_public_bytes(snd_pub[:32]).verify(ed, signed)
    except InvalidSignature:
        return None
    if not DSA.verify(snd_pub[32:], signed, dsa):
        return None
    ss_x = x25519(rcp_priv[:32], wire[8:40])
    if ss_x == bytes(32):
        return None
    if not dk_hash_ok(rcp_priv[64:]):
        return None
    ss_k = KEM._decaps_internal(rcp_priv[64:], wire[40:1608])
    kem_pk = rcp_priv[64 + 1536:64 + 3104]
    key = derive_key(wire[:HDR], rcp_priv[32:64], kem_pk, snd_pub, ss_k, ss_x)
    try:
        return AESGCM(key).decrypt(wire[1608:1620], wire[HDR:s], wire[:HDR])
    except InvalidTag:
        return None
