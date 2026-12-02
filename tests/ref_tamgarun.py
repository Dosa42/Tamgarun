"""Independent Python reference model of TAMGARUN wire v1 (docs/WIRE_V1.md).
Composite KEM/signature come from ref_composite.py (validated against the official IETF vectors);
HMAC_DRBG is a direct transcription of NIST SP 800-90A Rev.1 §10.1.2 (validated against NIST CAVP by test_kdf512.py)."""
import hashlib, hmac, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_composite as C
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from cryptography.hazmat.primitives import hashes
from cryptography.exceptions import InvalidTag

MAGIC = b"TMGR\x01\x01\x00\x00"
L_DRBG = b"TAMGARUN/1 DRBG"
L_TH = b"TAMGARUN/1 transcript"
L_KEY = b"TAMGARUN/1 key-commit"
CTX = b"TAMGARUN/1 seal"
H0_LEN, H_LEN = 8 + C.CT_LEN + 12, 8 + C.CT_LEN + 12 + 32       # 1644, 1676
OVERHEAD = H_LEN + 16 + C.SIG_LEN                                  # 6433
MAX_PT = (1 << 28) - 1


class HmacDrbg512:
    """NIST SP 800-90A Rev.1 §10.1.2, HMAC_DRBG with SHA-512."""
    def __init__(self, entropy, nonce, pers=b""):
        if len(entropy) < 32:
            raise ValueError("entropy < security strength")
        self.K, self.V = b"\x00" * 64, b"\x01" * 64
        self._update(entropy + nonce + pers)
        self.reseed_counter = 1

    def _h(self, k, d):
        return hmac.new(k, d, hashlib.sha512).digest()

    def _update(self, provided):
        self.K = self._h(self.K, self.V + b"\x00" + provided); self.V = self._h(self.K, self.V)
        if provided:
            self.K = self._h(self.K, self.V + b"\x01" + provided); self.V = self._h(self.K, self.V)

    def reseed(self, entropy, addl=b""):
        self._update(entropy + addl); self.reseed_counter = 1

    def generate(self, n, addl=b""):
        if n > 65536 or self.reseed_counter > (1 << 48):
            raise ValueError("request too large / reseed required")
        if addl:
            self._update(addl)
        out = b""
        while len(out) < n:
            self.V = self._h(self.K, self.V); out += self.V
        self._update(addl); self.reseed_counter += 1
        return out[:n]


def _okm(h0, rpk, spk, ss):
    th = hashlib.sha512(L_TH + h0 + rpk + spk).digest()
    okm = HKDF(algorithm=hashes.SHA512(), length=64, salt=th, info=L_KEY + th).derive(ss)
    return okm[:32], okm[32:]


def keygen_recipient(seed120: bytes):
    return seed120, C.kem_keygen(seed120)


def keygen_sender(seed89: bytes):
    return seed89, C.sig_keygen(seed89)


def seal(pt: bytes, ssk: bytes, rpk: bytes, entropy: bytes) -> bytes:
    if len(pt) > MAX_PT or len(entropy) != 48:
        raise ValueError("bad length")
    spk = C.sig_keygen(ssk)
    d = HmacDrbg512(entropy[:32], entropy[32:48], L_DRBG)
    R = d.generate(132, hashlib.sha512(pt).digest() + hashlib.sha512(rpk).digest() + hashlib.sha512(spk).digest())
    kem_m, eph, nonce, rnd = R[:32], R[32:88], R[88:100], R[100:132]
    ct_kem, ss = C.kem_encaps(rpk, kem_m, eph)
    h0 = MAGIC + ct_kem + nonce
    k, commit = _okm(h0, rpk, spk, ss)
    h = h0 + commit
    body = h + AESGCM(k).encrypt(nonce, pt, h)
    sig = C.sig_sign(ssk, body, CTX, rnd)
    assert C.sig_verify(spk, body, sig, CTX)
    return body + sig


def open_(wire: bytes, rsk: bytes, spk: bytes):
    if not (OVERHEAD <= len(wire) <= OVERHEAD + MAX_PT) or wire[:8] != MAGIC:
        return None
    body, sig = wire[:-C.SIG_LEN], wire[-C.SIG_LEN:]
    if not C.sig_verify(spk, body, sig, CTX):
        return None
    h0 = body[:H0_LEN]
    ss = C.kem_decaps(rsk, h0[8:8 + C.CT_LEN])
    k, commit = _okm(h0, C.kem_keygen(rsk), spk, ss)
    if not hmac.compare_digest(commit, body[H0_LEN:H_LEN]):
        return None
    try:
        return AESGCM(k).decrypt(h0[-12:], body[H_LEN:], body[:H_LEN])
    except InvalidTag:
        return None


if __name__ == "__main__":
    rsk, rpk = keygen_recipient(os.urandom(120))
    ssk, spk = keygen_sender(os.urandom(89))
    for L in (0, 1, 1000):
        pt = os.urandom(L); w = seal(pt, ssk, rpk, os.urandom(48))
        assert len(w) == L + OVERHEAD and open_(w, rsk, spk) == pt
        bad = bytearray(w); bad[H0_LEN + 5] ^= 1
        assert open_(bytes(bad), rsk, spk) is None
    print("ref_tamgarun self-test ok; overhead", OVERHEAD)
