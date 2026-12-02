"""TAMGARUN wire v1: UAGL build vs tests/ref_tamgarun.py (independent model built on the IETF-vector-validated composite reference).
usage: python3 -I tests/test_tamgarun.py <aarch64 harness> [rounds]"""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_tamgarun as T, ref_composite as C
from cryptography.hazmat.primitives.asymmetric.ed448 import Ed448PrivateKey
EXE = sys.argv[1]; ROUNDS = int(sys.argv[2]) if len(sys.argv) > 2 else 4
RUN = os.environ.get("RUNNER", "").split()
H = lambda x: x.hex() if x else "-"
cmds, exp, names = [], [], []
def q(name, line, check): names.append(name); cmds.append(line); exp.append(check)
rsk = os.urandom(120); rpk = C.kem_keygen(rsk); ssk = os.urandom(89); spk = C.sig_keygen(ssk)
q("recipient pk", f"RP {H(rsk)}", lambda o: o == "0 " + rpk.hex())
q("sender pk", f"SP {H(ssk)}", lambda o: o == spk.hex())
lens = [0, 1, 15, 16, 17, 255, 4096] + [int.from_bytes(os.urandom(2), "little") % 20000 for _ in range(ROUNDS)]
wires = {}
for L in lens:
    pt, ent = os.urandom(L), os.urandom(48); w = T.seal(pt, ssk, rpk, ent); wires[L] = (pt, w)
    q(f"seal L={L} byte-identical", f"SEAL {H(ssk)} {H(rpk)} {H(ent)} {H(pt)}", lambda o, w=w: o == f"{len(w)} {w.hex()}")
    q(f"open ref wire L={L}", f"OPEN {H(rsk)} {H(spk)} {H(w)}", lambda o, pt=pt: o == f"{len(pt)} {H(pt)}")
pt, w = wires[255]
regions = {"magic": 0, "version": 4, "suite": 5, "flags": 7, "mlkem_ct": 900, "x448_ct": 1600, "nonce": 1640,
           "commit": 1660, "ciphertext": 1700, "tag": T.H_LEN + 255 + 3, "mldsa_sig": len(w) - 4741 + 100, "ed448_sig": len(w) - 50}
for nm, off in regions.items():
    bad = bytearray(w); bad[off] ^= 1
    q(f"tamper {nm}", f"OPEN {H(rsk)} {H(spk)} {H(bytes(bad))}", lambda o: o == "-1 -")
q("truncated", f"OPEN {H(rsk)} {H(spk)} {H(w[:-1])}", lambda o: o == "-1 -")
q("extended", f"OPEN {H(rsk)} {H(spk)} {H(w + b'x')}", lambda o: o == "-1 -")
q("too short", f"OPEN {H(rsk)} {H(spk)} {H(w[:6432])}", lambda o: o == "-1 -")
q("wrong sender pk", f"OPEN {H(rsk)} {H(C.sig_keygen(os.urandom(89)))} {H(w)}", lambda o: o == "-1 -")
q("wrong recipient sk", f"OPEN {H(os.urandom(120))} {H(spk)} {H(w)}", lambda o: o == "-1 -")
# sender substitution: strip σ, re-sign with Mallory's composite key -> signature valid, commitment/AEAD must fail
msk = os.urandom(89); mpk = C.sig_keygen(msk); body = w[:-C.SIG_LEN]
rs = body + C.sig_sign(msk, body, T.CTX, os.urandom(32))
q("re-signed by another sender", f"OPEN {H(rsk)} {H(mpk)} {H(rs)}", lambda o: o == "-1 -")
# commitment tamper with re-signature by the genuine sender: only the commitment check can catch it
cb = bytearray(body); cb[1650] ^= 1; cb = bytes(cb); cw = cb + C.sig_sign(ssk, cb, T.CTX, os.urandom(32))
q("forged commitment, validly signed", f"OPEN {H(rsk)} {H(spk)} {H(cw)}", lambda o: o == "-1 -")
# low-order X448 recipient key and ML-KEM modulus violation: seal must refuse
q("seal to all-zero X448 key", f"SEAL {H(ssk)} {H(rpk[:1568] + bytes(56))} {H(os.urandom(48))} {H(b'hi')}", lambda o: o.startswith("-1"))
bek = bytearray(rpk); bek[0] = 0xFF; bek[1] |= 0x0F
q("seal to ek failing FIPS 203 modulus check", f"SEAL {H(ssk)} {H(bytes(bek))} {H(os.urandom(48))} {H(b'hi')}", lambda o: o.startswith("-1"))
# same entropy, different message -> DRBG additional input gives fresh KEM coins, ephemeral and nonce
e = os.urandom(48); w1 = T.seal(b"a" * 32, ssk, rpk, e); w2 = T.seal(b"b" * 32, ssk, rpk, e)
assert w1[8:1632] != w2[8:1632] and w1[1632:1644] != w2[1632:1644]
out = subprocess.run(RUN + [EXE], input="\n".join(cmds) + "\n", capture_output=True, text=True).stdout.splitlines()
fails = [i for i in range(len(exp)) if i >= len(out) or not exp[i](out[i].strip())]
for i in fails: print("FAIL", names[i], "->", out[i][:90] if i < len(out) else "<missing>")
print(f"tamgarun v1: {len(exp) - len(fails)}/{len(exp)} checks ({len(lens)} lengths byte-identical + cross-open, {len(regions)} tamper regions, "
      "length/key/re-sign/commitment/low-order/modulus negatives)")
sys.exit(1 if fails else 0)
