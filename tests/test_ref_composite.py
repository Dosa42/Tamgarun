"""Validates tests/ref_composite.py against the official IETF test vectors (tests/vectors/ietf/)."""
import base64, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_composite as C
V = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vectors", "ietf")
b = base64.b64decode
d = json.load(open(os.path.join(V, "draft-composite-sigs.subset.json")))
m, ctx = b(d["m"]), b(d["ctx"])
t = [x for x in d["tests"] if x["tcId"] == "id-MLDSA87-Ed448-SHAKE256"][0]
sk, pk, s, sc = b(t["sk"]), b(t["pk"]), b(t["s"]), b(t["sWithContext"])
assert C.sig_keygen(sk) == pk, "pk derivation"
assert C.sig_verify(pk, m, s) and C.sig_verify(pk, m, sc, ctx), "official signatures"
assert not C.sig_verify(pk, m, sc) and not C.sig_verify(pk, m + b"x", s), "negative"
s2 = C.sig_sign(sk, m, ctx, os.urandom(32)); assert C.sig_verify(pk, m, s2, ctx)
assert s2[4627:] == sc[4627:], "Ed448 component is deterministic and must equal the official one"
print("RFC 10073 id-MLDSA87-Ed448-SHAKE256: pk derivation, official s/sWithContext verify, negatives, Ed448 part byte-identical")
d = json.load(open(os.path.join(V, "draft-composite-kem.subset.json")))
t = [x for x in d["tests"] if x["tcId"] == "id-MLKEM1024-X448-SHA3-256"][0]
dk, ek, c, k = b(t["dk"]), b(t["ek"]), b(t["c"]), b(t["k"])
assert len(dk) == C.DK_LEN and len(ek) == C.EK_LEN and len(c) == C.CT_LEN
assert C.kem_keygen(dk) == ek, "ek derivation"
assert C.kem_decaps(dk, c) == k, "official decapsulation"
c2, k2 = C.kem_encaps(ek, os.urandom(32), os.urandom(56)); assert C.kem_decaps(dk, c2) == k2
print("composite-kem-23 id-MLKEM1024-X448-SHA3-256: ek derivation, official decapsulation, round trip")
