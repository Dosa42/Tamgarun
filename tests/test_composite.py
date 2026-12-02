"""UAGL composite KEM/SIG (src/composite.uagl) vs the official IETF vectors and tests/ref_composite.py.
usage: python3 -I tests/test_composite.py <aarch64 harness>"""
import base64, json, os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_composite as C
EXE = sys.argv[1]; RUN = os.environ.get("RUNNER", "").split()
V = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vectors", "ietf")
H = lambda x: x.hex() if x else "-"
cmds, exp = [], []
def q(line, check): cmds.append(line); exp.append(check)
b = base64.b64decode
# official vectors
d = json.load(open(os.path.join(V, "draft-composite-kem.subset.json")))
t = [x for x in d["tests"] if x["tcId"] == "id-MLKEM1024-X448-SHA3-256"][0]
dk, ek, c, k = b(t["dk"]), b(t["ek"]), b(t["c"]), b(t["k"])
q(f"KP {H(dk)}", lambda o, ek=ek: o == "0 " + ek.hex())
q(f"KD {H(dk)} {H(c)}", lambda o, k=k: o == "0 " + k.hex())
d = json.load(open(os.path.join(V, "draft-composite-sigs.subset.json")))
m, ctx = b(d["m"]), b(d["ctx"])
t = [x for x in d["tests"] if x["tcId"] == "id-MLDSA87-Ed448-SHAKE256"][0]
sk, pk, s, sc = b(t["sk"]), b(t["pk"]), b(t["s"]), b(t["sWithContext"])
q(f"SP {H(sk)}", lambda o, pk=pk: o == pk.hex())
q(f"SV {H(pk)} - {H(m)} {H(s)}", lambda o: o == "0")
q(f"SV {H(pk)} {H(ctx)} {H(m)} {H(sc)}", lambda o: o == "0")
q(f"SV {H(pk)} - {H(m)} {H(sc)}", lambda o: o == "-1")
# random cross-checks vs reference
n_rand = int(os.environ.get("N", "8"))
for i in range(n_rand):
    dk = os.urandom(120); ek = C.kem_keygen(dk); m_ = os.urandom(32); e = os.urandom(56)
    ct, ss = C.kem_encaps(ek, m_, e)
    q(f"KP {H(dk)}", lambda o, ek=ek: o == "0 " + ek.hex())
    q(f"KE {H(ek)} {H(m_)} {H(e)}", lambda o, ct=ct, ss=ss: o == f"0 {ct.hex()} {ss.hex()}")
    bad = bytearray(ct); bad[i % 1568] ^= 1
    q(f"KD {H(dk)} {H(bytes(bad))}", lambda o, dk=dk, bad=bytes(bad): o == "0 " + C.kem_decaps(dk, bad).hex())
    sk = os.urandom(89); pk = C.sig_keygen(sk); msg = os.urandom(i * 97); cx = os.urandom(i * 31 % 256); rnd = os.urandom(32)
    sg = C.sig_sign(sk, msg, cx, rnd)
    q(f"SP {H(sk)}", lambda o, pk=pk: o == pk.hex())
    q(f"SS {H(sk)} {H(cx)} {H(msg)} {H(rnd)}", lambda o, sg=sg: o == "0 " + sg.hex())
    q(f"SV {H(pk)} {H(cx)} {H(msg)} {H(sg)}", lambda o: o == "0")
    bs = bytearray(sg); bs[4627 + (i % 114)] ^= 1                     # Ed448 part tampered -> composite must fail
    q(f"SV {H(pk)} {H(cx)} {H(msg)} {H(bytes(bs))}", lambda o: o == "-1")
    bs = bytearray(sg); bs[i * 500 % 4627] ^= 1                       # ML-DSA part tampered
    q(f"SV {H(pk)} {H(cx)} {H(msg)} {H(bytes(bs))}", lambda o: o == "-1")
# low-order X448 peer key -> encaps must refuse
q(f"KE {H(ek[:1568] + bytes(56))} {H(os.urandom(32))} {H(os.urandom(56))}", lambda o: o.startswith("1 "))
q(f"SS {H(sk)} {H(os.urandom(256))} {H(b'x')} {H(bytes(32))}", lambda o: o.startswith("-1"))
out = subprocess.run(RUN + [EXE], input="\n".join(cmds) + "\n", capture_output=True, text=True).stdout.splitlines()
fails = [i for i, f in enumerate(exp) if i >= len(out) or not f(out[i].strip())]
for i in fails[:5]: print("FAIL", cmds[i][:60], "->", (out[i][:80] if i < len(out) else "<missing>"))
print(f"composite: {len(exp) - len(fails)}/{len(exp)} checks (official IETF KEM+SIG vectors, {n_rand} random rounds vs reference, negatives)")
sys.exit(1 if fails else 0)
