"""Run NIST ACVP ML-DSA-87 vectors (tests/vectors/acvp) through the UAGL ML-DSA exports.

usage: run_acvp_mldsa.py [--runner CMD] [HARNESS=oracle/build/dsa_a64]
Harness protocol: oracle/dsa_acvp_harness.c. Mapping of ACVP ML-DSA-87 groups to UAGL exports:
  keyGen                                     -> G  crypto_sign_keypair            (Alg. 6)
  sigGen/sigVer internal, externalMu=false   -> I/J mldsa87_{sign,verify}_internal (Alg. 7/8, M' = message)
  sigGen/sigVer internal, externalMu=true    -> U/W mldsa87_{sign,verify}_mu       (mu given)
  sigGen/sigVer external, pure (any ctx)     -> C/D mldsa87_{sign,verify}_ctx      (Alg. 2/3)
  sigGen/sigVer external, preHash SHA2-512   -> H/K mldsa87_hash_{sign,verify}_sha512 (Alg. 4/5, SHA-512 in UAGL)
  sigGen/sigVer external, preHash other hash -> P/Q mldsa87_prehash_{sign,verify}  (Alg. 4/5; PH(M) computed
                                                 here with hashlib and passed as OID || PH(M): this checks the
                                                 UAGL domain separation + core, not the UAGL hash, reported apart)
Additionally every external-pure test with an empty context is run through the legacy S/V
(crypto_sign / crypto_verify) entry points. deterministic=true uses rnd = 0^32. keyFormat=seed (tr1)
derives sk with G(seed) first. Every test is also cross-checked against dilithium-py 1.1.0
(_sign_internal / _verify_internal on the FIPS 204 M' built here; external_mu for mu groups) to confirm the
vector interpretation independently of the UAGL code. Exit 0 iff every UAGL test matches.
"""
import argparse, hashlib, json, os, shlex, subprocess, sys
from collections import Counter, defaultdict
from dilithium_py.ml_dsa import ML_DSA_87 as D

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
V = os.path.join(ROOT, "tests", "vectors", "acvp")

# FIPS 204 Sec. 5.4.1: DER OID 2.16.840.1.101.3.4.2.x, PH output lengths (SHAKE128: 256 bits, SHAKE256: 512 bits)
_OID = lambda x: bytes([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, x])
PH = {
    "SHA2-224": (4, lambda m: hashlib.sha224(m).digest()),
    "SHA2-256": (1, lambda m: hashlib.sha256(m).digest()),
    "SHA2-384": (2, lambda m: hashlib.sha384(m).digest()),
    "SHA2-512": (3, lambda m: hashlib.sha512(m).digest()),
    "SHA2-512/224": (5, lambda m: hashlib.new("sha512_224", m).digest()),
    "SHA2-512/256": (6, lambda m: hashlib.new("sha512_256", m).digest()),
    "SHA3-224": (7, lambda m: hashlib.sha3_224(m).digest()),
    "SHA3-256": (8, lambda m: hashlib.sha3_256(m).digest()),
    "SHA3-384": (9, lambda m: hashlib.sha3_384(m).digest()),
    "SHA3-512": (10, lambda m: hashlib.sha3_512(m).digest()),
    "SHAKE-128": (11, lambda m: hashlib.shake_128(m).digest(32)),
    "SHAKE-256": (12, lambda m: hashlib.shake_256(m).digest(64)),
}


def oid_ph(alg, m):
    x, h = PH[alg]
    return _OID(x) + h(m)


def load(name):
    P = json.load(open(f"{V}/{name}/prompt.json")); E = json.load(open(f"{V}/{name}/expectedResults.json"))
    P = P[1] if isinstance(P, list) else P; E = E[1] if isinstance(E, list) else E
    exp = {t["tcId"]: t for g in E["testGroups"] for t in g["tests"]}
    return [(g, [(t, exp[t["tcId"]]) for t in g["tests"]]) for g in P["testGroups"] if g["parameterSet"] == "ML-DSA-87"]


def run(cmd, reqs):
    o = subprocess.run(cmd, input="\n".join(reqs) + "\n", capture_output=True, text=True)
    out = o.stdout.splitlines()
    assert o.returncode == 0 and len(out) == len(reqs), (o.returncode, len(out), len(reqs), o.stderr[-300:])
    return out


h = lambda b: b.hex() or "-"


def plan(g, t):
    """-> list of (lane, op, fields...) UAGL requests, M' for dilithium-py (or ('mu', mu))."""
    si = g["signatureInterface"]
    if si == "internal":
        if g["externalMu"]:
            mu = bytes.fromhex(t["mu"]); return [("externalMu", "UW", [h(mu)])], ("mu", mu)
        mp = bytes.fromhex(t["message"]); return [("internal", "IJ", [h(mp)])], ("mp", mp)
    m, c = bytes.fromhex(t["message"]), bytes.fromhex(t["context"])
    if g["preHash"] == "pure":
        lanes = [("pure ctx", "CD", [h(c), h(m)])]
        if not c: lanes.append(("legacy crypto_sign/verify", "SV", [h(m)]))
        return lanes, ("mp", b"\0" + bytes([len(c)]) + c + m)
    op = oid_ph(t["hashAlg"], m)
    lane = ("preHash SHA2-512 (UAGL SHA-512)", "HK", [h(c), h(m)]) if t["hashAlg"] == "SHA2-512" else \
           ("preHash caller-digest", "PQ", [h(c), h(op)])
    return [lane], ("mp", b"\1" + bytes([len(c)]) + c + op)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--runner", default=os.environ.get("RUNNER", ""))
    ap.add_argument("harness", nargs="?", default=os.path.join(ROOT, "oracle", "build", "dsa_a64"))
    a = ap.parse_args()
    cmd = shlex.split(a.runner) + [a.harness]
    cnt, fails, py = defaultdict(Counter), [], defaultdict(Counter)

    def check(cat, lane, t, ok, detail):
        cnt[f"{cat} [{lane}]"]["pass" if ok else "FAIL"] += 1
        if not ok: fails.append(f"{cat} [{lane}] tcId={t['tcId']} {detail}")

    # keyGen
    for g, tests in load("ML-DSA-keyGen-FIPS204"):
        cat = f"keyGen/tg{g['tgId']}"
        for (t, e), o in zip(tests, run(cmd, [f"G {t['seed']}" for t, _ in tests])):
            pk, sk = o.split()
            check(cat, "keypair", t, pk == e["pk"].lower() and sk == e["sk"].lower(),
                  f"pk {'ok' if pk == e['pk'].lower() else 'DIFF'} sk {'ok' if sk == e['sk'].lower() else 'DIFF'}")
            rp, rs = D._keygen_internal(bytes.fromhex(t["seed"]))
            py[cat]["pass" if (rp.hex(), rs.hex()) == (e["pk"].lower(), e["sk"].lower()) else "FAIL"] += 1

    # sigGen (+tr1)
    for vs in ("ML-DSA-sigGen-FIPS204", "ML-DSA-sigGen-FIPS204-tr1"):
        for g, tests in load(vs):
            cat = (f"{vs[7:]}/tg{g['tgId']} {g['signatureInterface']}" + (f"/{g['preHash']}" if "preHash" in g else f"/externalMu={g['externalMu']}")
                   + f" {'det' if g['deterministic'] else 'hedged'}" + (f" key={g['keyFormat']}" if "keyFormat" in g else ""))
            sks = {}
            if g.get("keyFormat") == "seed":
                for (t, _), o in zip(tests, run(cmd, [f"G {t['seed']}" for t, _ in tests])):
                    sks[t["tcId"]] = o.split()[1]
            reqs, todo = [], []
            for t, e in tests:
                sk = sks.get(t["tcId"], t.get("sk", "").lower())
                rnd = "00" * 32 if g["deterministic"] else t["rnd"].lower()
                lanes, (kind, val) = plan(g, t)
                ref = D._sign_internal(bytes.fromhex(sk), val, bytes.fromhex(rnd), external_mu=(kind == "mu"))
                py[cat]["pass" if ref.hex() == e["signature"].lower() else "FAIL"] += 1
                for lane, ops, fields in lanes:
                    reqs.append(" ".join([ops[0], sk, rnd] + fields)); todo.append((t, e, lane))
            for (t, e, lane), o in zip(todo, run(cmd, reqs)):
                rc, sig = (o.split() + ["", ""])[:2]
                exp = e["signature"].lower()
                i = next((k for k in range(min(len(sig), len(exp))) if sig[k] != exp[k]), -1)
                check(cat, lane, t, rc == "0" and sig == exp, f"rc={rc} sig differs at byte {i // 2} ({o[:40]})")

    # sigVer
    for g, tests in load("ML-DSA-sigVer-FIPS204"):
        cat = f"sigVer/tg{g['tgId']} {g['signatureInterface']}" + (f"/{g['preHash']}" if "preHash" in g else f"/externalMu={g['externalMu']}")
        reqs, todo = [], []
        for t, e in tests:
            pkb, sg = bytes.fromhex(t["pk"]), bytes.fromhex(t["signature"])
            lanes, (kind, val) = plan(g, t)
            if kind == "mu":
                ref = None  # dilithium-py 1.1.0 has no verify entry point taking an external mu
                py[cat]["no entry point (external-mu verify)"] += 1
            else:
                ref = D._verify_internal(pkb, val, sg)
                py[cat]["pass" if ref == e["testPassed"] else "FAIL"] += 1
            for lane, ops, fields in lanes:
                reqs.append(" ".join([ops[1], t["pk"], h(sg)] + fields)); todo.append((t, e, lane))
        for (t, e, lane), o in zip(todo, run(cmd, reqs)):
            check(cat, lane, t, (o.strip() == "0") == e["testPassed"], f"verify rc={o.strip()} expected testPassed={e['testPassed']}")

    print(f"UAGL ML-DSA-87 vs ACVP ({' '.join(cmd)})")
    for c in sorted(cnt):
        print(f"  {c:96s} pass {cnt[c]['pass']:3d} FAIL {cnt[c]['FAIL']:3d}")
    lanes = defaultdict(Counter)
    for c, v in cnt.items(): lanes[c[c.index("[") + 1:-1]].update(v)
    print("per entry point:")
    for l in sorted(lanes): print(f"  {l:40s} pass {lanes[l]['pass']:3d} FAIL {lanes[l]['FAIL']:3d}")
    print("dilithium-py cross-check of the same vectors (vector interpretation):")
    for c in sorted(py):
        print(f"  {c:70s} {dict(py[c])}")
    for f in fails: print("  !!", f)
    tp, tf = sum(c["pass"] for c in cnt.values()), sum(c["FAIL"] for c in cnt.values())
    pf = sum(c["FAIL"] for c in py.values())
    print(f"RESULT UAGL ML-DSA-87: {tp} pass, {tf} FAIL, 0 not expressible (gaps); dilithium-py cross-check FAIL {pf}")
    return 1 if tf or pf or not tp else 0


if __name__ == "__main__":
    sys.exit(main())
