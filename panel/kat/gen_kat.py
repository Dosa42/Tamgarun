"""Generate the TAMGARUN silicon KAT bundle (panel/kat/tamgarun.kat) executed by the TAMGARUN panel on the device.

TAMGARUN = the owner's src/primitives.uagl + the UAGL ML-KEM-1024 port src/mlkem1024.uagl (nothing else).
Every expected value comes from an OFFICIAL vector file, read from tests/vectors/ (sha256 in tests/vectors/SHA256SUMS*):
  NIST CAVP SHS byte vectors (SHA-256 / SHA-512 ShortMsg + LongMsg), NIST CAVP SHA-3 XOF byte vectors (SHAKE128/256
  ShortMsg, LongMsg, VariableOut), NIST CAVP GCM (gcmEncryptExtIV256 / gcmDecrypt256, IVlen 96 + Taglen 128 = the owner
  API), RFC 4231 (HMAC-SHA-256), RFC 5869 (HKDF-SHA-256 A.1-A.3), RFC 7748 (X25519 5.2 incl. iterated 1 and 1000, 6.1),
  RFC 8032 7.1 (Ed25519) plus negatives built from those RFC 8032 vectors by the RFC 8032 5.1.7 / 5.1.3 rules,
  NIST ACVP (ML-DSA-87 keyGen/sigGen/sigVer, ML-KEM-1024 keyGen/encapDecap).
Never from UAGL output, never from a library. No random-input cases.

Line format:  <op> <field> ... ; fields are lowercase hex, '-' = empty, decimal where noted.
An expected field starting with '#' is SHA-256(expected bytes) (keeps large outputs small; exact comparison).
Ops: H2 S5 HS HD K1 SK X2 XI E2 EV GE GD | DG DS DV | MG ME MD MK MC   (see panel/src/kat.rs)
usage: python3 gen_kat.py   (writes tamgarun.kat + tamgarun.kat.sha256 + tamgarun.kat.manifest.json)
"""
import hashlib, json, os, re
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
V = os.path.join(ROOT, "tests", "vectors")

hx = lambda b: b.hex() if b else "-"
H = lambda b: "#" + hashlib.sha256(b).hexdigest()
L, src = [], {}
def add(group, line): L.append(line); src[group] = src.get(group, 0) + 1

def rsp(path):
    """NIST .rsp -> list of dicts (one per Len/COUNT/Count record); bracket headers are merged into each record."""
    out, hdr, cur = [], {}, None
    for line in open(path, encoding="ascii"):
        line = line.strip()
        if not line or line.startswith("#"): cur = None if not line else cur; continue
        if line.startswith("["):
            k, _, v = line[1:-1].partition("="); hdr[k.strip()] = v.strip(); continue
        if line == "FAIL": cur["FAIL"] = True; continue
        k, _, v = line.partition("=")
        k, v = k.strip(), v.strip()
        if cur is None or k in ("Len", "COUNT", "Count") and k in cur:
            cur = dict(hdr); out.append(cur)
        cur[k] = v
    return out
B = lambda s: bytes.fromhex(s) if s else b""

# ---- SHA-256 / SHA-512, NIST CAVP SHS (byte-oriented) ----
for alg, op in (("SHA256", "H2"), ("SHA512", "S5")):
    for kind in ("ShortMsg", "LongMsg"):
        for r in rsp(os.path.join(V, "cavp_shs", f"{alg}{kind}.rsp")):
            m = B(r["Msg"])[: int(r["Len"]) // 8]            # Len = 0 carries Msg = 00
            add(f"{alg[:3]}-{alg[3:]} [NIST CAVP {alg}{kind}.rsp]", f"{op} {hx(m)} {r['MD'].lower()}")

# ---- HMAC-SHA-256, RFC 4231 test cases 1-7 (case 5: output truncated to 128 bits, compared as prefix) ----
txt = open(os.path.join(V, "rfc4231", "rfc4231.txt"), encoding="ascii").read()
for sec in re.split(r"\n4\.\d+\.  Test Case ", txt)[1:8]:
    f, cur = {}, None
    for line in sec.splitlines():
        m = re.match(r"^\s{3}(Key|Data|HMAC-SHA-\d+)\s*=?\s+([0-9a-f]+)", line)
        if m: cur = m.group(1); f[cur] = m.group(2); continue
        m = re.match(r"^\s{18}([0-9a-f]+)\b", line)
        if m and cur: f[cur] += m.group(1); continue
        if not line.strip() or not line.startswith(" "): cur = None
    add("HMAC-SHA-256 [RFC 4231]", f"HS {f['Key']} {f['Data']} {f['HMAC-SHA-256']}")

# ---- HKDF-SHA-256, RFC 5869 A.1-A.3 (A.4-A.7 are SHA-1) ----
txt = open(os.path.join(V, "rfc5869", "rfc5869.txt"), encoding="ascii").read()
for n in (1, 2, 3):
    sec = txt.split(f"A.{n}.  Test Case {n}")[2 if txt.count(f"A.{n}.  Test Case {n}") > 1 else 1].split(f"A.{n + 1}.")[0]
    assert "Hash = SHA-256" in sec, n
    f = {}
    for k in ("IKM", "salt", "info", "L", "PRK", "OKM"):
        m = re.search(rf"^\s+{k}\s+=\s+(.*?)(?=\n\s*\n|^\s+[A-Za-z]+\s+=|\Z)", sec, re.S | re.M)
        v = m.group(1)
        f[k] = v.strip() if k == "L" else ("" if "(0 octets)" in v and "0x" not in v else re.sub(r"\(\d+ octets\)|0x|\s", "", v))
    add("HKDF-SHA-256 [RFC 5869]", f"HD {f['L']} {hx(B(f['salt']))} {f['IKM']} {hx(B(f['info']))} {f['PRK']} {f['OKM']}")

# ---- SHAKE128 / SHAKE256, NIST CAVP SHA-3 XOF byte vectors ----
for alg, op in (("SHAKE128", "K1"), ("SHAKE256", "SK")):
    for kind in ("ShortMsg", "LongMsg", "VariableOut"):
        for r in rsp(os.path.join(V, "cavp_shake", f"{alg}{kind}.rsp")):
            if "Len" in r: m = B(r["Msg"])[: int(r["Len"]) // 8]; ol = int(r["Outputlen"]) // 8
            else: m = B(r["Msg"]); ol = int(r["Outputlen"]) // 8
            add(f"{alg} [NIST CAVP {alg}{kind}.rsp]", f"{op} {ol} {hx(m)} {r['Output'].lower()}")

# ---- X25519, RFC 7748 5.2 (2 vectors + iterated 1 and 1000) and 6.1 (DH example) ----
txt = open(os.path.join(V, "rfc7748", "rfc7748.txt"), encoding="ascii").read()
s52 = txt.split("5.2.  Test Vectors")[2].split("The second type of test vector")[0].split("X448:")[0]
hexes = lambda s: re.findall(r"^\s+([0-9a-f]{64})\s*$", s, re.M)
v = hexes(s52); assert len(v) == 6, v
for i in range(0, 6, 3): add("X25519 [RFC 7748 5.2]", f"X2 {v[i]} {v[i + 1]} {v[i + 2]}")
it = txt.split("The second type of test vector")[1].split("X448:\n\n   After")[0]
one = re.search(r"After one iteration:\s+([0-9a-f]{64})", it).group(1)
thousand = re.search(r"After 1,000 iterations:\s+([0-9a-f]{64})", it).group(1)
add("X25519 [RFC 7748 5.2 iterated]", f"XI 1 {one}")
add("X25519 [RFC 7748 5.2 iterated]", f"XI 1000 {thousand}")
s61 = txt.split("6.1.  Curve25519")[2].split("6.2.  Curve448")[0]
a, A_, b, B_, K = hexes(s61)
base = "09" + "00" * 31
for k, u, o in ((a, base, A_), (b, base, B_), (a, B_, K), (b, A_, K)): add("X25519 [RFC 7748 6.1]", f"X2 {k} {u} {o}")

# ---- Ed25519, RFC 8032 7.1 (5 vectors) + negatives derived from them by RFC 8032 decoding rules ----
txt = open(os.path.join(V, "rfc8032", "rfc8032.txt"), encoding="ascii").read()
s71 = txt.split("7.1.  Test Vectors for Ed25519")[2].split("7.2.  Test Vectors for Ed25519ctx")[0]
ED = []
for blk in s71.split("-----TEST ")[1:]:
    f, cur, mlen = {}, None, None
    for line in blk.splitlines():
        m = re.match(r"^\s{3}(SECRET KEY|PUBLIC KEY|MESSAGE|SIGNATURE)\b(?: \(length (\d+) bytes?\))?:\s*$", line)
        if m: cur = m.group(1); f[cur] = ""; mlen = int(m.group(2)) if m.group(2) else mlen; continue
        if cur and re.fullmatch(r"\s+[0-9a-f]+\s*", line): f[cur] += line.strip(); continue
        if line.strip() == "ALGORITHM:": cur = None
    sk, pk, msg, sig = f["SECRET KEY"], f["PUBLIC KEY"], f["MESSAGE"], f["SIGNATURE"]
    assert len(sk) == 64 and len(pk) == 64 and len(sig) == 128 and len(msg) == 2 * mlen, (blk[:20], len(msg), mlen)
    ED.append((sk, pk, msg, sig))
    add("Ed25519 [RFC 8032 7.1]", f"E2 {sk} {pk} {msg or '-'} {sig}")
assert len(ED) == 5
P_ = 2**255 - 19; L_ = 2**252 + 27742317777372353535851937790883648493
le = lambda b: int.from_bytes(b, "little")
for sk, pk, msg, sig in ED[:3]:
    s = bytes.fromhex(sig); S = le(s[32:])
    add("Ed25519 negatives [RFC 8032 5.1.7: S >= L]", f"EV {pk} {msg or '-'} {(s[:32] + (S + L_).to_bytes(32, 'little')).hex()} 0")
    t = bytearray(s); t[0] ^= 1
    add("Ed25519 negatives [RFC 8032 7.1, R bit flipped]", f"EV {pk} {msg or '-'} {bytes(t).hex()} 0")
    mm = bytearray(bytes.fromhex(msg) or b"\0"); mm[-1] ^= 1
    add("Ed25519 negatives [RFC 8032 7.1, message changed]", f"EV {pk} {mm.hex()} {sig} 0")
    add("Ed25519 [RFC 8032 7.1 verify]", f"EV {pk} {msg or '-'} {sig} 1")
# non-canonical encodings (RFC 8032 5.1.3 step 1: y >= p is a decoding failure): y = p + 1 (the identity, non-canonical)
# as public key, and as R with a signature that satisfies the group equation, so only the encoding check can reject it.
NC = (P_ + 1).to_bytes(32, "little")
sk, pk, msg, sig = ED[1]
h = hashlib.sha512(bytes.fromhex(sk)).digest(); a = le(h[:32]) & ((1 << 254) - 8) | (1 << 254)
k = le(hashlib.sha512(NC + bytes.fromhex(pk) + bytes.fromhex(msg)).digest()) % L_
add("Ed25519 negatives [RFC 8032 5.1.3: non-canonical R]", f"EV {pk} {msg} {(NC + (k * a % L_).to_bytes(32, 'little')).hex()} 0")
# A = identity encoded as y = p + 1: [S]B = R + [k]A = R, so R = [S]B; choose S = 1, R = B (canonical base point encoding)
Bpt = (4 * pow(5, P_ - 2, P_) % P_).to_bytes(32, "little")
add("Ed25519 negatives [RFC 8032 5.1.3: non-canonical A]", f"EV {NC.hex()} {msg} {(Bpt + (1).to_bytes(32, 'little')).hex()} 0")

# ---- AES-256-GCM, NIST CAVP (IVlen 96, Taglen 128: the owner API takes a 12-byte IV and a 16-byte tag) ----
skipped = {}
for fn, op in (("gcmEncryptExtIV256.rsp", "GE"), ("gcmDecrypt256.rsp", "GD")):
    for r in rsp(os.path.join(V, "cavp_gcm", fn)):
        if r["IVlen"] != "96" or r["Taglen"] != "128": skipped[fn] = skipped.get(fn, 0) + 1; continue
        k, iv, ct, aad, tag = (r[x].lower() or "-" for x in ("Key", "IV", "CT", "AAD", "Tag"))
        if op == "GE": add(f"AES-256-GCM encrypt [NIST CAVP {fn}]", f"GE {k} {iv} {r['PT'].lower() or '-'} {aad} {ct} {tag}")
        else: add(f"AES-256-GCM decrypt [NIST CAVP {fn}]", f"GD {k} {iv} {ct} {aad} {tag} {'FAIL' if r.get('FAIL') else (r['PT'].lower() or '-')}")

# ---- ML-DSA-87, NIST ACVP (same interface mapping as oracle/run_acvp_mldsa.py) ----
A = os.path.join(V, "acvp")
_OID = lambda x: bytes([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, x])
PH = {"SHA2-224": (4, lambda m: hashlib.sha224(m).digest()), "SHA2-256": (1, lambda m: hashlib.sha256(m).digest()),
      "SHA2-384": (2, lambda m: hashlib.sha384(m).digest()), "SHA2-512": (3, lambda m: hashlib.sha512(m).digest()),
      "SHA2-512/224": (5, lambda m: hashlib.new("sha512_224", m).digest()), "SHA2-512/256": (6, lambda m: hashlib.new("sha512_256", m).digest()),
      "SHA3-224": (7, lambda m: hashlib.sha3_224(m).digest()), "SHA3-256": (8, lambda m: hashlib.sha3_256(m).digest()),
      "SHA3-384": (9, lambda m: hashlib.sha3_384(m).digest()), "SHA3-512": (10, lambda m: hashlib.sha3_512(m).digest()),
      "SHAKE-128": (11, lambda m: hashlib.shake_128(m).digest(32)), "SHAKE-256": (12, lambda m: hashlib.shake_256(m).digest(64))}
def load(name, ps):
    P = json.load(open(f"{A}/{name}/prompt.json")); E = json.load(open(f"{A}/{name}/expectedResults.json"))
    P = P[1] if isinstance(P, list) else P; E = E[1] if isinstance(E, list) else E
    exp = {t["tcId"]: t for g in E["testGroups"] for t in g["tests"]}
    return [(g, [(t, exp[t["tcId"]]) for t in g["tests"]]) for g in P["testGroups"] if g["parameterSet"] == ps]
def lanes(g, t):
    if g["signatureInterface"] == "internal":
        return [("U", [t["mu"].lower()])] if g["externalMu"] else [("I", [hx(bytes.fromhex(t["message"]))])]
    m, c = t["message"].lower() or "-", t["context"].lower() or "-"
    if g["preHash"] == "pure":
        return [("C", [c, m])] + ([("S", [m])] if c == "-" else [])
    if t["hashAlg"] == "SHA2-512": return [("H", [c, m])]
    x, f = PH[t["hashAlg"]]; return [("P", [c, (_OID(x) + f(bytes.fromhex(t["message"]))).hex()])]
for g, tests in load("ML-DSA-keyGen-FIPS204", "ML-DSA-87"):
    for t, e in tests: add("ml-dsa-87 keyGen [NIST ACVP]", f"DG {t['seed'].lower()} {H(bytes.fromhex(e['pk']))} {H(bytes.fromhex(e['sk']))}")
for vs in ("ML-DSA-sigGen-FIPS204", "ML-DSA-sigGen-FIPS204-tr1"):
    for g, tests in load(vs, "ML-DSA-87"):
        for t, e in tests:
            seed = t.get("seed", "").lower() if g.get("keyFormat") == "seed" else ""
            sk = t.get("sk", "").lower()
            rnd = "00" * 32 if g["deterministic"] else t["rnd"].lower()
            for op, args in lanes(g, t):
                key = ("seed:" + seed) if seed else sk
                add(f"ml-dsa-87 sigGen {op} [NIST ACVP {vs[7:]}]", f"DS {op} {key} {rnd} {' '.join(args)} {H(bytes.fromhex(e['signature']))}")
for g, tests in load("ML-DSA-sigVer-FIPS204", "ML-DSA-87"):
    for t, e in tests:
        for op, args in lanes(g, t):
            add(f"ml-dsa-87 sigVer {op} [NIST ACVP]", f"DV {op} {t['pk'].lower()} {t['signature'].lower()} {' '.join(args)} {1 if e['testPassed'] else 0}")

# ---- ML-KEM-1024 (UAGL port, src/mlkem1024.uagl), NIST ACVP ----
for g, tests in load("ML-KEM-keyGen-FIPS203", "ML-KEM-1024"):
    for t, e in tests: add("ml-kem-1024 keyGen [NIST ACVP]", f"MG {t['d'].lower()} {t['z'].lower()} {H(bytes.fromhex(e['ek']))} {H(bytes.fromhex(e['dk']))}")
for g, tests in load("ML-KEM-encapDecap-FIPS203", "ML-KEM-1024"):
    for t, e in tests:
        f = g["function"]
        if f == "encapsulation": add("ml-kem-1024 encap [NIST ACVP]", f"ME {t['ek'].lower()} {t['m'].lower()} {H(bytes.fromhex(e['c']))} {e['k'].lower()}")
        elif f == "decapsulation": add("ml-kem-1024 decap [NIST ACVP]", f"MD {t['dk'].lower()} {t['c'].lower()} {e['k'].lower()}")
        elif f == "decapsulationKeyCheck": add("ml-kem-1024 dk check [NIST ACVP]", f"MK {t['dk'].lower()} {1 if e['testPassed'] else 0}")
        elif f == "encapsulationKeyCheck": add("ml-kem-1024 ek check [NIST ACVP]", f"MC {t['ek'].lower()} {1 if e['testPassed'] else 0}")

body = "\n".join(L) + "\n"
open(os.path.join(HERE, "tamgarun.kat"), "w").write(body)
dig = hashlib.sha256(body.encode()).hexdigest()
open(os.path.join(HERE, "tamgarun.kat.sha256"), "w").write(dig + "  tamgarun.kat\n")
json.dump({"sha256": dig, "lines": len(L), "groups": src, "skipped_not_owner_api": skipped},
          open(os.path.join(HERE, "tamgarun.kat.manifest.json"), "w"), indent=1, sort_keys=True)
print(f"{len(L)} KAT lines, {len(body)} bytes, sha256 {dig}")
for k, v in sorted(src.items()): print(f"  {v:4d}  {k}")
for k, v in sorted(skipped.items()): print(f"  skipped (IV/tag length outside the owner API): {v:4d}  {k}")
