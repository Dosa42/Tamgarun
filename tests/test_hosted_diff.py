"""TAMGARUN hosted differential suite: every exported primitive of src/primitives.uagl and src/mlkem1024.uagl, called
through tests/prim_harness.c (batch mode, linked against build/tamgarun/all.o only), compared with independent
references used as test oracles only: hashlib/hmac (OpenSSL), cryptography (OpenSSL), kyber-py 1.2.0, dilithium-py
1.1.0, a pure-Python RFC 7748 ladder, plus the official vector files in tests/vectors (NIST CAVP SHS/SHAKE/GCM,
NIST ACVP ML-DSA-87/ML-KEM-512/768/1024, Wycheproof ML-KEM-512/768, RFC 4231, RFC 5869, RFC 7748, RFC 8032).

usage: python3 -I tests/test_hosted_diff.py HARNESS [--n N] [--n-pq N] [--seed S] [--only a,b] [--list]
  HARNESS  aarch64 static ELF built from tests/prim_harness.c + build/tamgarun/all.o (stack.sh hosted)
  --n      random cases per classical function (env HOSTED_N, default 1000)
  --n-pq   random cases per ML-DSA-87 / ML-KEM function (env HOSTED_N_PQ, default = --n)
  --n-kem  random cases per ML-KEM function only (env HOSTED_N_KEM, default = --n-pq); ML-DSA-87 keeps --n-pq
  --seed   RNG seed for the random inputs (env HOSTED_SEED, default: fresh, printed)
  RUNNER   env: command prefix for a developer pre-check on a non-aarch64 build host (output is not evidence)
  HOSTED_X25519_1M=1  also run the RFC 7748 1,000,000-iteration X25519 vector
Output: one line per test, "RESULT <name> pass=<n> fail=<n>"; up to 5 "FAIL <name> ..." detail lines per test
precede it. Final line "SUMMARY tests=<t> pass=<n> fail=<n>". Exit status 0 iff fail = 0 everywhere."""
import argparse, collections, hashlib, hmac, json, os, random, re, shlex, subprocess, sys
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives import serialization
from cryptography.exceptions import InvalidSignature, InvalidTag
from dilithium_py.ml_dsa import ML_DSA_87 as D
from kyber_py.ml_kem import ML_KEM_512, ML_KEM_768, ML_KEM_1024

HERE = os.path.dirname(os.path.abspath(__file__))
V = os.path.join(HERE, "vectors")
ap = argparse.ArgumentParser()
ap.add_argument("harness")
ap.add_argument("--n", type=int, default=int(os.environ.get("HOSTED_N", "1000")))
ap.add_argument("--n-pq", type=int, default=int(os.environ["HOSTED_N_PQ"]) if os.environ.get("HOSTED_N_PQ") else None)
ap.add_argument("--n-kem", type=int, default=int(os.environ["HOSTED_N_KEM"]) if os.environ.get("HOSTED_N_KEM") else None)
ap.add_argument("--seed", type=int, default=int(os.environ["HOSTED_SEED"]) if os.environ.get("HOSTED_SEED") else None)
ap.add_argument("--only", default=os.environ.get("HOSTED_ONLY", ""))
ap.add_argument("--list", action="store_true")
A = ap.parse_args()
N = A.n
NPQ = A.n_pq if A.n_pq is not None else N
NKEM = A.n_kem if A.n_kem is not None else NPQ
SEED = A.seed if A.seed is not None else int.from_bytes(os.urandom(8), "little")
RUN = shlex.split(os.environ.get("RUNNER", "")) + [A.harness]
rng = random.Random(SEED)
rb = rng.randbytes
H = lambda b: b.hex() if b else "-"
X = lambda s: bytes.fromhex(s) if s != "-" else b""


def batch(lines):
    o = subprocess.run(RUN + ["batch"], input="\n".join(lines) + "\n", capture_output=True, text=True)
    out = o.stdout.split("\n")[:len(lines)]
    if o.returncode != 0 or len(out) != len(lines) or (out and out[-1] == "" and lines):
        raise RuntimeError(f"harness rc={o.returncode} replies={len(out)}/{len(lines)} stderr={o.stderr[-300:]!r}")
    return out


class T:
    """one named test: count pass/fail, keep the first 5 failure details"""
    def __init__(s, name): s.name, s.p, s.f, s.d = name, 0, 0, []
    def ok(s, cond, detail=""):
        if cond: s.p += 1
        else:
            s.f += 1
            if len(s.d) < 5: s.d.append(str(detail)[:400])
        return cond
    def done(s):
        for d in s.d: print(f"FAIL {s.name} {d}")
        print(f"RESULT {s.name} pass={s.p} fail={s.f}", flush=True)
        RESULTS.append((s.name, s.p, s.f))
        return s


def lens(n, specials, hi=2048, big=(4096, 20000, 65536)):
    """n lengths: the listed boundary cases first, then mostly short, some long"""
    out = list(specials)[:n] + list(big)[:max(0, min(len(big), n - len(specials)))]
    while len(out) < n:
        out.append(rng.randrange(0, hi) if rng.random() < 0.9 else rng.randrange(hi, 3 * hi))
    return out[:n]


def chunklist(total):
    cs, s = [], 0
    while s < total and len(cs) < 60:
        c = rng.choice([0, 1, 2, 3, 7, rng.randrange(0, 64), rng.randrange(0, 300)]); cs.append(c); s += c
    return ",".join(map(str, cs)) if cs else "-"


TESTS, RESULTS = [], []
BLK = 50   # PQ iterations per harness invocation
def test(fn, name=None): TESTS.append((name or fn.__name__, fn)); return fn

# ---------------------------------------------------------------- SHA-2
def hash_random(name, op, ref, specials, stream=False):
    t = T(name); req, exp = [], []
    for L in lens(N, specials):
        m = rb(L)
        req.append(f"{op} {chunklist(L)} {H(m)}" if stream else f"{op} {H(m)}"); exp.append((L, ref(m).hex()))
    for (L, e), o in zip(exp, batch(req)): t.ok(o == e, f"len={L} got {o[:32]} exp {e[:32]}")
    return t.done()

B256 = [0, 1, 3, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 191, 192, 1000]
B512 = [0, 1, 3, 111, 112, 113, 127, 128, 129, 239, 240, 255, 256, 257, 1000]
test(lambda: hash_random("sha256_random", "H256", lambda m: hashlib.sha256(m).digest(), B256), "sha256_random")
test(lambda: hash_random("sha256_stream", "H256S", lambda m: hashlib.sha256(m).digest(), B256, True), "sha256_stream")
test(lambda: hash_random("sha512_random", "H512", lambda m: hashlib.sha512(m).digest(), B512), "sha512_random")
test(lambda: hash_random("sha512_oneshot_random", "H512O", lambda m: hashlib.sha512(m).digest(), B512), "sha512_oneshot_random")
test(lambda: hash_random("sha512_stream", "H512S", lambda m: hashlib.sha512(m).digest(), B512, True), "sha512_stream")


def rsp(path):
    """NIST .rsp -> list of dicts (section headers merged in as '[k]' keys)"""
    recs, cur, hdr = [], {}, {}
    for ln in open(path, encoding="ascii"):
        ln = ln.strip()
        if not ln or ln.startswith("#"):
            if cur: recs.append(cur); cur = {}
            continue
        if ln.startswith("["):
            if cur: recs.append(cur); cur = {}
            k, _, v = ln[1:-1].partition("=")
            hdr["[" + k.strip() + "]"] = v.strip(); continue
        if ln == "FAIL": cur["FAIL"] = True; continue
        k, _, v = ln.partition("=")
        if not cur: cur = dict(hdr)
        cur[k.strip()] = v.strip()
    if cur: recs.append(cur)
    return recs


def msg_of(r):
    return bytes.fromhex(r["Msg"])[: int(r["Len"]) // 8]


@test
def sha256_cavp():
    t = T("sha256_cavp"); req, exp = [], []
    for f in ("SHA256ShortMsg.rsp", "SHA256LongMsg.rsp"):
        for r in rsp(f"{V}/cavp_shs/{f}"):
            if "MD" in r and int(r["Len"]) % 8 == 0: req.append(f"H256 {H(msg_of(r))}"); exp.append((f, r["Len"], r["MD"]))
    for (f, L, e), o in zip(exp, batch(req)): t.ok(o == e, f"{f} Len={L}")
    return t.done()


@test
def sha512_cavp():
    t = T("sha512_cavp"); req, exp = [], []
    for f in ("SHA512ShortMsg.rsp", "SHA512LongMsg.rsp"):
        for r in rsp(f"{V}/cavp_shs/{f}"):
            if "MD" in r and int(r["Len"]) % 8 == 0:
                for op in ("H512", "H512O"): req.append(f"{op} {H(msg_of(r))}"); exp.append((f, op, r["Len"], r["MD"]))
    for (f, op, L, e), o in zip(exp, batch(req)): t.ok(o == e, f"{f} {op} Len={L}")
    return t.done()

# ---------------------------------------------------------------- HMAC / HKDF-SHA256
@test
def hmac_sha256_random():
    t = T("hmac_sha256_random"); req, exp = [], []
    kl = [0, 1, 31, 32, 33, 63, 64, 65, 100, 131, 200]
    for i, L in enumerate(lens(N, B256)):
        k = rb(kl[i] if i < len(kl) else rng.randrange(0, 200)); m = rb(L)
        req.append(f"HMAC {H(k)} {H(m)}"); exp.append((len(k), L, hmac.new(k, m, hashlib.sha256).hexdigest()))
    for (a, b, e), o in zip(exp, batch(req)): t.ok(o == e, f"klen={a} mlen={b}")
    return t.done()


def hkdf_ref(salt, ikm, info, L):
    prk = hmac.new(salt or bytes(32), ikm, hashlib.sha256).digest()
    okm, tb, i = b"", b"", 1
    while len(okm) < L:
        tb = hmac.new(prk, tb + info + bytes([i]), hashlib.sha256).digest(); okm += tb; i += 1
    return prk, okm[:L]


@test
def hkdf_sha256_random():
    t = T("hkdf_sha256_random"); req, exp = [], []
    Ls = [1, 31, 32, 33, 64, 65, 255, 256, 8159, 8160]
    for i in range(N):
        s, k, n = rb(rng.choice([0, 1, 32, 64, 65, rng.randrange(0, 100)])), rb(rng.randrange(0, 100)), rb(rng.randrange(0, 100))
        L = Ls[i] if i < len(Ls) else (rng.randrange(1, 300) if rng.random() < 0.9 else rng.randrange(300, 8161))
        prk, okm = hkdf_ref(s, k, n, L)
        req += [f"HKDFX {H(s)} {H(k)}", f"HKDFE {L} {prk.hex()} {H(n)}", f"HKDF {L} {H(s)} {H(k)} {H(n)}"]
        exp.append((L, prk.hex(), f"0 {okm.hex()}"))
    for L in (8161, 8192, 65535):     # RFC 5869: L <= 255 * HashLen; the UAGL functions must refuse longer
        req += [f"HKDFE {L} {'00' * 32} -", f"HKDF {L} - 00 -"]; exp.append((L, None, None))
    out = batch(req); j = 0
    for L, prk, okm in exp:
        if prk is None:
            a, b = out[j], out[j + 1]; j += 2
            t.ok(not a.startswith("0 ") and not b.startswith("0 "), f"L={L} accepted: {a[:12]} {b[:12]}")
        else:
            a, b, c = out[j:j + 3]; j += 3
            t.ok(a == prk and b == okm and c == okm, f"L={L} prk {a == prk} expand {b == okm} full {c == okm}")
    return t.done()


def rfc_blocks(path):
    return open(path, encoding="ascii").read().split("\n")


@test
def hmac_sha256_rfc4231():
    t = T("hmac_sha256_rfc4231"); lines = rfc_blocks(f"{V}/rfc4231/rfc4231.txt")
    cases, cur, field = [], None, None
    for ln in lines:
        m = re.match(r"^4\.\d+\.\s+Test Case (\d+)", ln)
        if m: cur = {"tc": int(m.group(1))}; cases.append(cur); field = None; continue
        if cur is None: continue
        m = re.match(r"^\s+(Key|Data|HMAC-SHA-\d+)\s*=?\s+([0-9a-f]+)(\s+\(.*\))?\s*$", ln)
        if m: field = m.group(1); cur[field] = m.group(2); continue
        m = re.match(r"^\s{10,}([0-9a-f]+)(\s+\(.*\))?\s*$", ln)
        if m and field: cur[field] += m.group(1); continue
        field = None
    cases = [c for c in cases if "HMAC-SHA-256" in c]
    out = batch([f"HMAC {c['Key']} {c['Data']}" for c in cases])
    for c, o in zip(cases, out):
        e = c["HMAC-SHA-256"]   # test case 5 lists the 128-bit truncation only
        ref = hmac.new(bytes.fromhex(c["Key"]), bytes.fromhex(c["Data"]), hashlib.sha256).hexdigest()
        t.ok(o.startswith(e) and o == ref, f"TC{c['tc']}")
    t.ok(len(cases) == 7, f"parsed {len(cases)} of 7 test cases")
    return t.done()


@test
def hkdf_sha256_rfc5869():
    t = T("hkdf_sha256_rfc5869"); txt = open(f"{V}/rfc5869/rfc5869.txt", encoding="ascii").read()
    cases = []
    for blk in re.split(r"\nA\.\d+\.\s+Test Case", txt)[1:]:
        if "Hash = SHA-256" not in blk: continue
        f, field = {}, None
        for ln in blk.split("\n"):
            m = re.match(r"^\s+(IKM|salt|info|L|PRK|OKM)\s*=\s*(?:0x)?([0-9a-f]*)(?:\s*\(.*\))?\s*$", ln)
            if m: field = m.group(1); f[field] = m.group(2); continue
            m = re.match(r"^\s{10,}([0-9a-f]+)(?:\s*\(.*\))?\s*$", ln)
            if m and field: f[field] += m.group(1); continue
            field = None
        f["L"] = int(f["L"]); cases.append(f)
    req = []
    for c in cases:
        req += [f"HKDFX {c['salt'] or '-'} {c['IKM'] or '-'}", f"HKDFE {c['L']} {c['PRK']} {c['info'] or '-'}",
                f"HKDF {c['L']} {c['salt'] or '-'} {c['IKM'] or '-'} {c['info'] or '-'}"]
    out = batch(req)
    for i, c in enumerate(cases):
        a, b, d = out[3 * i:3 * i + 3]
        t.ok(a == c["PRK"] and b == "0 " + c["OKM"] and d == "0 " + c["OKM"], f"case {i + 1}")
    t.ok(len(cases) == 3, f"parsed {len(cases)} of 3 SHA-256 cases")
    return t.done()

# ---------------------------------------------------------------- SHA-3 / SHAKE
K128 = [0, 1, 167, 168, 169, 335, 336, 337]
K136 = [0, 1, 135, 136, 137, 271, 272, 273]
K72 = [0, 1, 71, 72, 73, 143, 144, 145]


def outlen(i, sp):
    return sp[i] if i < len(sp) else (rng.randrange(1, 600) if rng.random() < 0.9 else rng.randrange(600, 5000))


@test
def shake128_stream():
    t = T("shake128_stream"); req, exp = [], []
    for i, L in enumerate(lens(N, K128)):
        m, ol = rb(L), outlen(i, [1, 167, 168, 169, 336, 337, 1000, 4096])
        req.append(f"SK128 {ol} {chunklist(L)} {H(m)}"); exp.append((L, ol, hashlib.shake_128(m).hexdigest(ol)))
    for (L, ol, e), o in zip(exp, batch(req)): t.ok(o == e, f"len={L} out={ol}")
    return t.done()


@test
def shake256_random():
    t = T("shake256_random"); req, exp = [], []
    for i, L in enumerate(lens(N, K136)):
        m, ol = rb(L), outlen(i, [1, 32, 64, 135, 136, 137, 272, 4096])
        req.append(f"SK256 {ol} {H(m)}"); exp.append((L, ol, hashlib.shake_256(m).hexdigest(ol)))
    for (L, ol, e), o in zip(exp, batch(req)): t.ok(o == e, f"len={L} out={ol}")
    return t.done()


@test
def shake256_stream():
    t = T("shake256_stream"); req, exp = [], []
    for i, L in enumerate(lens(N, K136)):
        m, ol = rb(L), outlen(i, [1, 32, 64, 135, 136, 137, 272, 4096])
        req.append(f"SK256S {ol} {chunklist(L)} {chunklist(ol)} {H(m)}"); exp.append((L, ol, hashlib.shake_256(m).hexdigest(ol)))
    for (L, ol, e), o in zip(exp, batch(req)): t.ok(o == e, f"len={L} out={ol}")
    return t.done()


def mlk_hash(name, op, ref, sp, two=False, xof=False):
    t = T(name); req, exp = [], []
    for i, L in enumerate(lens(N, sp)):
        m = rb(L); ol = outlen(i, [1, 32, 64, 128, 136, 168, 169, 640]) if xof else 0
        if two:
            c = rng.randrange(0, L + 1); a, b = m[:c], m[c:]
            req.append(f"{op} {ol} {H(a)} {H(b)}" if xof else f"{op} {H(a)} {H(b)}")
        else:
            req.append(f"{op} {ol} {H(m)}" if xof else f"{op} {H(m)}")
        exp.append((L, ol, ref(m, ol)))
    for (L, ol, e), o in zip(exp, batch(req)): t.ok(o == e, f"len={L} out={ol}")
    return t.done()

test(lambda: mlk_hash("sha3_256_random", "S3_256", lambda m, _: hashlib.sha3_256(m).hexdigest(), K136), "sha3_256_random")
test(lambda: mlk_hash("sha3_512_random", "S3_512", lambda m, _: hashlib.sha3_512(m).hexdigest(), K72), "sha3_512_random")
test(lambda: mlk_hash("sha3_512_2_random", "S3_512_2", lambda m, _: hashlib.sha3_512(m).hexdigest(), K72, two=True), "sha3_512_2_random")
test(lambda: mlk_hash("mlkem_shake128_random", "MSK128", lambda m, ol: hashlib.shake_128(m).hexdigest(ol), K128, xof=True), "mlkem_shake128_random")
test(lambda: mlk_hash("mlkem_shake256_random", "MSK256", lambda m, ol: hashlib.shake_256(m).hexdigest(ol), K136, xof=True), "mlkem_shake256_random")
test(lambda: mlk_hash("mlkem_shake256_2_random", "MSK256_2", lambda m, ol: hashlib.shake_256(m).hexdigest(ol), K136, two=True, xof=True), "mlkem_shake256_2_random")


def shake_cavp(name, bits, ops):
    t = T(name); req, exp = [], []
    hf = hashlib.shake_128 if bits == 128 else hashlib.shake_256
    for f in (f"SHAKE{bits}ShortMsg.rsp", f"SHAKE{bits}LongMsg.rsp", f"SHAKE{bits}VariableOut.rsp"):
        for r in rsp(f"{V}/cavp_shake/{f}"):
            if "Output" not in r: continue
            if "Len" in r:
                if int(r["Len"]) % 8: continue
                m = msg_of(r)
            else:
                m = bytes.fromhex(r["Msg"])
            ol = int(r.get("Outputlen", r.get("[Outputlen]", "0"))) // 8
            e = r["Output"][: 2 * ol]
            assert hf(m).hexdigest(ol) == e, f"vector parse {f}"
            for op in ops:
                req.append(op(ol, m)); exp.append((f, op.__name__ if hasattr(op, "__name__") else "", e))
    for (f, _, e), o in zip(exp, batch(req)): t.ok(o == e, f)
    return t.done()


def _sk128(ol, m): return f"SK128 {ol} - {H(m)}"
def _msk128(ol, m): return f"MSK128 {ol} {H(m)}"
def _sk256(ol, m): return f"SK256 {ol} {H(m)}"
def _msk256(ol, m): return f"MSK256 {ol} {H(m)}"
test(lambda: shake_cavp("shake128_cavp", 128, [_sk128, _msk128]), "shake128_cavp")
test(lambda: shake_cavp("shake256_cavp", 256, [_sk256, _msk256]), "shake256_cavp")

# ---------------------------------------------------------------- X25519
P25519 = 2**255 - 19


def x25519_ref(k, u):
    """RFC 7748 section 5, verbatim ladder"""
    k = bytearray(k); k[0] &= 248; k[31] &= 127; k[31] |= 64; k = int.from_bytes(k, "little")
    x1 = int.from_bytes(u, "little") & ((1 << 255) - 1); x1 %= P25519
    x2, z2, x3, z3, swap = 1, 0, x1, 1, 0
    for t in reversed(range(255)):
        kt = (k >> t) & 1; swap ^= kt
        if swap: x2, x3, z2, z3 = x3, x2, z3, z2
        swap = kt
        A = (x2 + z2) % P25519; AA = A * A % P25519; B = (x2 - z2) % P25519; BB = B * B % P25519; E = (AA - BB) % P25519
        C = (x3 + z3) % P25519; Dd = (x3 - z3) % P25519; DA = Dd * A % P25519; CB = C * B % P25519
        x3 = (DA + CB) ** 2 % P25519; z3 = x1 * (DA - CB) ** 2 % P25519; x2 = AA * BB % P25519; z2 = E * (AA + 121665 * E) % P25519
    if swap: x2, x3, z2, z3 = x3, x2, z3, z2
    return (x2 * pow(z2, P25519 - 2, P25519) % P25519).to_bytes(32, "little")


@test
def x25519_random():
    t = T("x25519_random"); req, exp = [], []
    special_u = [0, 1, P25519 - 1, P25519, P25519 + 1, 2**255 - 1, 2**256 - 1,
                 int.from_bytes(bytes.fromhex("e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800"), "little"),
                 int.from_bytes(bytes.fromhex("5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157"), "little")]
    for i in range(N):
        k = rb(32)
        u = special_u[i].to_bytes(32, "little") if i < len(special_u) else rb(32)
        e = x25519_ref(k, u)
        if i >= len(special_u) and i % 10 == 0:    # reference sanity vs cryptography (OpenSSL) on ordinary points
            try:
                c = X25519PrivateKey.from_private_bytes(k).exchange(X25519PublicKey.from_public_bytes(u))
                assert c == e, "pure-Python RFC 7748 reference disagrees with cryptography"
            except ValueError:
                assert e == bytes(32)
        req.append(f"X {k.hex()} {u.hex()}"); exp.append((i, e.hex()))
    for (i, e), o in zip(exp, batch(req)): t.ok(o == e, f"case {i}")
    return t.done()


@test
def x25519_rfc7748():
    t = T("x25519_rfc7748"); L = rfc_blocks(f"{V}/rfc7748/rfc7748.txt")
    nxt = lambda i: next(L[j].strip() for j in range(i + 1, i + 4) if re.fullmatch(r"[0-9a-f]{64}", L[j].strip()))
    vec, it, dh = [], {}, {}
    i0 = next(i for i, l in enumerate(L) if l.strip() == "X25519:")
    for i in range(i0, i0 + 40):
        if L[i].strip() == "Input scalar:": vec.append([nxt(i)])
        elif L[i].strip() == "Input u-coordinate:": vec[-1].append(nxt(i))
        elif L[i].strip() == "Output u-coordinate:": vec[-1].append(nxt(i))
    i1 = next(i for i, l in enumerate(L) if l.strip() == "After one iteration:")
    for i in range(i1, i1 + 6):
        m = re.match(r"\s*After ([\d,]+|one) iterations?:", L[i])
        if m: it[1 if m.group(1) == "one" else int(m.group(1).replace(",", ""))] = nxt(i)
    keys = {"Alice's private key, a:": "a", "Alice's public key, X25519(a, 9):": "A", "Bob's private key, b:": "b",
            "Bob's public key, X25519(b, 9):": "B", "Their shared secret, K:": "K"}
    for i, l in enumerate(L):            # first (X25519) block of section 6.1 only; the X448 block follows it
        if l.strip() in keys and keys[l.strip()] not in dh: dh[keys[l.strip()]] = nxt(i)
    a, A_, b, B_, K = dh["a"], dh["A"], dh["b"], dh["B"], dh["K"]
    nine = (9).to_bytes(32, "little").hex()
    req = [f"X {k} {u}" for k, u, _ in vec] + [f"X {a} {nine}", f"X {b} {nine}", f"X {a} {B_}", f"X {b} {A_}"]
    want = [o for _, _, o in vec] + [A_, B_, K, K]
    iters = [1, 1000] + ([1000000] if os.environ.get("HOSTED_X25519_1M") == "1" else [])
    req += [f"XI {n}" for n in iters]; want += [it[n] for n in iters]
    for (r, w), o in zip(zip(req, want), batch(req)): t.ok(o == w, r[:40])
    t.ok(len(vec) == 2 and len(it) == 3, f"parsed {len(vec)} vectors, {len(it)} iteration values")
    return t.done()

# ---------------------------------------------------------------- Ed25519
def raw_pk(sk):
    return Ed25519PrivateKey.from_private_bytes(sk).public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)


@test
def ed25519_random():
    t = T("ed25519_random"); req, exp = [], []
    for i, L in enumerate(lens(N, [0, 1, 63, 64, 111, 112, 127, 128, 129, 1023], hi=1500)):
        sk, m = rb(32), rb(L); s = Ed25519PrivateKey.from_private_bytes(sk); pk = raw_pk(sk); sig = s.sign(m)
        j = rng.randrange(64); bad = sig[:j] + bytes([sig[j] ^ (1 << rng.randrange(8))]) + sig[j + 1:]
        wpk = raw_pk(rb(32))
        req += [f"ESIG {sk.hex()} {H(m)}", f"EV {bad.hex()} {pk.hex()} {H(m)}", f"ESIGX {sk.hex()} {wpk.hex()} {H(m)}"]
        exp.append((L, f"0 {pk.hex()} {sig.hex()} 0"))
    out = batch(req)
    for k, (L, e) in enumerate(exp):
        a, b, c = out[3 * k:3 * k + 3]
        t.ok(a == e and b != "0" and not c.startswith("0 "), f"len={L} sign/pk/verify {a == e} tamper-rejected {b != '0'} wrong-pk-refused {not c.startswith('0 ')}")
    return t.done()


@test
def ed25519_rfc8032():
    t = T("ed25519_rfc8032"); L = rfc_blocks(f"{V}/rfc8032/rfc8032.txt")
    tests, cur, field = [], None, None
    for ln in L:
        s = ln.strip()
        if s.startswith("-----"):        # "-----TEST x" opens a test; any other "-----" line closes it
            cur = {"name": s[9:].strip(), "f": {}} if s.startswith("-----TEST") else None; field = None
            if cur: tests.append(cur)
            continue
        if cur is None: continue
        if s in ("ALGORITHM:", "SECRET KEY:", "PUBLIC KEY:", "SIGNATURE:", "CONTEXT:") or s.startswith("MESSAGE"):
            field = s.split(" (")[0].rstrip(":"); cur["f"][field] = ""; continue
        if field and re.fullmatch(r"[0-9a-f]+", s): cur["f"][field] += s
        elif field == "ALGORITHM" and s: cur["f"][field] = s
    eds = [c for c in tests if c["f"].get("ALGORITHM") == "Ed25519"]
    req = []
    for c in eds:
        f = c["f"]; sig = bytes.fromhex(f["SIGNATURE"]); bad = bytes([sig[0] ^ 1]) + sig[1:]
        req += [f"ESIG {f['SECRET KEY']} {f['MESSAGE'] or '-'}", f"EV {f['SIGNATURE']} {f['PUBLIC KEY']} {f['MESSAGE'] or '-'}",
                f"EV {bad.hex()} {f['PUBLIC KEY']} {f['MESSAGE'] or '-'}"]
    out = batch(req)
    for k, c in enumerate(eds):
        f = c["f"]; a, b, d = out[3 * k:3 * k + 3]
        t.ok(a == f"0 {f['PUBLIC KEY']} {f['SIGNATURE']} 0" and b == "0" and d != "0", f"TEST {c['name']}")
    t.ok(len(eds) == 5, f"parsed {len(eds)} of 5 Ed25519 tests")
    return t.done()

# ---------------------------------------------------------------- AES-256-GCM
@test
def aes256_gcm_random():
    t = T("aes256_gcm_random"); req, plan = [], []
    for i, L in enumerate(lens(N, [0, 1, 15, 16, 17, 31, 32, 33, 64, 255], hi=1500)):
        key, iv, pt = rb(32), rb(12), rb(L)
        aad = b"" if rng.random() < 0.2 else rb(rng.choice([1, 15, 16, 17, rng.randrange(0, 300)]))
        c = AESGCM(key).encrypt(iv, pt, aad); ct, tag = c[:-16], c[-16:]
        what = rng.choice(["tag", "ct", "aad", "iv"])
        if what == "ct" and not ct: what = "tag"
        if what == "aad" and not aad: what = "tag"
        k2, iv2, ct2, aad2, tag2 = key, iv, ct, aad, tag
        flip = lambda b: (lambda j: b[:j] + bytes([b[j] ^ (1 << rng.randrange(8))]) + b[j + 1:])(rng.randrange(len(b)))
        if what == "tag": tag2 = flip(tag)
        elif what == "ct": ct2 = flip(ct)
        elif what == "aad": aad2 = flip(aad)
        else: iv2 = flip(iv)
        try: AESGCM(k2).decrypt(iv2, ct2 + tag2, aad2); raise AssertionError("reference accepted a tampered input")
        except InvalidTag: pass
        lines = [f"GE {key.hex()} {iv.hex()} {H(pt)} {H(aad)}", f"GD {key.hex()} {iv.hex()} {H(ct)} {H(aad)} {tag.hex()}",
                 f"GD {k2.hex()} {iv2.hex()} {H(ct2)} {H(aad2)} {tag2.hex()}"]
        want = [f"0 {H(ct)} {tag.hex()}", f"0 {H(pt)}", None]
        if not aad:   # no-AAD entry points on the same inputs
            lines += [f"GE0 {key.hex()} {iv.hex()} {H(pt)}", f"GD0 {key.hex()} {iv.hex()} {H(ct)} {tag.hex()}",
                      f"GD0 {k2.hex()} {iv2.hex()} {H(ct2)} {tag2.hex()}"]
            want += [f"0 {H(ct)} {tag.hex()}", f"0 {H(pt)}", None]
        req += lines; plan.append((L, len(aad), what, want))
    out = batch(req); j = 0
    for L, al, what, want in plan:
        got = out[j:j + len(want)]; j += len(want)
        good = all((g == w) if w is not None else (not g.startswith("0 ") and g.endswith(" 1")) for g, w in zip(got, want))
        t.ok(good, f"pt={L} aad={al} tamper={what} got={[g[:24] for g in got]}")
    return t.done()


@test
def aes256_gcm_cavp_encrypt():
    t = T("aes256_gcm_cavp_encrypt"); req, exp = [], []
    for r in rsp(f"{V}/cavp_gcm/gcmEncryptExtIV256.rsp"):
        if "Tag" not in r or r.get("[IVlen]") != "96": continue
        req.append(f"GE {r['Key']} {r['IV']} {r['PT'] or '-'} {r['AAD'] or '-'}"); exp.append(r)
    for r, o in zip(exp, batch(req)):
        rc, ct, tag = o.split(" ")
        t.ok(rc == "0" and ct == (r["CT"] or "-") and tag.startswith(r["Tag"]), f"Count={r['Count']} PTlen={r['[PTlen]']} AADlen={r['[AADlen]']} Taglen={r['[Taglen]']}")
    return t.done()


@test
def aes256_gcm_cavp_decrypt():
    t = T("aes256_gcm_cavp_decrypt"); req, exp = [], []
    for r in rsp(f"{V}/cavp_gcm/gcmDecrypt256.rsp"):     # the API takes a 128-bit tag: Taglen = 128, IVlen = 96 groups
        if "Tag" not in r or r.get("[IVlen]") != "96" or r.get("[Taglen]") != "128": continue
        req.append(f"GD {r['Key']} {r['IV']} {r['CT'] or '-'} {r['AAD'] or '-'} {r['Tag']}"); exp.append(r)
    for r, o in zip(exp, batch(req)):
        if r.get("FAIL"): t.ok(not o.startswith("0 ") and o.endswith(" 1"), f"Count={r['Count']} forged tag: {o[:20]}")
        else: t.ok(o == f"0 {r['PT'] or '-'}", f"Count={r['Count']} PTlen={r['[PTlen]']}")
    return t.done()

# ---------------------------------------------------------------- ML-DSA-87
_OID = lambda x: bytes([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, x])
PH = {"SHA2-224": (4, lambda m: hashlib.sha224(m).digest()), "SHA2-256": (1, lambda m: hashlib.sha256(m).digest()),
      "SHA2-384": (2, lambda m: hashlib.sha384(m).digest()), "SHA2-512": (3, lambda m: hashlib.sha512(m).digest()),
      "SHA2-512/224": (5, lambda m: hashlib.new("sha512_224", m).digest()), "SHA2-512/256": (6, lambda m: hashlib.new("sha512_256", m).digest()),
      "SHA3-224": (7, lambda m: hashlib.sha3_224(m).digest()), "SHA3-256": (8, lambda m: hashlib.sha3_256(m).digest()),
      "SHA3-384": (9, lambda m: hashlib.sha3_384(m).digest()), "SHA3-512": (10, lambda m: hashlib.sha3_512(m).digest()),
      "SHAKE-128": (11, lambda m: hashlib.shake_128(m).digest(32)), "SHAKE-256": (12, lambda m: hashlib.shake_256(m).digest(64))}
oidph = lambda alg, m: _OID(PH[alg][0]) + PH[alg][1](m)
LANES = [("S", "mldsa87_sign"), ("I", "mldsa87_sign_internal"), ("C", "mldsa87_sign_ctx"), ("U", "mldsa87_sign_mu"),
         ("H", "mldsa87_hash_sign_sha512"), ("P", "mldsa87_prehash_sign")]


def flipbit(b):
    j = rng.randrange(len(b)); return b[:j] + bytes([b[j] ^ (1 << rng.randrange(8))]) + b[j + 1:]


def hintpad(sig):
    """FIPS 204 Alg. 21 HintBitUnpack: the bytes after the last used hint index (omega = 75, k = 8) must be zero; set one.
    (dilithium-py 1.1.0 accepts such signatures, so this expectation comes from the standard, not from the reference.)"""
    h = sig[-83:]; used = h[75 + 7]
    if used >= 75: return flipbit(sig)
    j = len(sig) - 83 + rng.randrange(used, 75)
    return sig[:j] + bytes([sig[j] | (1 << rng.randrange(8))]) + sig[j + 1:]


def diffpos(a, b):
    return next((i for i in range(len(a)) if a[i] != b[i]), -1)


@test
def mldsa87_random():
    tk = T("mldsa87_keygen"); ts = {l: T(n) for l, n in LANES}
    for b0 in range(0, NPQ, BLK):        # bounded request size per harness run (device memory)
        req, plan = [], []
        for i in range(b0, min(NPQ, b0 + BLK)):
            xi = rb(32); pk, sk = D._keygen_internal(xi)
            rnd = bytes(32) if i % 2 == 0 else rb(32)
            L = rng.choice([0, 1, 64, 135, 136, 137, rng.randrange(0, 2000), rng.randrange(0, 2000), rng.randrange(2000, 20000)])
            msg = rb(L); cl = rng.choice([0, 1, 255, rng.randrange(0, 256)]); ctx = rb(cl)
            mu, mp, alg = rb(64), rb(L), rng.choice(sorted(PH))
            op = oidph(alg, msg)
            lane = {"S": ([H(msg)], b"\0\0" + msg, False), "I": ([H(mp)], mp, False),
                    "C": ([H(ctx), H(msg)], b"\0" + bytes([cl]) + ctx + msg, False), "U": ([mu.hex()], mu, True),
                    "H": ([H(ctx), H(msg)], b"\1" + bytes([cl]) + ctx + oidph("SHA2-512", msg), False),
                    "P": ([H(ctx), H(op)], b"\1" + bytes([cl]) + ctx + op, False)}
            req.append(f"DKG {xi.hex()}"); exp_l = []
            for l, _ in LANES:
                args, mprime, ext = lane[l]
                ref = D._sign_internal(sk, mprime, rnd, external_mu=ext)
                bad1, bad2 = flipbit(ref), hintpad(ref)
                req += [f"DS {l} {sk.hex()} {rnd.hex()} " + " ".join(args), f"DV {l} {pk.hex()} {ref.hex()} " + " ".join(args),
                        f"DV {l} {pk.hex()} {bad1.hex()} " + " ".join(args), f"DV {l} {pk.hex()} {bad2.hex()} " + " ".join(args)]
                exp_l.append((l, ref.hex(), diffpos(ref, bad1), diffpos(ref, bad2)))
            plan.append((L, cl, alg, f"{pk.hex()} {sk.hex()}", exp_l))
        out = batch(req); j = 0
        for L, cl, alg, ekp, exp_l in plan:
            tk.ok(out[j] == ekp, f"keygen L={L}"); j += 1
            for l, ref, p1, p2 in exp_l:
                s, v, vb, vh = out[j:j + 4]; j += 4
                ts[l].ok(s == f"0 {ref}" and v == "0" and vb != "0" and vh != "0",
                         f"L={L} |ctx|={cl} ph={alg} sig {s == '0 ' + ref} verify {v} bitflip@{p1} {vb} hint-padding@{p2} {vh}")
    tk.done()
    for l, _ in LANES: ts[l].done()


def acvp(name, vdir="acvp"):
    P = json.load(open(f"{V}/{vdir}/{name}/prompt.json")); E = json.load(open(f"{V}/{vdir}/{name}/expectedResults.json"))
    P = P[1] if isinstance(P, list) else P; E = E[1] if isinstance(E, list) else E
    exp = {t["tcId"]: t for g in E["testGroups"] for t in g["tests"]}
    return [(g, [(t, exp[t["tcId"]]) for t in g["tests"]]) for g in P["testGroups"]]


def dsa_lane(g, t):
    """ACVP group/test -> (lane, args) on the UAGL exports (mapping as in oracle/run_acvp_mldsa.py)"""
    if g["signatureInterface"] == "internal":
        return ("U", [t["mu"]]) if g["externalMu"] else ("I", [t["message"] or "-"])
    m, c = t["message"] or "-", t["context"] or "-"
    if g["preHash"] == "pure": return "C", [c, m]
    if t["hashAlg"] == "SHA2-512": return "H", [c, m]
    return "P", [c, oidph(t["hashAlg"], bytes.fromhex(t["message"])).hex()]


@test
def mldsa87_acvp():
    tk, ts, tv = T("mldsa87_acvp_keygen"), T("mldsa87_acvp_siggen"), T("mldsa87_acvp_sigver")
    for g, tests in acvp("ML-DSA-keyGen-FIPS204"):
        for (t, e), o in zip(tests, batch([f"DKG {t['seed']}" for t, _ in tests])):
            tk.ok(o == f"{e['pk'].lower()} {e['sk'].lower()}", f"tcId={t['tcId']}")
    for vs in ("ML-DSA-sigGen-FIPS204", "ML-DSA-sigGen-FIPS204-tr1"):
        for g, tests in acvp(vs):
            sks = {}
            if g.get("keyFormat") == "seed":
                for (t, _), o in zip(tests, batch([f"DKG {t['seed']}" for t, _ in tests])): sks[t["tcId"]] = o.split()[1]
            req = []
            for t, _ in tests:
                sk = sks.get(t["tcId"], t.get("sk", "").lower()); rnd = "00" * 32 if g["deterministic"] else t["rnd"].lower()
                l, args = dsa_lane(g, t); req.append(f"DS {l} {sk} {rnd} " + " ".join(args))
                if l == "C" and not t["context"]: req.append(f"DS S {sk} {rnd} {t['message'] or '-'}")   # legacy crypto_sign
            out = iter(batch(req))
            for t, e in tests:
                l, _ = dsa_lane(g, t); good = next(out) == f"0 {e['signature'].lower()}"
                if l == "C" and not t["context"]: good = good and next(out) == f"0 {e['signature'].lower()}"
                ts.ok(good, f"{vs} tg{g['tgId']} tcId={t['tcId']} lane={l}")
    for g, tests in acvp("ML-DSA-sigVer-FIPS204"):
        req = []
        for t, _ in tests:
            l, args = dsa_lane(g, t); req.append(f"DV {l} {t['pk']} {t['signature']} " + " ".join(args))
        for (t, e), o in zip(tests, batch(req)): tv.ok((o == "0") == e["testPassed"], f"tg{g['tgId']} tcId={t['tcId']} got {o}")
    tk.done(); ts.done(); tv.done()

# ---------------------------------------------------------------- ML-KEM (512 / 768 / 1024; jade_* aliases)
KEMS = {512: ML_KEM_512, 768: ML_KEM_768, 1024: ML_KEM_1024}


def mlkem_random(k):
    R = KEMS[k]; names = ["keygen", "encaps", "decaps", "implicit_reject", "key_checks", "jade_alias"]
    t = {n: T(f"mlkem{k}_{n}") for n in names}
    for b0 in range(0, NKEM, BLK):       # bounded request size per harness run (device memory)
        req, plan = [], []
        for i in range(b0, min(NKEM, b0 + BLK)):
            d, z, m = rb(32), rb(32), rb(32)
            ek, dk = R._keygen_internal(d, z); K, c = R._encaps_internal(ek, m)
            cbad = flipbit(c); crnd = rb(len(c))
            Kbad, Krnd = R._decaps_internal(dk, cbad), R._decaps_internal(dk, crnd)
            kk = k // 256; j = rng.randrange(256 * kk)        # coefficient index in t-hat; set it to 4095 >= q
            ekb = bytearray(ek); o = (j // 2) * 3
            if j % 2 == 0: ekb[o] = 0xFF; ekb[o + 1] |= 0x0F
            else: ekb[o + 1] |= 0xF0; ekb[o + 2] = 0xFF
            ekb = bytes(ekb)
            try: R._encaps_internal(ekb, m); raise AssertionError("kyber-py accepted an ek with a coefficient >= q")
            except ValueError: pass
            hpos = 768 * kk + 32 + rng.randrange(32)           # dk = dk_pke || ek || H(ek) || z: flip a bit inside H(ek)
            dkb = bytearray(dk); dkb[hpos] ^= 1 << rng.randrange(8); dkb = bytes(dkb)
            lines = [f"KG {k} {d.hex()}{z.hex()}", f"KE {k} {ek.hex()} {m.hex()}", f"KD {k} {c.hex()} {dk.hex()}",
                     f"KD {k} {cbad.hex()} {dk.hex()}", f"KD {k} {crnd.hex()} {dk.hex()}",
                     f"KP {k} {ek.hex()}", f"KS {k} {dk.hex()}", f"KP {k} {ekb.hex()}", f"KE {k} {ekb.hex()} {m.hex()}",
                     f"KS {k} {dkb.hex()}", f"KD {k} {c.hex()} {dkb.hex()}"]
            alias = i % 10 == 0
            if alias:
                lines += [f"KG -{k} {d.hex()}{z.hex()}", f"KE -{k} {ek.hex()} {m.hex()}", f"KD -{k} {cbad.hex()} {dk.hex()}",
                          f"KP -{k} {ekb.hex()}", f"KS -{k} {dkb.hex()}"]
            req += lines; plan.append((len(lines), f"0 {ek.hex()} {dk.hex()}", f"0 {c.hex()} {K.hex()}", f"0 {K.hex()}",
                                       f"0 {Kbad.hex()}", f"0 {Krnd.hex()}", alias))
        out = batch(req); j = 0
        for n, kg, ke, kd, kb, kr, alias in plan:
            o = out[j:j + n]; j += n
            t["keygen"].ok(o[0] == kg, "keygen")
            t["encaps"].ok(o[1] == ke, "encaps")
            t["decaps"].ok(o[2] == kd, "decaps")
            t["implicit_reject"].ok(o[3] == kb and o[4] == kr, f"flipped {o[3] == kb} random {o[4] == kr}")
            t["key_checks"].ok(o[5] == "0" and o[6] == "0" and o[7] != "0" and not o[8].startswith("0 ") and o[9] != "0"
                               and not o[10].startswith("0 "), f"valid ek {o[5]} dk {o[6]}; bad ek check {o[7]} enc {o[8][:4]}; bad dk check {o[9]} dec {o[10][:4]}")
            if alias:
                a = o[11:16]
                t["jade_alias"].ok(a[0] == kg and a[1] == ke and a[2] == kb and a[3] != "0" and a[4] != "0", "jade alias differs")
    for n in names: t[n].done()

test(lambda: mlkem_random(1024), "mlkem1024_random")
test(lambda: mlkem_random(768), "mlkem768_random")
test(lambda: mlkem_random(512), "mlkem512_random")


def mlkem_acvp(k, vdir="acvp"):
    """NIST ACVP ML-KEM keyGen / encapDecap (+ tr1) for parameter set ML-KEM-<k> through the UAGL exports (KG/KE/KD/KP/KS)."""
    P = f"ML-KEM-{k}"
    tk, te, td, tc = (T(f"mlkem{k}_acvp_{n}") for n in ("keygen", "encaps", "decaps", "keycheck"))
    for g, tests in acvp("ML-KEM-keyGen-FIPS203", vdir):
        if g["parameterSet"] != P: continue
        for (t, e), o in zip(tests, batch([f"KG {k} {t['d']}{t['z']}" for t, _ in tests])):
            tk.ok(o == f"0 {e['ek'].lower()} {e['dk'].lower()}", f"tcId={t['tcId']}")
    for vs in ("ML-KEM-encapDecap-FIPS203", "ML-KEM-encapDecap-FIPS203-tr1"):
        for g, tests in acvp(vs, vdir):
            if g["parameterSet"] != P: continue
            f = g["function"]
            if f == "encapsulation":
                for (t, e), o in zip(tests, batch([f"KE {k} {t['ek']} {t['m']}" for t, _ in tests])):
                    te.ok(o == f"0 {e['c'].lower()} {e['k'].lower()}", f"{vs} tcId={t['tcId']}")
            elif f == "decapsulation":
                if g.get("keyFormat") == "seed":
                    dks = [o.split()[2] for o in batch([f"KG {k} {t['d']}{t['z']}" for t, _ in tests])]
                else:
                    dks = [t["dk"] for t, _ in tests]
                for (t, e), o in zip(tests, batch([f"KD {k} {t['c']} {dk}" for (t, _), dk in zip(tests, dks)])):
                    td.ok(o == f"0 {e['k'].lower()}", f"{vs} tcId={t['tcId']}")
            elif f == "encapsulationKeyCheck":
                for (t, e), o in zip(tests, batch([f"KP {k} {t['ek']}" for t, _ in tests])):
                    tc.ok((o == "0") == e["testPassed"], f"{vs} ek tcId={t['tcId']} got {o}")
            elif f == "decapsulationKeyCheck":
                for (t, e), o in zip(tests, batch([f"KS {k} {t['dk']}" for t, _ in tests])):
                    tc.ok((o == "0") == e["testPassed"], f"{vs} dk tcId={t['tcId']} got {o}")
            else:
                raise ValueError(f"unknown ACVP function {f}")
    for x in (tk, te, td, tc):
        if x.p + x.f == 0: x.ok(False, f"no ACVP {P} vectors found in tests/vectors/{vdir}")   # never a silent empty pass
        x.done()

test(lambda: mlkem_acvp(1024), "mlkem1024_acvp")
# ML-KEM-512 / ML-KEM-768: src/mlkem1024.uagl also exports mlkem512_* / mlkem768_* (+ jade_* aliases); official vectors for
# them are stored separately (tests/vectors/acvp_mlkem512_768, filtered by oracle/extract_acvp.py, same ACVP commit).
test(lambda: mlkem_acvp(768, "acvp_mlkem512_768"), "mlkem768_acvp")
test(lambda: mlkem_acvp(512, "acvp_mlkem512_768"), "mlkem512_acvp")

WPV = os.path.join(os.path.dirname(os.path.abspath(__file__)), "wycheproof", "vectors")


def mlkem_wycheproof(k):
    """Project Wycheproof mlkem_<k>_{test,keygen_seed_test,encaps_test,semi_expanded_decaps_test}.json (C2SP commit in
    tests/wycheproof/vectors/SOURCES.md) through the UAGL exports; same rules as run_wycheproof.py wp_mlkem for 1024.
    Vectors whose input length cannot be passed to the fixed-size ABI are counted as skipped (printed), never as pass."""
    EK, DK, CT = {512: (800, 1632, 768), 768: (1184, 2400, 1088)}[k]
    t = T(f"mlkem{k}_wycheproof"); skip = collections.Counter()
    ld = lambda n: [(g, x) for g in json.load(open(os.path.join(WPV, f"mlkem_{k}_{n}.json")))["testGroups"] for x in g["tests"]]
    rows = []
    for g, x in ld("test"):
        if len(x["seed"]) != 128: skip["seed length != 64 bytes"] += 1; continue
        if len(x["c"]) != 2 * CT: skip[f"ciphertext length != {CT} bytes"] += 1; continue
        rows.append(("dec", x, [f"KG {k} {x['seed']}"], None))
    for g, x in ld("keygen_seed_test"):
        if len(x["seed"]) != 128: skip["seed length != 64 bytes"] += 1; continue
        rows.append(("kg", x, [f"KG {k} {x['seed']}"], None))
    for g, x in ld("encaps_test"):
        if len(x["ek"]) != 2 * EK: skip[f"ek length != {EK} bytes"] += 1; continue
        if len(x["m"]) != 64: skip["m length != 32 bytes"] += 1; continue
        rows.append(("enc", x, [f"KP {k} {x['ek']}", f"KE {k} {x['ek']} {x['m']}"], None))
    for g, x in ld("semi_expanded_decaps_test"):
        if len(x["dk"]) != 2 * DK: skip[f"dk length != {DK} bytes"] += 1; continue
        if len(x["c"]) != 2 * CT: skip[f"ciphertext length != {CT} bytes"] += 1; continue
        rows.append(("semi", x, [f"KS {k} {x['dk']}", f"KD {k} {x['c']} {x['dk']}"], None))
    out = iter(batch([q for r in rows for q in r[2]]))
    dec_req, dec_rows = [], []
    for kind, x, q, _ in rows:
        o = [next(out) for _ in q]; tc = f"{kind}/{x['tcId']} {x['result']} {x.get('flags', [])}"
        if kind == "dec":                 # seed -> (ek, dk), then decaps(c) with that dk
            p = o[0].split(); okg = len(p) == 3 and p[0] == "0" and (not x.get("ek") or p[1] == x["ek"].lower())
            dec_rows.append((x, okg, tc)); dec_req.append(f"KD {k} {x['c']} {p[2] if len(p) == 3 else '00'}")
        elif kind == "kg":
            want = f"0 {x['ek'].lower()} {x['dk'].lower()}"
            t.ok((o[0] == want) == (x["result"] != "invalid"), tc)
        elif kind == "enc":
            if x["result"] == "valid": t.ok(o[0] == "0" and o[1] == f"0 {x['c'].lower()} {x['K'].lower()}", f"{tc} check_pk={o[0]}")
            elif x["result"] == "invalid": t.ok(o[0] != "0" and not o[1].startswith("0 "), f"{tc} check_pk={o[0]} enc={o[1][:4]}")
            else: t.ok(True, tc)
        else:
            if x["result"] == "valid": t.ok(o[0] == "0" and o[1] == f"0 {x['K'].lower()}", f"{tc} check_sk={o[0]}")
            elif x["result"] == "invalid": t.ok(o[0] != "0" and not o[1].startswith("0 "), f"{tc} check_sk={o[0]} dec={o[1][:4]}")
            else: t.ok(True, tc)
    for (x, okg, tc), o in zip(dec_rows, batch(dec_req)):
        if x["result"] == "valid": t.ok(okg and o == f"0 {x['K'].lower()}", f"{tc} keygen_ok={okg}")
        elif x["result"] == "invalid": t.ok(not o.startswith("0 "), f"{tc} dec={o[:4]}")
        else: t.ok(True, tc)
    if skip: print(f"INFO mlkem{k}_wycheproof skipped (fixed-size ABI, not counted as pass): " + ", ".join(f"{r}={n}" for r, n in sorted(skip.items())))
    if t.p + t.f == 0: t.ok(False, "no Wycheproof vectors executed")
    t.done()

test(lambda: mlkem_wycheproof(768), "mlkem768_wycheproof")
test(lambda: mlkem_wycheproof(512), "mlkem512_wycheproof")


def main():
    print(f"hosted differential suite: N={N} N_PQ={NPQ} N_KEM={NKEM} seed={SEED} harness={A.harness}", flush=True)
    only = [o for o in A.only.split(",") if o]
    for name, f in TESTS:
        if only and not any(o in name for o in only): continue
        if A.list: print(name); continue
        try: f()
        except Exception as e:   # a harness crash or a vector parse error counts as a failure, never as a silent skip
            print(f"FAIL {name} exception {type(e).__name__}: {str(e)[:300]}")
            print(f"RESULT {name}_exception pass=0 fail=1", flush=True); RESULTS.append((name, 0, 1))
    if A.list: return 0
    p, f = sum(r[1] for r in RESULTS), sum(r[2] for r in RESULTS)
    print(f"SUMMARY tests={len(RESULTS)} pass={p} fail={f}")
    return 1 if f or not RESULTS else 0


if __name__ == "__main__":
    sys.exit(main())
