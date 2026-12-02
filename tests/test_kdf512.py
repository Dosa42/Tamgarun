#!/usr/bin/env python3
"""Differential + official-vector tests for src/kdf512.uagl.
usage: test_kdf512.py <kdf512_test binary> [runner]
  1. HMAC-SHA512 vs Python hmac (key 0..300 incl. 128/129, msg 0..1000 sample) + RFC 4231 TC1-7 (parsed from the RFC text)
     + streaming hmac512_* == one-shot (random split points) + state wiped after final
  2. HKDF-SHA512 vs an independent RFC 5869 implementation here AND cryptography's HKDF(SHA512)
  3. HMAC_DRBG SHA-512 vs NIST CAVP HMAC_DRBG.rsp [SHA-512] (no_reseed + pr_false), vs an independent
     SP 800-90A §10.1.2 model here (random op sequences), and boundary/error paths."""
import hashlib, hmac, os, random, re, subprocess, sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.kdf.hkdf import HKDF

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = sys.argv[1]
RUN = sys.argv[2].split() if len(sys.argv) > 2 and sys.argv[2] not in ("", "env") else []
rng = random.Random(0x5EED512)
def hx(b): return b.hex() if b else "-"
def run_batch(lines):
    p = subprocess.run(RUN + [BIN], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
    out = p.stdout.splitlines()
    assert len(out) == len(lines), (len(out), len(lines), p.stderr[-500:])
    return out
fails = 0
def check(ok, what):
    global fails
    if not ok:
        fails += 1
        if fails < 20: print("  FAIL", what)

# ---------------- 1. HMAC-SHA512 ----------------
cases = []
klens = list(range(0, 301))
for kl in klens:
    for ml in ([0, 1, 111, 112, 127, 128, 129, 239, 240, 255, 256, 1000] if kl in (0, 1, 64, 127, 128, 129, 300) else [rng.randrange(0, 1001)]):
        cases.append((os.urandom(kl), os.urandom(ml)))
for ml in range(0, 1001, 7):
    cases.append((os.urandom(rng.choice([16, 64, 128, 129, 200])), os.urandom(ml)))
out = run_batch([f"H {hx(k)} {hx(m)}" for k, m in cases])
for (k, m), o in zip(cases, out):
    check(o == hmac.new(k, m, hashlib.sha512).hexdigest(), f"hmac klen={len(k)} mlen={len(m)}")
print(f"hmac-sha512 vs python hmac: {len(cases)} cases (key 0..300, msg 0..1000)")

# RFC 4231: parse Key / Data / HMAC-SHA-512 of Test Cases 1..7 from the RFC text itself
# (the RFC text omits "=" on Test Case 3's Key line, hence "=?")
txt = open(os.path.join(HERE, "vectors/rfc4231/rfc4231.txt"), encoding="ascii").read()
tcs = []
for sec in re.split(r"\n4\.\d+\.  Test Case ", txt)[1:8]:
    f, cur = {}, None
    for line in sec.splitlines():
        m = re.match(r"^\s{3}(Key|Data|HMAC-SHA-\d+)\s*=?\s+([0-9a-f]+)", line)
        if m:
            cur = m.group(1); f[cur] = m.group(2); continue
        m = re.match(r"^\s{18}([0-9a-f]+)\b", line)
        if m and cur: f[cur] += m.group(1); continue
        if not line.strip() or not line.startswith(" "): cur = None
    tcs.append((bytes.fromhex(f["Key"]), bytes.fromhex(f["Data"]), f["HMAC-SHA-512"]))
assert [len(k) for k, _, _ in tcs] == [20, 4, 20, 25, 20, 131, 131], [len(k) for k, _, _ in tcs]
assert [len(d) for _, d, _ in tcs] == [8, 28, 50, 50, 20, 54, 152], [len(d) for _, d, _ in tcs]
out = run_batch([f"H {hx(k)} {hx(d)}" for k, d, _ in tcs])
for i, ((k, d, exp), o) in enumerate(zip(tcs, out), 1):
    check(o.startswith(exp) and (len(exp) == 128 or i == 5), f"RFC 4231 TC{i}")   # TC5 is truncated to 128 bits
print(f"RFC 4231 HMAC-SHA-512 test cases 1-7: {len(tcs)} checked (TC5 truncated-128 compare)")

st = []
for _ in range(300):
    k = os.urandom(rng.choice([0, 5, 64, 128, 129, 300])); m = os.urandom(rng.randrange(0, 2000))
    a = rng.randrange(0, len(m) + 1); b = rng.randrange(a, len(m) + 1); st.append((k, m, a, b))
out = run_batch([f"S {hx(k)} {hx(m)} {a} {b}" for k, m, a, b in st])
for (k, m, a, b), o in zip(st, out):
    check(o == hmac.new(k, m, hashlib.sha512).hexdigest() + " 1", f"stream klen={len(k)} split={a},{b}")
print(f"streaming hmac512_init/update/final == one-shot, state zeroed after final: {len(st)} cases")

# ---------------- 2. HKDF-SHA512 ----------------
def hkdf_ref(L, salt, ikm, info):           # RFC 5869, written from the RFC text
    prk = hmac.new(salt if salt else b"\0" * 64, ikm, hashlib.sha512).digest()
    t, okm, i = b"", b"", 1
    while len(okm) < L:
        t = hmac.new(prk, t + info + bytes([i]), hashlib.sha512).digest(); okm += t; i += 1
    return okm[:L]
lens = [0, 1, 2, 31, 32, 63, 64, 65, 127, 128, 129, 1000, 8160, 16319, 16320, 16321, 20000] + [rng.randrange(0, 16321) for _ in range(40)]
kc = []
for L in lens:
    for _ in range(2):
        kc.append((L, os.urandom(rng.choice([0, 1, 32, 64, 128, 129, 200])), os.urandom(rng.choice([0, 1, 22, 64, 300])),
                   os.urandom(rng.choice([0, 1, 10, 200]))))
out = run_batch([f"K {L} {hx(s)} {hx(i)} {hx(f)}" for L, s, i, f in kc])
nok = 0
for (L, s, i, f), o in zip(kc, out):
    if L > 16320:
        check(o == "-1 untouched", f"hkdf L={L} must be -1 and write nothing (got {o[:20]})"); continue
    r, h = o.split(" ")
    got = bytes.fromhex(h) if h != "-" else b""
    ref = hkdf_ref(L, s, i, f)
    check(r == "0" and got == ref, f"hkdf L={L} slen={len(s)} vs independent ref")
    lib = HKDF(algorithm=hashes.SHA512(), length=L, salt=s if s else None, info=f).derive(i)
    check(got == lib, f"hkdf L={L} vs cryptography HKDF")
    nok += 1
print(f"hkdf-sha512: {len(kc)} cases vs independent RFC 5869 ref; {nok} also vs cryptography HKDF(SHA512) "
      f"(incl. L=0); L in {{16321, 20000}} -> -1 with okm untouched")

# ---------------- 3. HMAC_DRBG SHA-512 ----------------
class Drbg:   # SP 800-90A Rev.1 §10.1.2, written from the standard
    def __init__(s, e, n, p): s.K = b"\0" * 64; s.V = b"\1" * 64; s.upd(e + n + p); s.rc = 1
    def H(s, k, m): return hmac.new(k, m, hashlib.sha512).digest()
    def upd(s, d):
        s.K = s.H(s.K, s.V + b"\0" + d); s.V = s.H(s.K, s.V)
        if d: s.K = s.H(s.K, s.V + b"\1" + d); s.V = s.H(s.K, s.V)
    def reseed(s, e, a): s.upd(e + a); s.rc = 1
    def gen(s, n, a):
        if a: s.upd(a)
        t = b""
        while len(t) < n: s.V = s.H(s.K, s.V); t += s.V
        s.upd(a); s.rc += 1; return t[:n]

def parse_rsp(path):
    vs, cur = [], None
    for line in open(path):
        line = line.strip()
        if line.startswith("COUNT"): cur = {"AdditionalInput": []}; vs.append(cur); continue
        if cur is None or "=" not in line or line.startswith("["): continue
        k, v = [x.strip() for x in line.split("=", 1)]
        if k == "AdditionalInput": cur[k].append(bytes.fromhex(v))
        else: cur[k] = bytes.fromhex(v)
    return vs
total = 0
for fn, reseed in (("HMAC_DRBG_no_reseed_SHA512.rsp", False), ("HMAC_DRBG_pr_false_SHA512.rsp", True)):
    vs = parse_rsp(os.path.join(HERE, "vectors/cavp_drbg", fn))
    lines = []
    for v in vs:
        n = len(v["ReturnedBits"]); a1, a2 = v["AdditionalInput"]
        ops = ([f"r:{hx(v['EntropyInputReseed'])}:{hx(v['AdditionalInputReseed'])}"] if reseed else []) + [f"g:{n}:{hx(a1)}", f"g:{n}:{hx(a2)}"]
        lines.append(f"P {hx(v['EntropyInput'])} {hx(v['Nonce'])} {hx(v['PersonalizationString'])} " + " ".join(ops))
    out = run_batch(lines)
    good = 0
    for v, o in zip(vs, out):
        parts = o.split(" "); last = parts[-1]
        ok = all(p.split(":")[0] == "0" for p in parts) and last == "0:" + v["ReturnedBits"].hex()
        # cross-check the Python model against NIST too (guards the model used in the random tests below)
        d = Drbg(v["EntropyInput"], v["Nonce"], v["PersonalizationString"])
        if reseed: d.reseed(v["EntropyInputReseed"], v["AdditionalInputReseed"])
        d.gen(len(v["ReturnedBits"]), v["AdditionalInput"][0])
        ok_model = d.gen(len(v["ReturnedBits"]), v["AdditionalInput"][1]) == v["ReturnedBits"]
        check(ok and ok_model, f"CAVP {fn} vector (uagl={ok} model={ok_model})"); good += ok and ok_model
    total += len(vs)
    print(f"CAVP {fn}: {good}/{len(vs)} vectors match ReturnedBits")

rc_lines, models = [], []
for _ in range(60):
    e = os.urandom(rng.choice([32, 33, 48, 64, 200])); n = os.urandom(rng.choice([0, 16, 32])); p = os.urandom(rng.choice([0, 1, 32, 300]))
    d = Drbg(e, n, p); ops, exp = [], ["0"]
    for _ in range(rng.randrange(1, 6)):
        if rng.random() < 0.25:
            re_, a = os.urandom(rng.choice([32, 64])), os.urandom(rng.choice([0, 7, 64]))
            ops.append(f"r:{hx(re_)}:{hx(a)}"); d.reseed(re_, a); exp.append("0")
        else:
            L = rng.choice([0, 1, 63, 64, 65, 256, 1000, rng.randrange(0, 4096)]); a = os.urandom(rng.choice([0, 1, 32, 129]))
            ops.append(f"g:{L}:{hx(a)}"); exp.append("0:" + hx(d.gen(L, a)))   # gen() also for L=0: state advances
    rc_lines.append(f"P {hx(e)} {hx(n)} {hx(p)} " + " ".join(ops)); models.append(" ".join(exp))
e = os.urandom(32); d = Drbg(e, b"", b"")
rc_lines.append(f"P {hx(e)} - - g:65536:-"); models.append("0 0:" + d.gen(65536, b"").hex())
out = run_batch(rc_lines)
for li, o, m in zip(rc_lines, out, models):
    if o != m and fails < 2: print("   DBG", li[:300], "\n   GOT", [x[:20] for x in o.split()], "\n   EXP", [x[:20] for x in m.split()])
    check(o == m, "random DRBG sequence vs SP 800-90A model")
print(f"hmac-drbg random sequences vs independent SP 800-90A model: {len(rc_lines)} (incl. one 65536-byte request)")

o = run_batch(["E"])[0]
exp = "-1 0 0 -1 -1 0 -1 0 1 0 1 -1 1 -1 0 0 1 -1 -1 -1 -1 1 0 1"
check(o == exp, f"error paths: got '{o}' want '{exp}'")
print("boundary/error paths (entropy<32, request>65536, request 2^63, reseed_counter==2^48 ok / >2^48 refused,"
      " wipe zeroes state, wiped refuses, hkdf L>16320 writes nothing):", "ok" if o == exp else "MISMATCH")

print(f"kdf512: {'PASS' if fails == 0 else 'FAIL'} ({fails} failures; CAVP vectors checked: {total})")
sys.exit(1 if fails else 0)
