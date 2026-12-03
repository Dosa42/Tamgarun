#!/usr/bin/env python3
"""Project Wycheproof + C2SP/CCTV edge-case vectors against the TAMGARUN UAGL exports.

The object under test is the aarch64 harness given with --harness (tests/wycheproof/wp_harness.c linked only
against build/tamgarun/all.o). This script only parses vector files, drives the harness over its stdin/stdout
line protocol (see the header of wp_harness.c) and compares answers. It links nothing and computes no
cryptographic result itself, apart from the CCTV accumulated-vector RNG and running hash, which are
SHAKE-128 from Python's hashlib exactly as CCTV/ML-KEM/README.md defines them (the device output is hashed;
the reference digest is described at CCTV_ACC below).

Each vector's `result` field is respected:
  valid      -> the operation must succeed and match the expected output
  invalid    -> the operation must be rejected (rc != 0, or a mismatching MAC/okm where no rc exists)
  acceptable -> either outcome passes; the split accepted/rejected is printed on an INFO line
A vector whose input cannot be expressed through the fixed-size UAGL ABI (e.g. AES-128 key, 8-byte IV,
63-byte Ed25519 signature, 3167-byte ML-KEM dk) is SKIPPED with the reason printed; it is never counted as pass.

Output, one line per primitive/source:
  RESULT wycheproof-<prim> pass=<n> fail=<n> skipped=<n> (<reasons>)
  RESULT cctv-mlkem1024-<set> pass=<n> fail=<n> skipped=<n> (<reasons>)
Exit status 0 iff fail == 0 everywhere and the harness answered every request.
"""
import argparse, collections, gzip, hashlib, json, os, shlex, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
VEC = os.path.join(HERE, "vectors")
CCTV = os.path.join(VEC, "cctv")
# Published CCTV digests (ML-KEM/README.md). They target FIPS 203 ipd: kyber-py 1.2.0 with K-PKE.KeyGen patched
# to G(d) (no domain byte k) reproduces 47ac888f... at n=10000; unpatched (final FIPS 203) it gives e3bf82b0...
CCTV_ACC_IPD = {10000: "47ac888fe61544efc0518f46094b4f8a600965fc89822acb06dc7169d24f3543",
                1000000: "7ccc6d803739d3db3c5ce39c7130f459db32a199c6605e3be210e5a89d4c4b95"}
# Final FIPS 203 reference for the same CCTV procedure, computed on the build host by the independent oracle
# kyber-py 1.2.0 (tests/wycheproof/oracle_harness.py lane, 2026-12-02). Oracle-derived, not a published value.
CCTV_ACC = {10000: "e3bf82b013307b2e9d47dde791ff6dfc82e694e6382404abdb948b908b75bad5"}
ZERO32 = "00" * 32


def h(b):
    return b if b else "-"


class Harness:
    def __init__(self, cmd):
        self.cmd = cmd
        self.p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        self.n = 0

    def ask(self, *fields):
        self.p.stdin.write(" ".join(str(f) for f in fields) + "\n")
        self.p.stdin.flush()
        line = self.p.stdout.readline()
        if not line:
            raise RuntimeError("harness closed the pipe after %d requests (last op %s)" % (self.n, fields[0]))
        self.n += 1
        out = line.split()
        if out and out[0] == "ERR":
            raise RuntimeError("harness: %s for op %s" % (line.strip(), fields[0]))
        return [("" if x == "-" else x) for x in out]

    def close(self):
        try:
            self.p.stdin.close()
            self.p.wait(timeout=30)
        except Exception:
            self.p.kill()


class Tally:
    def __init__(self, name):
        self.name, self.ok, self.bad, self.t0 = name, 0, 0, time.time()
        self.skip = collections.Counter()
        self.acc = collections.Counter()
        self.fails = []
        self.info = []

    def check(self, cond, tc, detail=""):
        if cond:
            self.ok += 1
        else:
            self.bad += 1
            self.fails.append("FAIL %s tcId=%s %s" % (self.name, tc, detail))

    def skipped(self, reason):
        self.skip[reason] += 1

    def outcome(self, result, accepted, tc, flags, detail=""):
        """result field semantics for operations that have an accept/reject outcome."""
        if result == "valid":
            self.check(accepted, tc, "valid vector rejected/mismatch %s %s" % (flags, detail))
        elif result == "invalid":
            self.check(not accepted, tc, "invalid vector accepted %s %s" % (flags, detail))
        else:  # acceptable
            self.ok += 1
            self.acc["accepted" if accepted else "rejected"] += 1

    def report(self):
        for f in self.fails[:40]:
            print(f)
        if len(self.fails) > 40:
            print("FAIL %s ... %d more" % (self.name, len(self.fails) - 40))
        for i in self.info:
            print("INFO %s %s" % (self.name, i))
        if self.acc:
            print("INFO %s acceptable vectors: %s" % (self.name, ", ".join("%s=%d" % kv for kv in sorted(self.acc.items()))))
        why = "; ".join("%d %s" % (n, r) for r, n in self.skip.most_common()) or "none skipped"
        print("RESULT %s pass=%d fail=%d skipped=%d (%s) [%.1fs]" % (
            self.name, self.ok, self.bad, sum(self.skip.values()), why, time.time() - self.t0))
        sys.stdout.flush()
        return self.bad


def load(name):
    with open(os.path.join(VEC, name)) as f:
        return json.load(f)


def tests(d):
    for g in d["testGroups"]:
        for t in g["tests"]:
            yield g, t


# ---------------------------------------------------------------- Wycheproof
def wp_aesgcm(H):
    T = Tally("wycheproof-aesgcm")
    for g, t in tests(load("aes_gcm_test.json")):
        if g["keySize"] != 256:
            T.skipped("key size not supported: AES-%d (TAMGARUN exports AES-256-GCM only)" % g["keySize"]); continue
        if g["ivSize"] != 96:
            T.skipped("IV length != 96 bits not supported: aes256_gcm_*_aad take a fixed 12-byte IV"); continue
        if g["tagSize"] != 128:
            T.skipped("tag length != 128 bits not supported"); continue
        tc, fl = t["tcId"], t.get("flags", [])
        rc, pt = H.ask("GCMD", t["key"], t["iv"], h(t["aad"]), h(t["ct"]), t["tag"])
        dec_ok = int(rc) == 0 and pt == t["msg"]
        if t["result"] == "valid":
            erc, ct, tag = H.ask("GCME", t["key"], t["iv"], h(t["aad"]), h(t["msg"]))
            T.check(int(erc) == 0 and ct == t["ct"] and tag == t["tag"] and dec_ok, tc,
                    "%s enc_rc=%s ct_ok=%s tag_ok=%s dec_rc=%s pt_ok=%s" % (fl, erc, ct == t["ct"], tag == t["tag"], rc, pt == t["msg"]))
        else:
            T.outcome(t["result"], int(rc) == 0, tc, fl, "dec_rc=%s" % rc)
    return T.report()


def wp_x25519(H):
    T = Tally("wycheproof-x25519")
    for g, t in tests(load("x25519_test.json")):
        if g.get("curve") != "curve25519":
            T.skipped("curve %s" % g.get("curve")); continue
        if len(t["private"]) != 64 or len(t["public"]) != 64:
            T.skipped("key length != 32 bytes (fixed-size x25519 ABI)"); continue
        out, = H.ask("X25519", t["private"], t["public"])
        match = out == t["shared"]
        if t["result"] == "acceptable":
            # x25519() has no reject channel (void, RFC 7748 function); acceptable vectors therefore must match.
            T.acc["matched-rfc7748-output" if match else "diverged"] += 1
            T.check(match, t["tcId"], "%s acceptable vector: output differs from RFC 7748 result" % t.get("flags", []))
        else:
            T.outcome(t["result"], match, t["tcId"], t.get("flags", []), "got=%s" % out[:16])
    return T.report()


def wp_ed25519(H):
    T = Tally("wycheproof-ed25519")
    for g, t in tests(load("ed25519_test.json")):
        pk = g["publicKey"]["pk"]
        if len(pk) != 64:
            T.skipped("public key length != 32 bytes (fixed-size ed25519_verify ABI)"); continue
        if len(t["sig"]) != 128:
            T.skipped("signature length != 64 bytes (fixed-size ed25519_verify ABI)"); continue
        rc, = H.ask("EDV", pk, t["sig"], h(t["msg"]))
        T.outcome(t["result"], int(rc) == 0, t["tcId"], t.get("flags", []), "rc=%s" % rc)
    return T.report()


def wp_hmac(H):
    T = Tally("wycheproof-hmacsha256")
    for g, t in tests(load("hmac_sha256_test.json")):
        n = g["tagSize"] // 8
        if n > 32 or g["tagSize"] % 8:
            T.skipped("tag size %d bits" % g["tagSize"]); continue
        tag, = H.ask("HMAC", h(t["key"]), h(t["msg"]))
        T.outcome(t["result"], tag[:2 * n] == t["tag"], t["tcId"], t.get("flags", []), "tagSize=%d" % g["tagSize"])
    return T.report()


def wp_hkdf(H):
    T = Tally("wycheproof-hkdfsha256")
    for g, t in tests(load("hkdf_sha256_test.json")):
        rc, okm = H.ask("HKDF", h(t["ikm"]), h(t["salt"]), h(t["info"]), t["size"])
        ok = int(rc) == 0 and okm == t["okm"]
        if t["result"] == "invalid":
            T.check(int(rc) != 0, t["tcId"], "%s size=%d accepted (rc=%s)" % (t.get("flags", []), t["size"], rc))
        else:
            T.outcome(t["result"], ok, t["tcId"], t.get("flags", []), "size=%d rc=%s" % (t["size"], rc))
    return T.report()


ABI_SEED = "seed length != 64 bytes (mlkem1024_keypair_derand takes fixed d||z)"
ABI_CT = "ciphertext length != 1568 bytes (fixed-size mlkem1024_dec ABI)"
ABI_DK = "decapsulation key length != 3168 bytes (fixed-size mlkem1024_dec ABI)"
ABI_EK = "encapsulation key length != 1568 bytes (fixed-size mlkem1024_enc_derand ABI)"


def wp_mlkem(H):
    T = Tally("wycheproof-mlkem1024")
    sub = collections.Counter()
    # mlkem_1024_test.json: seed -> keypair; decaps(c) -> K
    for g, t in tests(load("mlkem_1024_test.json")):
        tc = "decaps/%d" % t["tcId"]
        if len(t["seed"]) != 128:
            T.skipped(ABI_SEED); continue
        if len(t["c"]) != 3136:
            T.skipped(ABI_CT); continue
        rc, ek, dk = H.ask("KEMKG", t["seed"])
        drc, K = H.ask("KEMDEC", dk, t["c"])
        if t["result"] == "valid":
            T.check(int(rc) == 0 and (not t.get("ek") or ek == t["ek"]) and int(drc) == 0 and K == t["K"], tc,
                    "%s kg_rc=%s ek_ok=%s dec_rc=%s K_ok=%s" % (t.get("flags", []), rc, ek == t.get("ek"), drc, K == t["K"]))
        else:
            T.outcome(t["result"], int(drc) == 0, tc, t.get("flags", []), "dec_rc=%s" % drc)
        sub["mlkem_1024_test"] += 1
    # keygen from seed
    for g, t in tests(load("mlkem_1024_keygen_seed_test.json")):
        if len(t["seed"]) != 128:
            T.skipped(ABI_SEED); continue
        rc, ek, dk = H.ask("KEMKG", t["seed"])
        T.outcome(t["result"], int(rc) == 0 and ek == t["ek"] and dk == t["dk"], "keygen/%d" % t["tcId"], t.get("flags", []))
        sub["mlkem_1024_keygen_seed_test"] += 1
    # encaps (incl. ModulusOverflow keys)
    for g, t in tests(load("mlkem_1024_encaps_test.json")):
        tc = "encaps/%d" % t["tcId"]
        if len(t["ek"]) != 3136:
            T.skipped(ABI_EK); continue
        if len(t["m"]) != 64:
            T.skipped("m length != 32 bytes (fixed-size mlkem1024_enc_derand ABI)"); continue
        crc, = H.ask("KEMCPK", t["ek"])
        erc, c, K = H.ask("KEMENC", t["ek"], t["m"])
        if t["result"] == "valid":
            T.check(int(crc) == 0 and int(erc) == 0 and c == t["c"] and K == t["K"], tc,
                    "%s check_pk=%s enc_rc=%s c_ok=%s K_ok=%s" % (t.get("flags", []), crc, erc, c == t["c"], K == t["K"]))
        elif t["result"] == "invalid":
            # FIPS 203 sec. 7.2 input check: both mlkem1024_check_pk and mlkem1024_enc_derand must reject
            T.check(int(crc) != 0 and int(erc) != 0, tc, "%s check_pk=%s enc_rc=%s" % (t.get("flags", []), crc, erc))
        else:
            T.outcome(t["result"], int(erc) == 0, tc, t.get("flags", []))
        sub["mlkem_1024_encaps_test"] += 1
    # decaps with expanded dk (incl. corrupted H(ek) / embedded ek)
    for g, t in tests(load("mlkem_1024_semi_expanded_decaps_test.json")):
        tc = "semiexp/%d" % t["tcId"]
        if len(t["dk"]) != 6336:
            T.skipped(ABI_DK); continue
        if len(t["c"]) != 3136:
            T.skipped(ABI_CT); continue
        srs, = H.ask("KEMCSK", t["dk"])
        drc, K = H.ask("KEMDEC", t["dk"], t["c"])
        if t["result"] == "valid":
            T.check(int(srs) == 0 and int(drc) == 0 and K == t["K"], tc, "%s check_sk=%s dec_rc=%s K_ok=%s" % (t.get("flags", []), srs, drc, K == t["K"]))
        elif t["result"] == "invalid":
            # FIPS 203 sec. 7.3 input check (hash check): check_sk and dec must both reject
            T.check(int(srs) != 0 and int(drc) != 0, tc, "%s check_sk=%s dec_rc=%s" % (t.get("flags", []), srs, drc))
        else:
            T.outcome(t["result"], int(drc) == 0, tc, t.get("flags", []))
        sub["mlkem_1024_semi_expanded_decaps_test"] += 1
    T.info.append("executed per file: " + ", ".join("%s=%d" % kv for kv in sorted(sub.items())))
    return T.report()


def wp_mldsa(H):
    T = Tally("wycheproof-mldsa87")
    sub = collections.Counter()

    def sign_case(sk, pk, t, tc):
        rnd = t.get("rnd", ZERO32)
        fl = t.get("flags", [])
        if "msg" in t:
            rc, sig = H.ask("DSAS", sk, h(t["msg"]), h(t.get("ctx", "")), rnd)
        else:  # Internal: mu given, Sign_internal on external mu
            rc, sig = H.ask("DSASMU", sk, t["mu"], rnd)
        if t["result"] == "valid":
            ok = int(rc) == 0 and sig == t["sig"]
            extra = ""
            if ok and "msg" in t and t.get("mu"):
                mrc, msig = H.ask("DSASMU", sk, t["mu"], rnd)       # same signature through the external-mu entry
                ok = int(mrc) == 0 and msig == t["sig"]; extra += " mu_path_ok=%s" % ok
            if ok and "msg" in t:
                vrc, = H.ask("DSAV", pk, sig, h(t["msg"]), h(t.get("ctx", "")))
                ok = int(vrc) == 0; extra += " verify_rc=%s" % vrc
            T.check(ok, tc, "%s rc=%s sig_ok=%s%s" % (fl, rc, sig == t["sig"], extra))
        elif t["result"] == "invalid":
            T.check(int(rc) != 0, tc, "%s %s: sign returned rc=%s" % (fl, t.get("comment", ""), rc))
        else:
            T.outcome(t["result"], int(rc) == 0, tc, fl)

    for g, t in tests(load("mldsa_87_sign_seed_test.json")):
        tc = "sign_seed/%d" % t["tcId"]
        if len(g["privateSeed"]) != 64:
            T.skipped("private seed length != 32 bytes (fixed-size crypto_sign_keypair ABI)"); continue
        pk, sk = H.ask("DSAKG", g["privateSeed"])
        if pk != g["publicKey"]:
            T.check(False, tc, "keypair from privateSeed: public key mismatch"); continue
        sign_case(sk, pk, t, tc); sub["mldsa_87_sign_seed_test"] += 1
    for g, t in tests(load("mldsa_87_sign_noseed_test.json")):
        tc = "sign_noseed/%d" % t["tcId"]
        if len(g["privateKey"]) != 9792:
            T.skipped("private key length != 4896 bytes (fixed-size mldsa87_sign_* ABI)"); continue
        sign_case(g["privateKey"], g["publicKey"], t, tc); sub["mldsa_87_sign_noseed_test"] += 1
    for g, t in tests(load("mldsa_87_verify_test.json")):
        tc = "verify/%d" % t["tcId"]
        if len(g["publicKey"]) != 5184:
            T.skipped("public key length != 2592 bytes (fixed-size mldsa87_verify_* ABI)"); continue
        rc, = H.ask("DSAV", g["publicKey"], h(t["sig"]), h(t["msg"]), h(t.get("ctx", "")))
        T.outcome(t["result"], int(rc) == 0, tc, t.get("flags", []), "rc=%s" % rc)
        sub["mldsa_87_verify_test"] += 1
    T.info.append("executed per file: " + ", ".join("%s=%d" % kv for kv in sorted(sub.items())))
    return T.report()


# ---------------------------------------------------------------- C2SP/CCTV ML-KEM-1024
def kv_blocks(path):
    """'name = hex' lines; blank line separates vectors; first occurrence of a name wins inside a block."""
    blocks, cur = [], {}
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line:
            if cur: blocks.append(cur); cur = {}
            continue
        k, _, v = line.partition(" = ")
        cur.setdefault(k.strip(), v.strip())
    if cur: blocks.append(cur)
    return blocks


def cctv_strcmp(H):
    T = Tally("cctv-mlkem1024-strcmp")
    for i, b in enumerate(kv_blocks(os.path.join(CCTV, "strcmp_ML-KEM-1024.txt"))):
        rc, K = H.ask("KEMDEC", b["dk"], b["c"])
        T.check(int(rc) == 0 and K == b["K"], i, "dec_rc=%s K_ok=%s" % (rc, K == b["K"]))
    return T.report()


def cctv_kat(H, name, fname):
    """CCTV intermediate / unluckysample. These files were generated for FIPS 203 ipd: K-PKE.KeyGen uses
    G(d) without the final-standard domain byte k (checked: rho in the intermediate file == SHA3-512(d)[:32]).
    Key generation from (d, z) therefore cannot reproduce ek/dk under final FIPS 203 and is skipped with that
    reason. Encaps(ek, m) and Decaps(dk, c) are unchanged between ipd and final, and Encaps re-expands A from
    the rho inside ek, so the unlucky SampleNTT path (> 575 XOF bytes) is still exercised through Encaps."""
    T = Tally(name)
    for i, b in enumerate(kv_blocks(os.path.join(CCTV, fname))):
        rho_ipd = hashlib.sha3_512(bytes.fromhex(b["d"])).hexdigest()[:64]
        if b.get("\u03c1", rho_ipd) == rho_ipd or b["ek"][-64:] == rho_ipd:
            T.skipped("keygen KAT targets FIPS 203 ipd (G(d) without domain byte k); final FIPS 203 derives a different key")
        else:
            rc, ek, dk = H.ask("KEMKG", b["d"] + b["z"])
            T.check(int(rc) == 0 and ek == b["ek"] and dk == b["dk"], "%d/keygen" % i, "kg_rc=%s ek_ok=%s dk_ok=%s" % (rc, ek == b["ek"], dk == b["dk"]))
        crc, = H.ask("KEMCPK", b["ek"])
        erc, c, K = H.ask("KEMENC", b["ek"], b["m"])
        T.check(int(crc) == 0 and int(erc) == 0 and c == b["c"] and K == b["K"], "%d/encaps" % i,
                "check_pk=%s enc_rc=%s c_ok=%s K_ok=%s" % (crc, erc, c == b["c"], K == b["K"]))
        drc, K2 = H.ask("KEMDEC", b["dk"], b["c"])
        T.check(int(drc) == 0 and K2 == b["K"], "%d/decaps" % i, "dec_rc=%s K_ok=%s" % (drc, K2 == b["K"]))
    return T.report()


def cctv_modulus(H):
    T = Tally("cctv-mlkem1024-modulus")
    with gzip.open(os.path.join(CCTV, "modulus_ML-KEM-1024.txt.gz"), "rt") as f:
        for i, line in enumerate(f):
            ek = line.strip()
            if not ek:
                continue
            if len(ek) != 3136:
                T.skipped(ABI_EK); continue
            crc, = H.ask("KEMCPK", ek)
            erc, c, K = H.ask("KEMENC", ek, ZERO32)
            T.check(int(crc) != 0 and int(erc) != 0 and c.strip("0") == "" and K.strip("0") == "", i,
                    "invalid ek accepted: check_pk=%s enc_rc=%s (outputs zeroed=%s)" % (crc, erc, c.strip("0") == "" and K.strip("0") == ""))
    return T.report()


def cctv_accumulated(H, n):
    T = Tally("cctv-mlkem1024-accumulated")
    if n == 0:
        T.skipped("accumulated run disabled (--kem-acc 0)")
        return T.report()
    if n not in CCTV_ACC:
        T.skipped("no final-FIPS 203 reference digest for n=%d (available: 10000)" % n)
        return T.report()
    per = 32 + 32 + 32 + 1568
    rng = hashlib.shake_128(b"").digest(per * n)   # CCTV deterministic RNG: SHAKE-128 with empty input
    acc = hashlib.shake_128()
    selfbad = 0
    for i in range(n):
        o = i * per
        d, z, m, ct = rng[o:o + 32], rng[o + 32:o + 64], rng[o + 64:o + 96], rng[o + 96:o + per]
        rc, ek, dk = H.ask("KEMKG", (d + z).hex())
        erc, c, k = H.ask("KEMENC", ek, m.hex())
        drc, k2 = H.ask("KEMDEC", dk, c)
        rrc, kr = H.ask("KEMDEC", dk, ct.hex())
        if int(rc) or int(erc) or int(drc) or int(rrc) or k2 != k:
            selfbad += 1
            if selfbad <= 5:
                T.fails.append("FAIL %s test=%d kg=%s enc=%s dec=%s rej=%s dec_matches_enc=%s" % (T.name, i, rc, erc, drc, rrc, k2 == k))
        for x in (ek, dk, c, k, kr):
            acc.update(bytes.fromhex(x))
    got = acc.hexdigest(32)
    T.info.append("n=%d running SHAKE-128 digest %s; final-FIPS 203 reference (kyber-py oracle) %s; CCTV published digest (FIPS 203 ipd) %s; decaps(correct ct)!=encaps K or rc!=0 in %d tests"
                  % (n, got, CCTV_ACC[n], CCTV_ACC_IPD.get(n, "-"), selfbad))
    T.check(got == CCTV_ACC[n] and selfbad == 0, "acc%d" % n, "digest or self-consistency mismatch")
    return T.report()


# ---------------------------------------------------------------- driver
def check_sums():
    """Verify tests/wycheproof/vectors/SHA256SUMS before any vector is used."""
    bad, n = [], 0
    for line in open(os.path.join(VEC, "SHA256SUMS")):
        digest, name = line.split(None, 1)
        name = name.strip()
        n += 1
        if hashlib.sha256(open(os.path.join(VEC, name), "rb").read()).hexdigest() != digest:
            bad.append(name)
    return n, bad


def cores():
    """Print the CPU set this process runs on and the core type (MIDR part) of each, from /proc/cpuinfo."""
    try:
        aff = sorted(os.sched_getaffinity(0))
    except Exception:
        aff = []
    parts, cur = {}, None
    try:
        for line in open("/proc/cpuinfo"):
            if line.startswith("processor"):
                cur = int(line.split(":")[1])
            elif line.startswith("CPU part") and cur is not None:
                parts[cur] = line.split(":")[1].strip()
    except Exception:
        pass
    name = {"0xd03": "Cortex-A53", "0xd09": "Cortex-A73"}
    return "affinity=%s types=%s" % (aff, ",".join(sorted({name.get(parts.get(c, ""), parts.get(c, "?")) for c in aff})) or "?")


SUITES = {
    "aesgcm": wp_aesgcm, "x25519": wp_x25519, "ed25519": wp_ed25519, "hmac": wp_hmac, "hkdf": wp_hkdf,
    "mlkem": wp_mlkem, "mldsa": wp_mldsa,
    "cctv-strcmp": cctv_strcmp,
    "cctv-unlucky": lambda H: cctv_kat(H, "cctv-mlkem1024-unluckysample", "unluckysample_ML-KEM-1024.txt"),
    "cctv-intermediate": lambda H: cctv_kat(H, "cctv-mlkem1024-intermediate", "intermediate_ML-KEM-1024.txt"),
    "cctv-modulus": cctv_modulus,
}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--harness", required=True, help="command line of the harness, e.g. build/tamgarun/wp_harness")
    ap.add_argument("--only", default="", help="comma list of suites: %s,cctv-acc" % ",".join(SUITES))
    ap.add_argument("--kem-acc", type=int, default=10000, help="CCTV accumulated ML-KEM-1024 tests (10000, or 0 to disable)")
    a = ap.parse_args()
    cmd = shlex.split(a.harness)
    exe = cmd[0] if cmd[0] not in ("python3", sys.executable) else cmd[-1]
    try:
        hs = hashlib.sha256(open(exe, "rb").read()).hexdigest()
    except Exception:
        hs = "?"
    print("WYCHEPROOF harness=%s sha256=%s" % (a.harness, hs))
    print("WYCHEPROOF %s utc=%s" % (cores(), time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
    n, badsum = check_sums()
    print("WYCHEPROOF vectors SHA256SUMS files=%d mismatched=%d %s" % (n, len(badsum), " ".join(badsum)))
    if badsum:
        print("RESULT wycheproof-vectors pass=0 fail=%d skipped=0 (SHA256SUMS mismatch)" % len(badsum))
        sys.exit(1)
    sel = [s for s in a.only.split(",") if s] or list(SUITES) + ["cctv-acc"]
    H = Harness(cmd)
    bad = 0
    try:
        for s in sel:
            if s == "cctv-acc":
                bad += cctv_accumulated(H, a.kem_acc)
            else:
                bad += SUITES[s](H)
    except RuntimeError as e:
        print("RESULT wycheproof-harness pass=0 fail=1 skipped=0 (%s)" % e)
        bad += 1
    finally:
        H.close()
    print("WYCHEPROOF requests=%d total_fail=%d" % (H.n, bad))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
