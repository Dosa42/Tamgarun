"""ML-DSA-87 UAGL vs dilithium-py: legacy crypto_sign/verify (FIPS 204 pure, empty ctx) incl. messages far above
the old 958-byte limit, then every FIPS 204 entry point (internal, pure+ctx, external mu, HashML-DSA SHA-512,
caller-digest HashML-DSA) byte-for-byte against dilithium-py _sign_internal on the M' built here."""
import hashlib, os, subprocess, sys
from dilithium_py.ml_dsa import ML_DSA_87 as D
EXE, WD = sys.argv[1], sys.argv[2]; os.makedirs(WD, exist_ok=True)
RUN = os.environ.get("RUNNER", "").split()
CNT = {"mldsa87_legacy_api": [0, 0], "mldsa87_fips204_api": [0, 0]}


def counted(name, label, fn):
    """run one check block; an AssertionError counts as a failure of <name> instead of ending the script"""
    try:
        fn(); CNT[name][0] += 1
    except Exception as e:     # assertion or harness/parse error
        CNT[name][1] += 1; print(f"FAIL {name} {label} {str(e)[:300]}")


def legacy(L):
    xi, rnd, msg = os.urandom(32), os.urandom(32), os.urandom(L)
    for n, b in (("xi", xi), ("rnd", rnd), ("msg", msg)): open(f"{WD}/{n}", "wb").write(b)
    o = subprocess.run(RUN + [EXE, "dsa", f"{WD}/xi", f"{WD}/rnd", f"{WD}/msg"], capture_output=True, text=True)
    assert o.returncode == 0, (L, o.returncode, o.stderr[-300:])
    pk, sig, rv, bad = o.stdout.split("\n")[:4]
    pk_r, sk_r = D._keygen_internal(xi)
    sig_r = D._sign_internal(sk_r, b"\x00\x00" + msg, rnd)
    assert bytes.fromhex(pk) == pk_r and bytes.fromhex(sig) == sig_r, L
    assert rv == "0 0 -1 -1" and bad.strip() == "-1", (L, rv, bad)   # sign ok, verify ok, siglen 0 and 4626 rejected
    print(f"ML-DSA-87 L={L}: pk+sig identical to dilithium-py, verify ok, tamper rejected")


for L in [0, 1, 957, 958, 959, 1024, 4000, 20000, 65536]:
    counted("mldsa87_legacy_api", f"L={L}", lambda: legacy(L))


def edsm():
    open(f"{WD}/edsk", "wb").write(os.urandom(32))
    o = subprocess.run(RUN + [EXE, "edsm", f"{WD}/edsk"], capture_output=True, text=True).stdout.split()
    assert o == ["0", "-1"], o
    print("Ed25519 sign refuses a public key that does not match the secret key")


counted("mldsa87_legacy_api", "ed25519 sign with mismatched pk", edsm)

# FIPS 204 interface family. ctx lengths 0, 1, 255, 256 (must be rejected) x deterministic / hedged x message lengths.
OID512 = bytes.fromhex("0609608648016503040203")
LENS = [0, 1, 2, 63, 64, 135, 136, 137, 957, 958, 959, 1024, 4000, 20000, 65536]


def api(i, L):
    cl, det = (0, 1, 255, 256)[i % 4], (i // 4) % 2 == 0
    xi, msg, ctx = os.urandom(32), os.urandom(L), os.urandom(cl)
    rnd = bytes(32) if det else os.urandom(32)
    pk_r, sk_r = D._keygen_internal(xi)
    mp_pure = b"\0" + bytes([cl % 256]) + ctx + msg
    mu = hashlib.shake_256(hashlib.shake_256(pk_r).digest(64) + mp_pure).digest(64)
    oph = OID512 + hashlib.sha512(msg).digest()
    for n, b in (("xi", xi), ("rnd", rnd), ("msg", msg), ("ctx", ctx), ("mu", mu), ("oph", oph)): open(f"{WD}/{n}", "wb").write(b)
    o = subprocess.run(RUN + [EXE, "dsax"] + [f"{WD}/{n}" for n in ("xi", "rnd", "msg", "ctx", "mu", "oph")], capture_output=True, text=True)
    assert o.returncode == 0, (L, o.returncode, o.stderr[-300:])
    ln = o.stdout.split("\n")
    pk, sk = bytes.fromhex(ln[0]), bytes.fromhex(ln[1])
    sg = {}
    for k, l in zip(("ctx", "int", "hash", "mu", "ph"), ln[2:7]):
        rc, h = l.split(); sg[k] = (int(rc), bytes.fromhex(h))
    v = dict(zip("abcdefghijklmnopqrs", map(int, ln[7].split())))
    assert (pk, sk) == (pk_r, sk_r), L
    # internal (Alg. 7) and external mu are independent of ctx
    assert sg["int"] == (0, D._sign_internal(sk_r, msg, rnd)), ("internal", L)
    ref_mu = D._sign_internal(sk_r, mu, rnd, external_mu=True)
    assert sg["mu"] == (0, ref_mu), ("mu", L)
    assert v["c"] == 0 and v["e"] == 0, (L, v)
    assert v["i"] == -1 and v["j"] == -1 and v["k"] == -1 and v["l"] == -1 and v["m"] == -1 and v["n"] == -1 and v["o"] == -1, (L, v)
    assert v["p"] == 1 and v["q"] == 1, (L, v)
    if cl <= 255:
        ref_ctx = D._sign_internal(sk_r, mp_pure, rnd)
        assert ref_ctx == ref_mu and D.verify(pk_r, msg, ref_ctx, ctx)
        if det: assert ref_ctx == D.sign(sk_r, msg, ctx, deterministic=True)
        ref_hash = D._sign_internal(sk_r, b"\1" + bytes([cl]) + ctx + oph, rnd)
        assert sg["ctx"] == (0, ref_ctx), ("ctx", L, cl)
        assert sg["hash"] == (0, ref_hash), ("hash", L, cl)
        assert sg["ph"] == (0, ref_hash), ("prehash", L, cl)
        assert v["a"] == 0 and v["d"] == 0 and v["r"] == 0 and v["s"] == 0, (L, v)       # accepts
        assert v["b"] != 0 and v["f"] != 0 and v["g"] != 0 and v["h"] != 0, (L, v)      # wrong ctx / cross-domain
    else:
        assert sg["ctx"][0] == -1 and sg["hash"][0] == -1 and sg["ph"][0] == -1, (L, sg["ctx"][0])
    print(f"ML-DSA-87 FIPS 204 API L={L} |ctx|={cl} {'det' if det else 'hedged'}: "
          + ("ctx/internal/mu/HashML-SHA512/prehash sigs identical to dilithium-py; verifies ok; wrong-ctx, cross-domain, "
             "bad length rejected" if cl <= 255 else "|ctx|=256 rejected (-1) by sign/verify; internal + mu identical"))


for i, L in enumerate(LENS):
    counted("mldsa87_fips204_api", f"L={L}", lambda: api(i, L))
for k, (p, f) in CNT.items():
    print(f"RESULT {k} pass={p} fail={f}")
sys.exit(1 if any(f for _, f in CNT.values()) else 0)
