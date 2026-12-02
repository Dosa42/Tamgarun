"""Differential + negative tests: UAGL SEAL build vs tests/ref_seal.py.
usage: python3 -I tests/test_seal.py <seal_test ELF> <workdir> [rounds]"""
import os, random, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_seal as R
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

EXE, WD = sys.argv[1], sys.argv[2]
ROUNDS = int(sys.argv[3]) if len(sys.argv) > 3 else 3
RUNNER = os.environ.get("RUNNER", "").split()
os.makedirs(WD, exist_ok=True)
P = lambda n: os.path.join(WD, n)
fails = 0


def wr(n, b):
    open(P(n), "wb").write(b)
    return P(n)


def rd(n):
    return open(P(n), "rb").read()


def run(*a):
    r = subprocess.run(RUNNER + [EXE, *a], capture_output=True)
    return r.returncode, r.stdout.decode().strip()


def check(cond, what):
    global fails
    if not cond:
        fails += 1
        print("FAIL", what)


def uagl_open(wire, rcp_priv, snd_pub):
    rc, out = run("open", wr("rp", rcp_priv), wr("sp", snd_pub), wr("w", wire), P("pt_out"))
    return rd("pt_out") if rc == 0 else None, out


# --- keygen equality ---
cs, cr = os.urandom(64), os.urandom(96)
run("ks", wr("cs", cs), P("snd"))
run("kr", wr("cr", cr), P("rcp"))
snd, snd_pub, rcp, rcp_pub = rd("snd"), rd("snd.pub"), rd("rcp"), rd("rcp.pub")
rs, rsp = R.keygen_sender(cs)
rr, rrp = R.keygen_recipient(cr)
check((snd, snd_pub) == (rs, rsp), "sender keygen differs from reference")
check((rcp, rcp_pub) == (rr, rrp), "recipient keygen differs from reference")
print("keygen: sender 7552B + recipient 3232B byte-identical to reference")

# --- seal byte-equality + open both directions ---
lengths = [0, 1, 15, 16, 17, 255, 1000] + [random.randint(0, 5000) for _ in range(ROUNDS)]
for L in lengths:
    pt, co = os.urandom(L), os.urandom(108)
    rc, out = run("seal", P("snd"), P("rcp.pub"), wr("co", co), wr("pt", pt), P("wire"))
    wire = rd("wire") if rc == 0 else b""
    ref = R.seal(pt, rs, rrp, co)
    check(wire == ref, f"seal L={L} wire differs from reference (rc={rc} out={out})")
    check(R.open_(wire, rr, rsp) == pt, f"reference cannot open UAGL wire L={L}")
    got, _ = uagl_open(ref, rcp, snd_pub)
    check(got == pt, f"UAGL cannot open reference wire L={L}")
print(f"seal/open: {len(lengths)} lengths, wire byte-identical, cross-open both ways")

# --- negative tests (UAGL must return -1 and write nothing usable) ---
pt, co = os.urandom(300), os.urandom(108)
good = R.seal(pt, rs, rrp, co)
s = len(good) - 4691
regions = {"magic": 0, "version": 4, "flags": 6, "eph_pub": 20, "kem_ct": 900, "nonce": 1610,
           "ciphertext": 1700, "tag": s - 3, "ed25519_sig": s + 10, "mldsa_sig": s + 2000}
for name, off in regions.items():
    bad = bytearray(good); bad[off] ^= 0x01
    got, out = uagl_open(bytes(bad), rcp, snd_pub)
    check(got is None and out == "-1", f"tampered {name} accepted (out={out})")
check(uagl_open(good[:-1], rcp, snd_pub)[0] is None, "truncated wire accepted")
check(uagl_open(good + b"\0", rcp, snd_pub)[0] is None, "extended wire accepted")
check(uagl_open(good[:6326], rcp, snd_pub)[0] is None, "short wire accepted")
other_s, other_sp = R.keygen_sender(os.urandom(64))
check(uagl_open(good, rcp, other_sp)[0] is None, "wrong sender key accepted")
other_r, _ = R.keygen_recipient(os.urandom(96))
check(uagl_open(good, other_r, snd_pub)[0] is None, "wrong recipient key accepted")
# re-signing attack: strip signatures, re-sign with another sender's keys -> sigs valid, AEAD must fail
signed = good[:s]
resig = signed + Ed25519PrivateKey.from_private_bytes(other_s[:32]).sign(signed) + \
    R.DSA._sign_internal(other_s[2656:], b"\x00\x00" + signed, bytes(32))
got, out = uagl_open(resig, rcp, other_sp)
check(got is None, "re-signed wire (sender substitution) decrypted")
# low-order ephemeral point, validly signed: X25519 result is all-zero -> must reject
lo = bytearray(signed); lo[8:40] = bytes(32)
lo = bytes(lo)
lo_wire = lo + Ed25519PrivateKey.from_private_bytes(rs[:32]).sign(lo) + \
    R.DSA._sign_internal(rs[2656:], b"\x00\x00" + lo, bytes(32))
got, out = uagl_open(lo_wire, rcp, snd_pub)
check(got is None and out == "-1", "low-order ephemeral key accepted")
# seal to a low-order recipient key must refuse
rc, out = run("seal", P("snd"), wr("lo_rp", bytes(32) + rrp[32:]), wr("co", co), wr("pt", pt), P("wire"))
check(out == "-1", "seal to all-zero X25519 recipient key did not refuse")
# hedged coins: identical caller coins with a different plaintext must not repeat eph key / nonce
co = os.urandom(108)
w1 = R.seal(b"a" * 64, rs, rrp, co); w2 = R.seal(b"b" * 64, rs, rrp, co)
check(w1[8:40] != w2[8:40] and w1[1608:1620] != w2[1608:1620], "reused coins repeated eph key or nonce")
rc, out = run("seal", P("snd"), P("rcp.pub"), wr("co", co), wr("pt", b"b" * 64), P("wire"))
check(rd("wire") == w2, "UAGL hedged-coin derivation differs from reference")
# FIPS 203 input checks: ek coefficient >= q must make seal refuse; corrupted H(ek) in dk must make open refuse
bad_ek = bytearray(rrp); bad_ek[32] = 0xFF; bad_ek[33] |= 0x0F          # first coefficient = 4095
check(not R.ek_modulus_ok(bytes(bad_ek[32:])), "reference modulus check broken")
rc, out = run("seal", P("snd"), wr("bad_ek", bytes(bad_ek)), wr("co", co), wr("pt", pt), P("wire"))
check(out == "-1", f"seal accepted an ML-KEM key failing the FIPS 203 modulus check (out={out})")
bad_dk = bytearray(rcp); bad_dk[64 + 3104] ^= 1
got, out = uagl_open(good, bytes(bad_dk), snd_pub)
check(got is None and out == "-1", "open accepted a decapsulation key failing the FIPS 203 hash check")
print(f"negative: {len(regions)} tamper regions, truncation/extension, wrong keys, re-signing, low-order points")

print("ALL SEAL TESTS PASSED" if fails == 0 else f"{fails} FAILURES")
sys.exit(1 if fails else 0)
