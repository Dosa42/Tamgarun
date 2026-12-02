"""Generate tests/vectors/mlkem1024_golden.jsonl: deterministic ML-KEM-1024 corpus, every value
agreed by THREE independent implementations (kyber-py in-process, libjade AVX2 and mlkem-native
x86-64 through the slot protocol). Any disagreement aborts (nothing is written).

Seed derivation (normal record i = 0..N-1):
  coins_i = SHAKE256(b"TAMGARUN golden v1" || le32(i), 96);  d = coins[0:32], z = coins[32:64], m = coins[64:96]
  bad_pos = (601 * i) mod 1568 ; ct_bad = ct with ct[bad_pos] ^= 0xFF
Edge records use coins_{N} (index 1000 for N=1000) and the keys of normal record 0; see note fields.
usage: gen_golden.py [N=1000]   (run oracle/build_oracle.sh first)
"""
import hashlib, json, os, sys
sys.dont_write_bytecode = True
from multiprocessing import Pool

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tests", "vectors"))
from check_mlkem_impl import Session  # noqa: E402
from kyber_py.ml_kem import ML_KEM_1024 as K  # noqa: E402

N = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
OUT = os.path.join(ROOT, "tests", "vectors", "mlkem1024_golden.jsonl")
SUMS = os.path.join(ROOT, "tests", "vectors", "SHA256SUMS")


def coins(i):
    return hashlib.shake_256(b"TAMGARUN golden v1" + i.to_bytes(4, "little")).digest(96)


def py_K(d, z):
    return K._keygen_internal(d, z)


def py_E(pk, m):
    try:
        k, c = K._encaps_internal(pk, m)
        return 0, c, k
    except ValueError:
        return 1, None, None


def py_D(sk, c):
    try:
        return 0, K._decaps_internal(sk, c)
    except ValueError:
        return 1, None


def normal(i, d=None, z=None, m=None, kind="normal", note=""):
    c = coins(i)
    d = c[0:32] if d is None else d
    z = c[32:64] if z is None else z
    m = c[64:96] if m is None else m
    pk, sk = py_K(d, z)
    rc, ct, ss = py_E(pk, m)
    assert rc == 0
    pos = (601 * i) % 1568
    bad = bytearray(ct); bad[pos] ^= 0xFF; bad = bytes(bad)
    rc1, ss1 = py_D(sk, ct)
    rc2, ss2 = py_D(sk, bad)
    assert rc1 == rc2 == 0 and ss1 == ss and ss2 != ss
    return dict(id=f"{kind}-{i:04d}" if kind == "normal" else kind, kind=kind, note=note or f"coins_{i}", d=d.hex(), z=z.hex(), m=m.hex(),
                pk=pk.hex(), sk=sk.hex(), ct=ct.hex(), ss=ss.hex(), bad_pos=pos, ct_bad=bad.hex(), ss_bad=ss2.hex())


def set_coef(pk, j, v):
    b = bytearray(pk); o = (j // 256) * 384 + ((j % 256) // 2) * 3
    if j % 2 == 0:
        b[o] = v & 0xFF; b[o + 1] = (b[o + 1] & 0xF0) | (v >> 8)
    else:
        b[o + 1] = (b[o + 1] & 0x0F) | ((v & 0xF) << 4); b[o + 2] = v >> 4
    return bytes(b)


def enc_rec(rid, note, pk, m):
    rc, ct, ss = py_E(pk, m)
    r = dict(id=rid, kind="enc", note=note, pk=pk.hex(), m=m.hex(), rc="ok" if rc == 0 else "fail")
    if rc == 0:
        r.update(ct=ct.hex(), ss=ss.hex())
    return r


def dec_rec(rid, note, sk, ct):
    rc, ss = py_D(sk, ct)
    r = dict(id=rid, kind="dec", note=note, sk=sk.hex(), ct=ct.hex(), rc="ok" if rc == 0 else "fail")
    if rc == 0:
        r["ss"] = ss.hex()
    return r


def flip(b, i, x):
    b = bytearray(b); b[i] ^= x; return bytes(b)


def edges(r0):
    pk0, sk0, ct0 = (bytes.fromhex(r0[k]) for k in ("pk", "sk", "ct"))
    cN = coins(N); m = cN[64:96]
    E = [normal(N, d=bytes(32), z=bytes(32), m=bytes(32), kind="kat-all-zero-coins", note="d = z = m = 0x00*32"),
         normal(N, d=b"\xff" * 32, z=b"\xff" * 32, m=b"\xff" * 32, kind="kat-all-ff-coins", note="d = z = m = 0xFF*32"),
         normal(N, m=bytes(32), kind="kat-zero-m", note=f"d,z = coins_{N}; m = 0x00*32")]
    for r in E:
        r["kind"] = "kat"
    for j in (0, 1, 2, 255, 256, 511, 512, 767, 768, 1022, 1023):
        for v in (3328, 3329, 4095):
            E.append(enc_rec(f"enc-coef{j}-{v}", f"pk of normal-0000 with t-hat coefficient {j} (poly {j // 256}, idx {j % 256}) = {v}; "
                             + ("q-1: must be accepted" if v == 3328 else "must fail modulus check"), set_coef(pk0, j, v), m))
    E.append(enc_rec("enc-t-all-4095", "pk t-hat bytes all 0xFF (every coefficient 4095): must fail", b"\xff" * 1536 + pk0[1536:], m))
    E.append(enc_rec("enc-t-all-zero", "pk t-hat bytes all 0x00 (every coefficient 0): valid encoding, must be accepted", bytes(1536) + pk0[1536:], m))
    E.append(enc_rec("enc-rho-all-ff", "pk rho = 0xFF*32 (rho is not range checked): must be accepted", pk0[:1536] + b"\xff" * 32, m))
    E.append(enc_rec("enc-zero-m", "pk of normal-0000, m = 0x00*32", pk0, bytes(32)))
    E.append(enc_rec("enc-ff-m", "pk of normal-0000, m = 0xFF*32", pk0, b"\xff" * 32))
    E += [dec_rec("dec-hek-byte0", "sk of normal-0000 with H(ek) byte 0 ^= 0x01 (sk[3104]): hash check must fail", flip(sk0, 3104, 1), ct0),
          dec_rec("dec-hek-byte31", "H(ek) byte 31 ^= 0x80 (sk[3135]): must fail", flip(sk0, 3135, 0x80), ct0),
          dec_rec("dec-hek-zero", "H(ek) = 0x00*32: must fail", sk0[:3104] + bytes(32) + sk0[3136:], ct0),
          dec_rec("dec-ek-in-sk-byte0", "ek inside sk, byte 0 ^= 0x01 (sk[1536]): H(ek) mismatch, must fail", flip(sk0, 1536, 1), ct0),
          dec_rec("dec-ek-rho-last", "ek inside sk, last rho byte ^= 0x01 (sk[3103]): must fail", flip(sk0, 3103, 1), ct0),
          dec_rec("dec-z-mod-validct", "z ^= 0x01 (sk[3136]) with valid ct: accepted, ss unchanged", flip(sk0, 3136, 1), ct0),
          dec_rec("dec-z-mod-badct", "z ^= 0x01 with ct_bad of normal-0000: accepted, implicit reject uses new z", flip(sk0, 3136, 1), bytes.fromhex(r0["ct_bad"])),
          dec_rec("dec-dkpke-mod", "dk_pke byte 0 ^= 0x01 (no check covers it): accepted, deterministic output", flip(sk0, 0, 1), ct0),
          dec_rec("dec-ct-zero", "ct = 0x00*1568: implicit reject", sk0, bytes(1568)),
          dec_rec("dec-ct-ff", "ct = 0xFF*1568: implicit reject", sk0, b"\xff" * 1568),
          dec_rec("dec-ct-last-byte", "ct last byte ^= 0x01: implicit reject", sk0, flip(ct0, 1567, 1))]
    return E


def agree(sessions, recs):
    """Run every record through each C oracle; assert it equals the kyber-py value."""
    for s in sessions:
        reqs, exp = [], []
        for r in recs:
            if r["kind"] in ("normal", "kat"):
                reqs += [f"K {r['d']} {r['z']}", f"E {r['pk']} {r['m']}", f"D {r['sk']} {r['ct']}", f"D {r['sk']} {r['ct_bad']}"]
                exp += [(r["id"], f"0 {r['pk']} {r['sk']}"), (r["id"], f"0 {r['ct']} {r['ss']}"), (r["id"], f"0 {r['ss']}"), (r["id"], f"0 {r['ss_bad']}")]
            elif r["kind"] == "enc":
                reqs.append(f"E {r['pk']} {r['m']}")
                exp.append((r["id"], f"0 {r['ct']} {r['ss']}" if r["rc"] == "ok" else None))
            else:
                reqs.append(f"D {r['sk']} {r['ct']}")
                exp.append((r["id"], f"0 {r['ss']}" if r["rc"] == "ok" else None))
        n = 0
        for got, (rid, want) in zip(s.batch(reqs), exp):
            if want is None:
                assert got.split()[0] not in ("0", "ERR"), (s.name, rid, "must reject", got[:40])
            else:
                assert got == want, (s.name, rid, got[:80], want[:80])
            n += 1
        print(f"  {s.name}: {n} operations identical to kyber-py")


def main():
    with Pool(os.cpu_count()) as p:
        recs = p.map(normal, range(N), chunksize=8)
    recs += edges(recs[0])
    print(f"kyber-py: {N} normal + {len(recs) - N} edge records")
    sess = [Session([os.path.join(ROOT, "oracle", "build", b)]) for b in ("jade_slot_x86", "mlkn_slot_x86")]
    agree(sess, recs)
    for s in sess:
        s.close()
    with open(OUT, "w") as f:
        for r in recs:
            f.write(json.dumps(r, separators=(",", ":")) + "\n")
    h = hashlib.sha256(open(OUT, "rb").read()).hexdigest()
    lines = [l for l in (open(SUMS).read().splitlines() if os.path.exists(SUMS) else []) if not l.endswith(" mlkem1024_golden.jsonl")]
    open(SUMS, "w").write("\n".join(lines + [f"{h}  mlkem1024_golden.jsonl"]) + "\n")
    from collections import Counter
    print("kinds:", dict(Counter(r["kind"] + ("/" + r["rc"] if "rc" in r else "") for r in recs)))
    print(f"wrote {OUT} sha256 {h}")


if __name__ == "__main__":
    main()
