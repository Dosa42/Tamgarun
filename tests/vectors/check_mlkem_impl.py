"""TAMGARUN generic ML-KEM-1024 validator: golden corpus + NIST ACVP, for ANY implementation.

usage:
  python3 -I tests/vectors/check_mlkem_impl.py [--runner CMD] [--golden FILE|none]
         [--acvp DIR|none] [--limit N] [--quiet] -- HARNESS [ARGS...]
  RUNNER env var is used when --runner is not given. Empty (default) = run natively on aarch64.
  Defaults: --golden tests/vectors/mlkem1024_golden.jsonl, --acvp tests/vectors/acvp.
  Exit status 0 only if every check passed (and at least one check ran).

HARNESS PROTOCOL (stdin/stdout, one request line -> one response line, hex byte strings):
  I                      -> ID <name> <checks 0|1>
  K <d:32> <z:32>        -> <rc> <pk:1568> <sk:3168>     ML-KEM.KeyGen_internal(d, z)
  E <pk:1568> <m:32>     -> <rc> <ct:1568> <ss:32>       ML-KEM.Encaps_internal(ek, m) incl. 7.2 modulus check
  D <sk:3168> <ct:1568>  -> <rc> <ss:32>                 ML-KEM.Decaps_internal(dk, c) incl. 7.3 hash check
  CPK <pk:1568>          -> <rc>    optional (checks=1): standalone encapsulation-key check
  CSK <sk:3168>          -> <rc>    optional (checks=1): standalone decapsulation-key check
  rc: unsigned decimal, 0 = success, nonzero = rejected. Outputs are only compared when rc = 0.
  Reference implementation of the protocol: oracle/slot_protocol_harness.c (C, any target) and
  oracle/kyberpy_slot.py (kyber-py).

GOLDEN CORPUS (mlkem1024_golden.jsonl, one JSON object per line, all byte strings hex):
  kind "normal" | "kat":  d z m pk sk ct ss bad_pos ct_bad ss_bad
      K(d,z) == (pk,sk) ; E(pk,m) == (ct,ss) ; D(sk,ct) == ss ; D(sk,ct_bad) == ss_bad (implicit reject)
      ct_bad = ct with byte bad_pos XOR 0xFF. Inputs to E/D are the corpus pk/sk, not the impl's own.
  kind "enc":  pk m rc ["ok": ct ss]      E(pk,m); rc "fail" means any nonzero rc is required
  kind "dec":  sk ct rc ["ok": ss]        D(sk,ct)
  every record also has id, note.

ACVP (ML-KEM-1024 subsets of usnistgov/ACVP-Server, see acvp/SOURCE.txt):
  keyGen -> K ; encapsulation -> E ; decapsulation (expanded dk) -> D ; decapsulation keyFormat seed
  -> K then D ; encapsulationKeyCheck -> testPassed == (E(ek, 0^32).rc == 0) [and CPK if offered] ;
  decapsulationKeyCheck -> testPassed == (D(dk, 0^1568).rc == 0) [and CSK if offered].
"""
import argparse, json, os, shlex, subprocess, sys, threading
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
Z32, ZCT = "00" * 32, "00" * 1568


class Session:
    """One harness process; batch(requests) -> responses (pipelined through a writer thread)."""

    def __init__(self, cmd):
        self.cmd = cmd
        self.p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 20)
        self.lock = threading.Lock()
        idl = self.batch(["I"])[0].split()
        self.name = idl[1] if len(idl) > 1 and idl[0] == "ID" else "?"
        self.checks = len(idl) > 2 and idl[2] == "1"

    def batch(self, reqs):
        err = []

        def w():
            try:
                for r in reqs:
                    self.p.stdin.write(r + "\n")
                self.p.stdin.flush()
            except Exception as e:  # noqa: BLE001
                err.append(e)

        t = threading.Thread(target=w)
        t.start()
        out = []
        for _ in reqs:
            line = self.p.stdout.readline()
            if not line:
                break
            out.append(line.rstrip("\n"))
        t.join()
        if len(out) != len(reqs) or err:
            raise RuntimeError(f"harness died after {len(out)}/{len(reqs)} responses ({err}); rc={self.p.poll()}")
        return out

    def close(self):
        try:
            self.p.stdin.close()
        except Exception:  # noqa: BLE001
            pass
        self.p.wait(timeout=60)


def parse(resp, n):
    f = resp.split()
    if not f or f[0] == "ERR" or len(f) != n:
        return None
    return [int(f[0])] + f[1:]


class Report:
    def __init__(self, quiet=False):
        self.c = defaultdict(Counter)
        self.fails = []
        self.quiet = quiet

    def ok(self, cat, good, ident, detail=""):
        self.c[cat]["pass" if good else "FAIL"] += 1
        if not good:
            self.fails.append(f"{cat} {ident}: {detail}")

    def show(self):
        for cat in sorted(self.c):
            print(f"  {cat:44s} pass {self.c[cat]['pass']:5d}  FAIL {self.c[cat]['FAIL']:3d}")
        for f in self.fails[:40]:
            print("  !!", f)
        if len(self.fails) > 40:
            print(f"  !! ... {len(self.fails) - 40} more")
        tot = sum(sum(c.values()) for c in self.c.values())
        return tot, len(self.fails)


def diff(field, want, got):
    if want == got:
        return ""
    i = next((k for k in range(min(len(want), len(got))) if want[k] != got[k]), min(len(want), len(got)))
    return f"{field} differs at byte {i // 2} (want ...{want[i:i + 16]} got ...{got[i:i + 16]})"


def run_golden(s, path, rep, limit):
    recs = [json.loads(l) for l in open(path)]
    if limit:
        recs = [r for r in recs if r["kind"] != "normal"] + [r for r in recs if r["kind"] == "normal"][:limit]
    reqs, chk = [], []
    for r in recs:
        k, ident = r["kind"], r["id"]
        if k in ("normal", "kat"):
            reqs.append(f"K {r['d']} {r['z']}")
            chk.append((f"golden/{k}/keygen", ident, 3, lambda o, r=r: diff("pk", r["pk"], o[1]) or diff("sk", r["sk"], o[2]) if o[0] == 0 else f"rc={o[0]}"))
            reqs.append(f"E {r['pk']} {r['m']}")
            chk.append((f"golden/{k}/encaps", ident, 3, lambda o, r=r: diff("ct", r["ct"], o[1]) or diff("ss", r["ss"], o[2]) if o[0] == 0 else f"rc={o[0]}"))
            reqs.append(f"D {r['sk']} {r['ct']}")
            chk.append((f"golden/{k}/decaps", ident, 2, lambda o, r=r: diff("ss", r["ss"], o[1]) if o[0] == 0 else f"rc={o[0]}"))
            reqs.append(f"D {r['sk']} {r['ct_bad']}")
            chk.append((f"golden/{k}/decaps-implicit-reject", ident, 2, lambda o, r=r: diff("ss_bad", r["ss_bad"], o[1]) if o[0] == 0 else f"rc={o[0]}"))
        elif k in ("enc", "dec"):
            if k == "enc":
                reqs.append(f"E {r['pk']} {r['m']}")
                n, cmpf = 3, lambda o, r=r: diff("ct", r["ct"], o[1]) or diff("ss", r["ss"], o[2])
            else:
                reqs.append(f"D {r['sk']} {r['ct']}")
                n, cmpf = 2, lambda o, r=r: diff("ss", r["ss"], o[1])
            if r["rc"] == "fail":
                chk.append((f"golden/{k}-must-reject", ident, n, lambda o: "" if o[0] != 0 else "accepted (rc=0) but must be rejected"))
            else:
                chk.append((f"golden/{k}-must-accept", ident, n, lambda o, f=cmpf: f(o) if o[0] == 0 else f"rejected rc={o[0]}"))
        else:
            raise SystemExit(f"unknown golden kind {k}")
    for resp, (cat, ident, n, f) in zip(s.batch(reqs), chk):
        o = parse(resp, n)
        d = "malformed response: " + resp[:60] if o is None else f(o)
        rep.ok(cat, not d, ident, d)


def load_acvp(d, name):
    P = json.load(open(f"{d}/{name}/prompt.json"))
    E = json.load(open(f"{d}/{name}/expectedResults.json"))
    P = P[1] if isinstance(P, list) else P
    E = E[1] if isinstance(E, list) else E
    exp = {t["tcId"]: t for g in E["testGroups"] for t in g["tests"]}
    for g in P["testGroups"]:
        if g["parameterSet"] == "ML-KEM-1024":
            yield g, [(t, exp[t["tcId"]]) for t in g["tests"]]


def run_acvp(s, d, rep):
    reqs, chk, later = [], [], []
    for vs in sorted(x for x in os.listdir(d) if x.startswith("ML-KEM-")):
        for g, tests in load_acvp(d, vs):
            fn = g.get("function", "keyGen")
            cat = f"acvp/{vs}/tg{g['tgId']}/{fn}" + (f"/{g['keyFormat']}" if "keyFormat" in g else "")
            for t, e in tests:
                ident = f"tcId={t['tcId']}"
                if fn == "keyGen":
                    reqs.append(f"K {t['d']} {t['z']}")
                    chk.append((cat, ident, 3, lambda o, e=e: (diff("ek", e["ek"].lower(), o[1]) or diff("dk", e["dk"].lower(), o[2])) if o[0] == 0 else f"rc={o[0]}"))
                elif fn == "encapsulation":
                    reqs.append(f"E {t['ek']} {t['m']}")
                    chk.append((cat, ident, 3, lambda o, e=e: (diff("c", e["c"].lower(), o[1]) or diff("k", e["k"].lower(), o[2])) if o[0] == 0 else f"rc={o[0]}"))
                elif fn == "decapsulation" and "dk" in t:
                    reqs.append(f"D {t['dk']} {t['c']}")
                    chk.append((cat, ident, 2, lambda o, e=e: diff("k", e["k"].lower(), o[1]) if o[0] == 0 else f"rc={o[0]}"))
                elif fn == "decapsulation":   # keyFormat seed: derive dk first
                    later.append((cat, ident, t, e))
                elif fn == "encapsulationKeyCheck":
                    reqs.append(f"E {t['ek']} {Z32}")
                    chk.append((cat + " (via E rc)", ident, 3, lambda o, e=e: "" if (o[0] == 0) == e["testPassed"] else f"rc={o[0]} expected testPassed={e['testPassed']}"))
                    if s.checks:
                        reqs.append(f"CPK {t['ek']}")
                        chk.append((cat + " (via CPK)", ident, 1, lambda o, e=e: "" if (o[0] == 0) == e["testPassed"] else f"rc={o[0]} expected testPassed={e['testPassed']}"))
                elif fn == "decapsulationKeyCheck":
                    reqs.append(f"D {t['dk']} {ZCT}")
                    chk.append((cat + " (via D rc)", ident, 2, lambda o, e=e: "" if (o[0] == 0) == e["testPassed"] else f"rc={o[0]} expected testPassed={e['testPassed']}"))
                    if s.checks:
                        reqs.append(f"CSK {t['dk']}")
                        chk.append((cat + " (via CSK)", ident, 1, lambda o, e=e: "" if (o[0] == 0) == e["testPassed"] else f"rc={o[0]} expected testPassed={e['testPassed']}"))
                else:
                    rep.ok(cat + " (UNSUPPORTED function)", False, ident, fn)
    for resp, (cat, ident, n, f) in zip(s.batch(reqs), chk):
        o = parse(resp, n)
        d = "malformed response: " + resp[:60] if o is None else f(o)
        rep.ok(cat, not d, ident, d)
    if later:
        ks = [parse(r, 3) for r in s.batch([f"K {t['d']} {t['z']}" for _, _, t, _ in later])]
        reqs = [f"D {k[2] if k else ZCT[:6336]} {t['c']}" for k, (_, _, t, _) in zip(ks, later)]
        for k, resp, (cat, ident, t, e) in zip(ks, s.batch(reqs), later):
            o = parse(resp, 2)
            d = "keygen failed" if not k or k[0] else ("malformed response" if o is None else (diff("k", e["k"].lower(), o[1]) if o[0] == 0 else f"rc={o[0]}"))
            rep.ok(cat, not d, ident, d)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--runner", default=None)
    ap.add_argument("--golden", default=os.path.join(HERE, "mlkem1024_golden.jsonl"))
    ap.add_argument("--acvp", default=os.path.join(HERE, "acvp"))
    ap.add_argument("--limit", type=int, default=0, help="only the first N normal golden records (edge cases always run)")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("harness", nargs="+")
    a = ap.parse_args()
    runner = a.runner if a.runner is not None else os.environ.get("RUNNER", "")
    s = Session(shlex.split(runner) + a.harness)
    rep = Report(a.quiet)
    print(f"implementation: {s.name}  (standalone key checks: {'yes' if s.checks else 'no'})  cmd: {' '.join(s.cmd)}")
    if a.golden != "none":
        run_golden(s, a.golden, rep, a.limit)
    if a.acvp != "none":
        run_acvp(s, a.acvp, rep)
    s.close()
    tot, bad = rep.show()
    print(f"RESULT {s.name}: {tot - bad}/{tot} checks passed" + ("" if bad == 0 and tot else "  ** FAILURES **"))
    return 0 if bad == 0 and tot else 1


if __name__ == "__main__":
    sys.exit(main())
