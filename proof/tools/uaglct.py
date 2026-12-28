#!/usr/bin/env python3
"""uaglct: static information-flow check of the assembly of ML-KEM and of ML-DSA key generation, signing and verification.

usage: uaglct.py SRC.uagl[.md] FILE.s [--sites] [--stack]

Input: the event lists that uagl2ec.py obtains from FILE.s by symbolic execution. Every entry
point is analysed together with its callees, for each parameter set. A value carries a label,
public or secret, and its constant or the region it points into; control flow is followed to a
fixpoint, so the result covers all inputs. entries() gives the labels of the arguments. Declassified:
  rho          in ML-KEM the first half of G(d || k), in ML-DSA the first 32 bytes of H(xi || k || l);
               part of the public key
  ExpandS      whether a half byte of the stream of rho' is accepted, that is, the branch in rej_eta that
               compares it with 15 (eta = 2) or 9 (eta = 4). The value of an accepted half byte stays secret
  signing      c~ of every attempt; at which coefficient a norm test fails, that is, the branch in
               poly_chknorm that compares with the bound; the comparison of the hint weight with omega;
               the hint of the accepted attempt, part of the signature, when pack_h is called
The declassified branches are counted in a line of their own.

Reported, with the number of distinct program points:
  branch    a conditional branch on a secret
  address   a load, store or copy whose address or length depends on a secret
  divide    UDIV with a secret operand
  multiply  MUL with a secret operand
  shift     LSLV, LSRV, ASRV by a secret amount
The first two are the constant-time leakage model of jasmin-ct. The last three are the
instructions whose latency may depend on the operands on some cores.

--sites   every reported program point
--stack   stack used by each entry point, and the bytes of it that may hold secret-dependent data at
          return: spilled scalars, then the local arrays by name. An upper bound; operands pushed
          inside an expression are not counted

Assumptions: accesses stay inside the array, the struct field or the part of an argument that the
base address plus the constant part of the offset points into (the safe conjunct of the EasyCrypt
theorems); the regions are disjoint (their preconditions). The check is a type-based analysis.
"""
import os, re, sys
from array import array
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import uagl2ec as u

M64 = 2**64 - 1
STACK = 1 << 17
UNROLL = 2000
PUB, SEC = 0, 1
LEVELS = {512: (2, 768), 768: (3, 1088), 1024: (4, 1568)}

def entries():
    """name, [(region or value, partition)]: a partition is a list of (bytes, label)"""
    for n, (k, ct) in LEVELS.items():
        ek, dk = [(384 * k + 32, PUB)], [(384 * k, SEC), (384 * k + 32, PUB), (32, PUB), (32, SEC)]
        out = lambda size: [(size, PUB)]
        dkout = [(384 * k, PUB), (384 * k + 32, PUB), (32, PUB), (32, PUB)]
        for p in (f"jade_kem_mlkem_mlkem{n}_aarch64_uagl_", f"mlkem{n}_"):
            yield p + "keypair_derand", [ek, dkout, [(32, SEC), (32, SEC)]]
            yield p + "enc_derand", [out(ct), out(32), ek, [(32, SEC)]]
            yield p + "dec", [out(32), out(ct), dk]
            yield p + "check_pk", [ek]
            yield p + "check_sk", [dk]
    yield "shake256", [[(4096, PUB)], None, [(4096, SEC)], None]
    for p, pk, sk in (("", 2592, 4896), ("mldsa65_", 1952, 4032)):
        yield p + "crypto_sign_keypair", [[(pk, PUB)], [(sk, PUB)], [(32, SEC)]]
        yield p + "_dbg_keygen_step4", [[(32, PUB)], [(64, SEC)]]
    for p, name, ct, hint, eta, k, l in (("", "_mldsa87_sign_core", 64, 83, 96, 8, 7), ("mldsa65_", "mldsa65_sign_mu", 48, 61, 128, 6, 5)):
        sig = [(ct, PUB), (640 * l, PUB), (hint, PUB)]
        sk = [(32, PUB), (32, SEC), (64, PUB), (eta * l, SEC), (eta * k, SEC), (416 * k, SEC)]
        yield name, [sig] + ([[(64, PUB)]] if p else []) + [sk, [(32, SEC)]]
    for name, sig, pk, mu in (("_mldsa87_verify_core", 4627, 2592, 0), ("mldsa65_verify_mu", 3309, 1952, 64)):    # public inputs only
        yield name, [[(sig, PUB)], None] + ([[(mu, PUB)]] if mu else []) + [[(pk, PUB)]]
    yield "sha512_oneshot", [[(4096, SEC)], None, [(64, PUB)]]
    sig = [(64, PUB), (4480, PUB), (83, PUB)]; sk = [(32, PUB), (32, SEC), (64, PUB), (672, SEC), (768, SEC), (3328, SEC)]
    msg, ctx, rnd, vfy, pk = [[(4096, SEC)], None], [[(255, SEC)], None], [(32, SEC)], [[(4627, PUB)], None], [(2592, PUB)]
    yield "crypto_sign", [sig] + msg + [sk, rnd]
    yield "mldsa87_sign_internal", [sig] + msg + [sk, rnd]
    yield "mldsa87_sign_mu", [sig, [(64, SEC)], sk, rnd]
    for name in ("mldsa87_sign_ctx", "mldsa87_hash_sign_sha512", "mldsa87_prehash_sign"):
        yield name, [sig] + msg + ctx + [sk, rnd]
    msg, ctx = [[(4096, PUB)], None], [[(255, PUB)], None]                 # public inputs only
    yield "crypto_verify", vfy + msg + [pk]
    yield "mldsa87_verify_internal", vfy + msg + [pk]
    yield "mldsa87_verify_mu", vfy + [[(64, PUB)], pk]
    for name in ("mldsa87_verify_ctx", "mldsa87_hash_verify_sha512", "mldsa87_prehash_verify"):
        yield name, vfy + msg + ctx + [pk]

# function, callee after which it applies, local array or argument, bytes
DECLASSIFY = [("mlkem_indcpa_keypair", "mlkem_sha3_512", "buf", 0, 32),
              ("crypto_sign_keypair", "shake256", "expanded", 0, 32),
              ("mldsa65_crypto_sign_keypair", "shake256", "expanded", 0, 32),
              ("_mldsa87_sign_core", "shake256", "arg0", 0, 64),
              ("mldsa65_sign_mu", "shake256", "arg0", 0, 48)]
# function, callee before which it applies, global object
OUTPUT = [("_mldsa87_sign_core", "pack_h", "_sign_h"), ("mldsa65_sign_mu", "mldsa65_pack_h", "mldsa65__sign_h")]
# function: the operand with which a declassified branch compares; slot 8 of poly_chknorm is the bound
REJECT = {"rej_eta": ("num", 15), "mldsa65_rej_eta": ("num", 9),
          "poly_chknorm": ("LDRSW", ("slot", 8)), "mldsa65_poly_chknorm": ("LDRSW", ("slot", 8)),
          "_mldsa87_sign_core": ("num", 75),
          "mldsa65_sign_mu": ("load", "W64", ("table", "mldsa65_DILITHIUM_OMEGA"), ("num", 0))}

class Fork(Exception):
    pass

class V:
    """label; constant or None; (region, offset, exact) or None; the constant part of a sum such as 128 + 96 * i"""
    __slots__ = ("lab", "c", "p", "b")
    def __init__(self, lab=PUB, c=None, p=None, b=0):
        self.lab, self.c, self.p, self.b = lab, c, p, b if c is None else c
    def __eq__(self, o):
        return (self.lab, self.c, self.p, self.b) == (o.lab, o.c, o.p, o.b)
    def join(self, o):
        if self == o:
            return self
        p = None
        if self.p and o.p:
            if self.p[0] != o.p[0]:
                raise u.Refuse("a pointer into two regions")
            p = (self.p[0], min(self.p[1], o.p[1]), self.p[1] == o.p[1] and self.p[2] and o.p[2])
        elif self.p or o.p:
            q = self if self.p else o
            p = q.p if (o if self.p else self).c == 0 else None        # 0 is the initial value of a pointer
        return V(self.lab | o.lab, self.c if self.c == o.c else None, p, min(self.b, o.b))

class State:
    def __init__(self, slots, res, mem):
        self.slots, self.res, self.mem = slots, res, mem
    def copy(self):
        return State(dict(self.slots), dict(self.res), {r: m[:] for r, m in self.mem.items()})
    def join(self, o):
        """self := self joined with o; True if self grew"""
        grew = False
        for d, e in ((self.slots, o.slots), (self.res, o.res)):
            for k in list(d):
                if k not in e:
                    del d[k]; grew = True
                elif d[k] != e[k]:
                    j = d[k].join(e[k])
                    if j != d[k]:
                        d[k] = j; grew = True
        for r, m in self.mem.items():
            n = o.mem[r]
            for j in range(0, len(m) if m != n else 0, 256):
                if m[j:j + 256] != n[j:j + 256]:
                    for i in range(j, min(j + 256, len(m))):
                        if n[i] and not m[i]:
                            m[i] = n[i]; grew = True
        return grew

class Check:
    def __init__(self, src, asm):
        self.glob, self.structs, self.funcs = u.parse_source(src)
        self.ctx, self.asm = u.Ctx(self.glob, self.structs, {}, {}, {}, self.funcs), asm
        self.fn, self.sites, self.seen, self.writers, self.depth = {}, {}, set(), [None], 0

    def load(self, name):
        if name not in self.fn:
            m = re.search(rf"^{re.escape(name)}:\n(.*?)^\t\.size\t{re.escape(name)},", self.asm, re.S | re.M)
            (ev, frame, _, _), _ = u.symexec(name, m.group(1))
            push = most = 0                                          # operands pushed by an expression
            for t in re.findall(r"STR\tX9, \[SP, #-16\]!|LDR\tX\d+, \[SP\], #16", m.group(1)):
                push += 16 if t[0] == "S" else -16; most = max(most, push)
            params, _, body, ln = self.funcs[name]
            top, arrays, scalars = 8 * len(params), [], []
            for t, line in body:
                m = re.match(rf"\u00b7\s*(\w+)\s*{u.DASH}\s*(\w+)(?:\[(\d+)\])?", t)
                if not m:
                    continue
                v, ty, n = m.group(1), m.group(2), m.group(3)
                if ty in self.structs:
                    size = self.ctx.sizeof(ty, line) * int(n or 1)
                    arrays.append((v, top, size, [(top, top + size)] if n else self.fields(ty, line, top)))
                elif n:
                    size = -(-int(n) * u.SCALAR_BYTES[ty] // 8) * 8
                    arrays.append((v, top, size, [(top, top + size)]))
                else:
                    size = 8; scalars.append(top)
                top += size
            # scalars whose address is an argument: a callee writes them, so their label is that of the memory
            shared = {o for o in scalars if f"('frame', {o})" in str(ev)}
            self.fn[name] = ev, frame, arrays, {e[1]: i for i, e in enumerate(ev) if e[0] == "label"}, most, shared
        return self.fn[name]

    def size(self, name):
        ev = self.load(name)[0]
        return len(ev) + sum(self.size(e[1]) for e in ev if e[0] == "call")

    def reach(self, name, seen=None):
        """name and the functions it calls"""
        seen = set() if seen is None else seen
        if name not in seen:
            seen.add(name)
            for e in self.load(name)[0]:
                if e[0] == "call":
                    self.reach(e[1], seen)
        return seen

    def fields(self, ty, line, at):
        out = []
        for f, d in self.ctx.layout(ty, line).items():
            if f is None:
                continue
            off, t, n = d
            if t in self.structs and n:                              # an array of structs is one range
                out.append((at + off, at + off + n * self.ctx.sizeof(t, line)))
            elif t in self.structs:
                out += self.fields(t, line, at + off)
            else:
                out.append((at + off, at + off + u.SCALAR_BYTES[t] * (n or 1)))
        return out

    # ---- regions
    def extent(self, r, off, exact, width, parts):
        if exact:
            return off, off + width
        for a, b in parts[r]:
            if a <= off < b:
                return off, b
        raise u.Refuse(f"offset {off} of {r} is in no array")

    def access(self, where, base, idx, width, parts):
        lab = base.lab | idx.lab
        if lab:
            self.site("address", where)
        if not base.p:
            raise u.Refuse(f"{where}: no region")
        r, off, exact = base.p
        if idx.c is not None:
            off += idx.c * width
        else:
            off, exact = off + idx.b * width, False
        return (r, *self.extent(r, off, exact, width, parts), exact)

    def site(self, kind, where):
        self.sites.setdefault(kind, set()).add(where)

    def writer(self, name, what):
        if (name, what) not in self.writers:
            self.writers.append((name, what))
        return self.writers.index((name, what))

    # ---- one function
    def run(self, name, args, mem, sp, parts):
        """abstract result and memory after name(args); sp: stack pointer, counted from the end of the region"""
        if self.size(name) <= 40:                                    # short loops with known bounds: step by step
            try:
                return self.steps(name, args, {r: m[:] for r, m in mem.items()}, sp, parts, UNROLL)
            except Fork:
                pass
        return self.steps(name, args, mem, sp, parts, 0)

    def steps(self, name, args, mem, sp, parts, limit):
        """limit = 0: fixpoint over all paths; else the single path, or Fork after limit events or at an open branch"""
        ev, frame, arrays, at, push, shared = self.load(name)
        fp = sp - 16 - frame
        self.depth = max(self.depth, STACK - fp + push)
        parts = dict(parts); own = [(fp + a, fp + b) for _, _, _, fs in arrays for a, b in fs]
        parts["stack"] = own + parts["stack"]
        parts["owner"] = [(fp + o, fp + o + s, name, n) for n, o, s, _ in arrays] + parts["owner"]
        inarr = lambda off: any(o <= off < o + s for _, o, s, _ in arrays)

        def id_of(x):
            """the local array of this function or of a caller that holds stack byte x, else a scalar"""
            return next((self.writer(f, n) for a, b, f, n in parts["owner"] if a <= x < b), None) or self.writer(name, "")

        def term(t, st, w):
            op = t[0]
            if op == "num":
                return V(c=t[1])
            if op == "slot" and t[1] in shared:
                return V(SEC if any(st.mem["stack"][fp + t[1]:fp + t[1] + 8]) else PUB)
            if op == "slot":
                return st.slots[t[1]]
            if op == "frame":
                return V(p=("stack", fp + t[1], True))
            if op == "table":
                return V(p=(t[1] if t[1] in parts else "table", 0, True))
            if op == "result":
                return st.res[t[1]]
            if op == "load":
                width = {"W64": 8, "W32": 4, "SW32": 4, "W8": 1}[t[1]]
                r, a, b, _ = self.access(w, term(t[2], st, w), term(t[3], st, w), width, parts)
                return V(SEC if r != "table" and any(st.mem[r][a:b]) else PUB)
            if op == "LDRSW":                                        # low 32 bits, sign-extended
                v = term(t[1], st, w); lo = None if v.c is None else v.c & 0xffffffff
                return V(v.lab, c=None if lo is None else (lo - 2**32 if lo >> 31 else lo) & M64)
            x = [term(s, st, w) for s in t[1:]]
            lab = PUB
            for v in x:
                lab |= v.lab
            if lab and op in ("MUL", "SMULL", "UMULL", "/", "%"):
                self.site("divide" if op in "/%" else "multiply", w)
            if op in ("LSL", "LSR", "ASR") and x[1].lab:
                self.site("shift", w)
            if op == "+" and (x[0].p or x[1].p):
                p, i = x if x[0].p else x[::-1]
                r, off, exact = p.p
                return V(lab, p=(r, off + i.c, exact) if i.c is not None else (r, off + i.b, False))
            if all(v.c is not None for v in x):
                a, b = x[0].c, x[1].c if len(x) > 1 else 0
                sg = lambda v: v - 2**64 if v >> 63 else v
                s32 = lambda v: (v & 0xffffffff) - (v >> 31 & 1) * 2**32
                c = {"+": a + b, "-": a - b, "MUL": a * b, "NEG": -a,
                     "SMULL": s32(a) * s32(b), "UMULL": (a & 0xffffffff) * (b & 0xffffffff), "^": a ^ b, "&": a & b, "|": a | b, "~": ~a,
                     "LSL": a << (b % 64), "LSR": a >> (b % 64), "ASR": sg(a) >> (b % 64),
                     "/": a // b if b else 0, "%": a % b if b else a}[op]
                return V(lab, c=c & M64)
            b = x[0].b + x[1].b if op == "+" else 0
            return V(lab, b=b if b < 2**31 else 0)

        def write(st, r, a, b, exact, lab, who):
            m = st.mem[r]
            if exact:
                m[a:b] = array("H", [who if lab else PUB]) * (b - a)
            elif lab:
                m[a:b] = array("H", [who]) * (b - a)

        def who(r, a):
            return id_of(a) if r == "stack" else SEC

        entry = State({8 * i: v for i, v in enumerate(args)}, {}, mem)
        inst, work, out = {}, [(0, entry)], None
        nth = {i: n + 1 for n, i in enumerate(i for i, e in enumerate(ev) if e[0] == "call")}
        count = 0
        while work:
            i, st = work.pop()
            while i < len(ev):
                e = ev[i]; w = (name, i); self.seen.add(w); count += 1
                if limit and count > limit:
                    raise Fork
                if e[0] == "label" and limit:
                    pass
                elif e[0] == "label":
                    if e[1] in inst:
                        if not inst[e[1]].join(st):
                            break
                    else:
                        inst[e[1]] = st
                    st = inst[e[1]].copy()
                elif e[0] == "set":
                    v = term(e[2], st, w)
                    if inarr(e[1]):
                        write(st, "stack", fp + e[1], fp + e[1] + 8, True, v.lab, id_of(fp + e[1]))
                    else:
                        st.slots[e[1]] = v
                        write(st, "stack", fp + e[1], fp + e[1] + 8, True, v.lab, id_of(fp + e[1]))
                elif e[0] in ("setb", "spare"):                      # cleared: one byte, eight bytes
                    write(st, "stack", fp + e[1], fp + e[1] + (1 if e[0] == "setb" else 8), True, PUB, PUB)
                elif e[0] == "store":
                    width = {"W64": 8, "W32": 4, "W8": 1}[e[1]]
                    r, a, b, exact = self.access(w, term(e[2], st, w), term(e[3], st, w), width, parts)
                    write(st, r, a, b, exact, term(e[4], st, w).lab, who(r, a))
                elif e[0] in ("memcpy", "memset"):
                    d, s, n = (term(x, st, w) for x in e[1:])
                    if d.lab | n.lab or e[0] == "memcpy" and s.lab:
                        self.site("address", w)
                    r, off, exact = d.p
                    a, b = self.extent(r, off, exact and n.c is not None, n.c, parts)
                    exact = exact and n.c is not None
                    if e[0] == "memset":
                        write(st, r, a, b, exact, s.lab, who(r, a))
                    else:
                        r2, off2, exact2 = s.p
                        a2, b2 = self.extent(r2, off2, exact2 and n.c is not None, n.c, parts)
                        new = st.mem[r2][a2:b2]
                        if exact and b2 - a2 == b - a:
                            st.mem[r][a:b] = array("H", [who(r, a) if x else PUB for x in new])
                        else:
                            write(st, r, a, b, False, SEC if any(new) else PUB, who(r, a))
                elif e[0] == "call":
                    k = nth[i]
                    v = [term(x, st, w) for x in e[2]]
                    for j, x in enumerate(v):                       # parameters are spilled by the callee
                        off = fp - 16 - self.load(e[1])[1] + 8 * j
                        st.mem["stack"][off:off + 8] = array("H", [self.writer(e[1], "") if x.lab else PUB]) * 8
                    for f, c, g in OUTPUT:
                        if (f, c) == (name, e[1]):
                            st.mem[g] = array("H", [PUB]) * len(st.mem[g])
                    st.res[k], st.mem = self.run(e[1], v, st.mem, fp, parts)
                    for f, c, arr, a, b in DECLASSIFY:
                        if (f, c) == (name, e[1]):
                            r, o = (arr, 0) if arr in st.mem else ("stack", fp + next(o for n, o, _, _ in arrays if n == arr))
                            st.mem[r][o + a:o + b] = array("H", [PUB]) * (b - a)
                elif e[0] == "return":
                    v = term(e[1], st, w)
                    out = (v, st) if out is None else self.merge(out, v, st)
                    break
                elif e[0] == "B":
                    i = at[e[1]]; continue
                else:                                                # B.cc, CBZ, CBNZ
                    x = [term(t, st, w) for t in e[1:-1]]
                    if any(v.lab for v in x):
                        self.site("declassified" if any(t == REJECT.get(name) and not v.lab for t, v in zip(e[1:-1], x)) else "branch", w)
                    taken, falls = True, True
                    if all(v.c is not None for v in x):
                        a = [v.c - 2**64 if v.c >> 63 else v.c for v in x]
                        taken = {"CBZ": lambda: a[0] == 0, "CBNZ": lambda: a[0] != 0, "B.NE": lambda: a[0] != a[1],
                                 "B.EQ": lambda: a[0] == a[1],
                                 "B.GE": lambda: a[0] >= a[1], "B.GT": lambda: a[0] > a[1],
                                 "B.LE": lambda: a[0] <= a[1], "B.LT": lambda: a[0] < a[1]}[e[0]]()
                        falls = not taken
                    if taken and falls and limit:
                        raise Fork
                    if taken and falls:
                        work.append((at[e[-1]], st.copy()))
                    elif taken:
                        i = at[e[-1]]; continue
                i += 1
            else:
                out = (V(), st) if out is None else self.merge(out, V(), st)
        return out[0], out[1].mem

    @staticmethod
    def merge(out, v, st):
        out[1].slots, st.slots = {}, {}; out[1].res, st.res = {}, {}
        out[1].join(st)
        return out[0].join(v), out[1]

    def entry(self, name, regions):
        mem, parts, args = {"stack": array("H", [PUB]) * STACK}, {"stack": [], "table": [(0, STACK)], "owner": []}, []
        used = set(re.findall(r"\('table', '(\w+)'\)", str([self.load(f)[0] for f in self.reach(name)])))
        for g in sorted(used):
            if self.glob[g][2] is None:                              # an object of the source, zero at the start
                ty, n = self.glob[g][:2]
                if ty in self.structs:
                    size = self.ctx.sizeof(ty, None) * (n or 1)
                    parts[g] = [(0, size)] if n else self.fields(ty, None, 0)
                else:                                                # an array of words, or one word held in 8 bytes
                    size = u.SCALAR_BYTES[ty] * n if n else 8
                    parts[g] = [(0, size)]
                mem[g] = array("H", [PUB]) * size
        for i, r in enumerate(regions):
            if r is None:
                args.append(V()); continue
            m, ps = array("H"), []
            for size, lab in r:
                ps.append((len(m), len(m) + size)); m.extend([lab] * size)
            mem[f"arg{i}"], parts[f"arg{i}"] = m, ps
            args.append(V(p=(f"arg{i}", 0, True)))
        self.depth = 0
        _, mem = self.run(name, args, mem, STACK, parts)
        return mem["stack"], self.depth

def main(argv):
    opts = {a for a in argv[1:] if a.startswith("--")}; argv = [a for a in argv if a not in opts]
    if len(argv) != 3 or opts - {"--sites", "--stack"}:
        sys.exit(__doc__)
    c = Check(open(argv[1], encoding="utf-8").read(), open(argv[2], encoding="utf-8").read())
    left = {}
    for name, regions in entries():
        stack, depth = c.entry(name, regions)
        rest = {}
        for x in stack:
            if x:
                rest[c.writers[x]] = rest.get(c.writers[x], 0) + 1
        left[name] = depth, rest
    total = sum(len(v[0]) for v in c.fn.values())
    print(f"entry points {len(left)}, functions {len(c.fn)}, program points {len(c.seen)} of {total}")
    for kind in ("branch", "address", "divide", "multiply", "shift", "declassified"):
        s = c.sites.get(kind, set())
        print(f"{kind:12s} {len(s):4d}" + (f"  in {', '.join(sorted({f for f, _ in s}))}" if s else ""))
        if "--sites" in opts:
            for f, i in sorted(s):
                print(f"    {f} event {i + 1}: {c.fn[f][0][i]}")
    if "--stack" in opts:
        for name, (depth, rest) in left.items():
            arr = {k: v for k, v in rest.items() if k[1]}
            print(f"{name}: stack {depth}, secret-dependent {sum(rest.values())}: scalars "
                  f"{sum(rest.values()) - sum(arr.values())}" + "".join(f", {f}.{a} {n}" for (f, a), n in sorted(arr.items())))
    return 1 if set(c.sites) - {"multiply", "declassified"} else 0

if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except u.Refuse as e:
        sys.exit(f"uaglct: refused: {e}")
