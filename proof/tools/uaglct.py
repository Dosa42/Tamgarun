#!/usr/bin/env python3
# UAGL ─ uaglct.py
#
# Copyright (c) 2026 Samet Doğan
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
# Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
# Commercial use needs a separate licence from Samet Doğan.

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

# ╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
# ║  dosya ─ uaglct.py ◇
# ║  kapsam ─ 25049 bayt ◇
# ║  tarih ─ 2026-12-28 ◇
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  fd94b047fabf34f98c99b4c154701c793e6e67507fe7cff8b958cec74388338f0b01f76b9ec92be18ae965345b041b8bfd094dc21a17dc853883b566dec3dd0a
# ║
# ║  7b5f30d59a8508ea7acddadeaadd2db07a28a9b5cb243eb8839db18f5cee31a15f1d8be60e4f328b34e874873f35d874f909bb3db32f27f25497af831941aa1c
# ║  8fece136e45cc8eb746fd0ee312b4dfd75b67db2415d063fa67fe0fc57373165a2d85b496d30cb2e8e54df419d9a384892e8a0fed484405b319cfaf73513321d
# ║  a00cc95da643557f81a23735dc89bf72ec3209eb4e30d8bf0ace3bf8d23576c690dc9b8aef1fc236ff0f0076895d11e1c09a9007ed8feece27f8e360c72d3cc4
# ║  8d7b94af08ca841cd3a18689a406c034c67a1e828c256aaaf06eb097d6aea4edf48829731272465f81ab59f937bf05cc0853b4c364cc524d22b2035bc05c738f
# ║  1dc37683df67d55ed5b7c8ddfcb1be828aafbe43b44bbb55a973ea22db5e542987a3f6ebb7f311ff1cb5f82ca9cd15e2ba9e907d99882770bf1622426308538e
# ║  cd27009babcf20183183c1f20e9205b0974d3a4551afd42387855ef07f1222da1bcd5aca57fe4cbbf4889a8829d9e834b1320e19c8ac4da1dee07339c9ad5d7b
# ║  eed3e7cd4dcfd5a796cfebc918f7fe56f173183bff3ed77a9b31cc224cbd84a867a30dc47fb6b60becf4f47314cd57d65ac40cea19f301e7d1ac5bcd96907340
# ║  712c7cb93280773ea0347b206069c8e5451eb8fc6f698c434e252634f3e896a30ef551db042f221bd45fe93ce38db627fd5e939a5dd9c0d727886cd69ca5d442
# ║  858ba5f7c09bcaed8576e93a4ebec722b8671cb4fed056baecf23849cabeaad86936ba31cdc7ac04bf9c5111970833b40579456e83eea03e892f4d7bee2da2ae
# ║  bd25001d8f3ebf640c488f67fbccf60dbaec6987a37365057288930ec7bfd744fa4e0e9bb9e6bf5d9194192478d186a1d719e0b13961516ecefe0109032f86db
# ║  590d4c9775a266b3de48bd46c7ead33f509512ea47a074d6950e65f238eb934d49a08308cdc54f605bcbab84ef69a72ea8148aae4b3efdb10ba356a40bce5374
# ║  849a18c59916617f4e1e1c557acf4c9007059cbfa96cecc30b20939b0b0db9a1b53b1ef69adc11c089f3cac2723b941b26db84a0603203aba36fe7672dfd26b2
# ║  aaf818af93c983d478bd99595e225533b644c16a8ad0097f9478f8b54a90951244efa7fcd5848f4815aa04cfddea4ce6a46ecf0dc8232daab8dba09896d7b47b
# ║  19c9578ba33e82272c152e5cf4b908d1faac6d809e32b0774730289ead6b45d49fa0267c996ab55c6d57c33357b1f09c398a728581d764e882957cca790862df
# ║  cb4e8fca348771b58cc6dba30d363f69078c20aa1ce11bac8cd419f191bd1aab1f9276f13db1fa45107943aec06e3e4be2e8f6cdeef4a1a491c865c7f2b479b3
# ║  a6f93bf6b6356cc69d42e04d4eebe6dbec6263e6f4fc69a1612c60805ac2da09e7a0bc994ea63df2d934f9f2b579025fa2dad5a03f8460de326bd220cfa09491
# ║  e7aeeaed5672628d82c84fac796095a6910fb390f2a67125940239967b1a27d5b2d65a4c9f05ee316d6cb556f69dfa449f52e0cee9007369de104139c155a507
# ║  05bfffaebccf2c8ae568b0e565452ce43368b80c7523b1cfa1c37f3d914805ea7b12a94fa7f3a44704c092259b58ffbb64fc05e11a0d0ac3fb517dcd3838dfff
# ║  f0c20dcc561b7bfb29ec4cfe57036e3e196859ab8d8d9af3b4fa99114888c96b822a48202770b36ee97a868ba98f562babadf5eb3ff9f72aee45691fe6f27030
# ║  45344686ceda78ae7ea80e0cdc61515327ed6f69e8355aff129292f734d5772cfcc51e97a826afdcc2a64c08207f285330ad6771cf78fce2bd0b712f38ff3518
# ║  f6cff05241b722d726fce5b328df0eaed4d72de81e7d1517f5132f853085d75a8b0fc4ec6f5491259b3f3495eb9b53a7416fde35d72985d6c555116b9f39eef1
# ║  4d890735b20640e35622d67fd2d73e983206fbeaf2622690a797782128ee3e89d1ae4cd1f4199aa9f4f11bd23ef13e935020460ff67072603ef2e4980316182f
# ║  83bb3a51e821dc76f271dffd764fc7b09e5b99777e21bd78e579390293f730acee99b9a0239ceffec9c3172177652a4456071b7d08d98bd49bb0fc90d0939607
# ║  27806327ca8f0b5b514348ceb13296248e2035b0547cef5be00090d8ebaa1fc27548d8d973c8c5e4db4a9cf83b662b234c1c76a9ac2c271c10cddc957c498848
# ║  24c24696d0f65e8cb3a8bfcf00b241dd7f000a0d4adb678f2b3ce5c69222c85cffbecbc1518fe997774473a2d8eadd8e092249a8eba2ef7b2000d3d1839669ac
# ║  98fac8f740926d9fe3df94fd90278761db36f53a14920d1d94b9973d6a33257b1650235f39894033e968eb5cbeffda66446f7938a9cd2b01874a6a18f173ff90
# ║  bdd73cb05c083941bc0ad621c6188346e3eddf75bf6fa63032a8651d9a75b881e049169561f3d57f064dd53a0751a47d6710cc3304e3425a973f23c6a5794634
# ║  f3a367cdaff7eb3335e5e6254f70f27d4c10454c461c135bb396548e29a0c803c5d3944e979cb7bea865da0007b88fbc20262ba466713e3bfde5c11b21b8ab10
# ║  0f84c5ca744f6b7ca84a9ad28acdc8e4e512cff9a7259a2538804c26ed81072938c1426dc93bcf15fdb6f80688fdea040d3c1eb0eae0f2041dc6fd4a11373b6c
# ║  c3f8fc26f13f49c11c70b703daca61f092a00b60d023ea50bf3cdf2e938a23b2b481bb38cadf58651223d6216188645975f98c6ff21ab15ed7a2bb634340ff8c
# ║  7b88fceaceecbc1a07d48cbc9546eb369c0232d398241a3dfc7a0903c0059b11591293ab1e7f5f1e0a1d449b67e86af16cfce1c0e42419203ffd9810ed7f4ec9
# ║  8f706361cfd4aa8c659c6fbe69508270cf875219aa0d8123f1eebb6bd1b592fb2c2792958de5efa30a0c0d08723a7ae305db251e46c7e0f094d387b4ee7fc542
# ║  76c150dfa39eceb7ffaab895959ed516ccd53a2c9339d9dd4fc35ffb0a5da0811d612d8b5331df19a38491a9f8d7ba463d1ed88048f75d0c6a52d91035f73acd
# ║  3e8da0996335ebc516bf81c2ef6b3f5a5d2efa4287f8ae8556c8877194e42c4817d9e90df1957efe2fae6986e80dc2d35e1635a8c2d2b064750d78565b47a825
# ║  d452975244c87ed16e73a46f987cd1d8c725e7255b5eb170864d0f6d4e877e387d0b2efbc3a95d67bd327d95f8d44035890c728d8c7b4bac4c9eb4ca221751db
# ║  05e416e31128f130d59c59fd749bcbbac916a7d20f0697fc5f819acc817ba05f828fba750b088c31f17d96a15cd9f41a575a6a8d6a614a913d1682a58b55e8cd
# ║  86e449db2e898071919b93015c4609ed9d4abfd7b79ddf383afd238ed2073e3fb8eb684f13c08a2b05c7d48d45f01a515b4f1e28548b559a057c07c1b0ba06b3
# ║  0af8a09a187ecfbb41d1f5f52ae037d6c43982f0b7530265176dc20234c29fef43b804be942480960a70227aada7568692ac7ce4e4ddd65c9fc2fbf3fde3f16e
# ║  185d3d28b3669bf56f8d56d3cc4d4b1876d73d373eb14c49097b9d033c6a757ddc2ff3992a3c1ba58fa27f273c4f008aeb088052173e9473c3b768215a125cc4
# ║  061f729f9a3dc7e842d9b6044b8f73ea9a566badf0379a4c23411c6ce247f166a046d589cdbafa000314f6fb3b1edef11fdda3f262be372535c4bb8ee1a37e66
# ║  fffea8b4e670eea5c8c4bc799a9887b2836d9ae9833bcf3e9c9f4cc62224e4b820a7bdc470382fdf23a03de2a565a1df5901fdb7e4ffec5a03e7a16b166c5dc1
# ║  25bbcd7a7a82f34c6c510231c000d7461ee93f4bd507ea41c01bfdbdbcf3855f0cdd6a2b97b8f27cbab48f28653be85a255aedb5599302fbeb204483aa7be3b3
# ║  231074d3e196c727c4a0283ae2c3eb05edcc52faf2632e62caa8e8187dda03f270df4b523f2c2e39e9cec1a9780c43c35d5782307bbffb662e66d231414dd13a
# ║  06e8649c360cdc0167d777919f52270c71d24b9ba954e8fa0bb61a8f64e51d8f55f436eb5000a6174c91c5849d2603904893c7ad1da0903934472db60fb2e7bb
# ║  350e98df138ec0c717e98f57ab6a887a338f03fa2b97acd56b6be1bb2d08cd72db1b7e2498742d8126991c76a889b73c0ccd62b2f822c01dcef2db6814fa2624
# ║  75ceb6da8e7321f6562b28c625176d69d494c284c8c4cb543caf8ebee22b04977ff3a3216a16cddaf3c9461671bb78a273eccda2499550a4d5e5d2fbdf641551
# ║  d4497b31109004f513a9adcce1888e2a25597272fbe19d71940141b26dc285242eb26de7a7d404ef68ea99dca8760c2cb27ab8fdb52d13165662a397054a7074
# ║  5e4f12bbb3cce5eb173d1ac2e08abdaa01a539a9f60d2e9d4538607279222714f23fe013ade92ed3a4f9084764ae0abb29ec1faf4d2c3b2b0961e2acfba07c40
# ║  d95e24c830315da0637e0cb4c3e2a4767972f119cde452463028e134465827a83a6ce6fa90e952fb14efc712f4da629cf96acbe29a7826e0caec3a9d87fb72bc
# ║  5b375c6b7c4f9370bc327a8fa4a508a2cb02c239f59b67dff726ec1c46e43a1c4cea800e90e9e444d446a87101048289c538ee71a34c9be3602294a3b97de860
# ║  a4aebdb2887a717210a5b5eabf1b17f03cb76da72817f49324d29d7e60d3dfc1e1f0a04220aefcea0c06e5d507522de2188b16eb44330da5ab56fe9c7d163095
# ║  f3815cbd1ae6c1ed60ee9e0ace0a7381cb17b90335a750c25cb57e722faefb7b2e64d6163fba0a8d40ee10402e0366040db043cf0f8559e5120ec949e2505317
# ║  e230f42e20ff402a7f2f6a0df02a2178dd3b313ae446cbafaf8c6e8f28491af22aa26e266d9ce29184859f714934e28e2fa722fc829933051e188565c2c80392
# ║  79c4832ad5f6948f99742ca9a4c6d004bd3f41e73f6435a664f45f31f927c088a03de53f8c3e6bc48d91ff6d714e5ab23a68dcc7ac66e290da70eab19f9a8052
# ║  56e7e9f2cae9c17edbc30969782bb5fdf443335f03de0b13d8a535de912b3f3864ce2f27d94b7dff4ef47243a86cb49b6f525a26072c69941665e3e18545864d
# ║  8c0c6dda28c9e86ceb4b768918782ffd270ef004be72a21cc27374d5a9e668e1ae8e47d492ef4285eb19666743bec4552e72407cd9fd45b2ff26f2d7fcc19796
# ║  653fbd67e0b4e9501ef0b3945af04acca2798639599350c91a2b954cc0887eb10e92409c4ead3aca9a384b5651a74ed1ebab4d6fe31db3cecb421edec09e0e15
# ║  2f1fa71c69e9d151fbebd60b3991b84f99a684bd0e396f10660e5bbe475ff102daa20d1b02697e98b706c13a505a91e4e6156d2b1391790f535c05ceb6716715
# ║  5bb5652e1428cbe5e91180e9b065b04d18df02ca2b5bd087845d02357240ac087f11bf960126c9be179161575af52a2038a1a92f1e314d0271b206be4264e929
# ║  89e18c4cc66445199e159407c94375bfad9eb2d6c6e74a4efdb2356ad4d4bbc1f81d5e3df86c3162e325c26d79df4b2091d4a8aab86fb525798397664af15562
# ║  26ef1741edd440924f8a94a2f02c1583c26fcec29073394d506a5062c367e33eeb610588fea09450446585bc9b978961b22c1dadf9f61d8e3592d57db1909540
# ║  14b7ad32eaee5d1621716b88b89cbe489877f2d9fcef4bb8e953aaba91e14f2c1e4cb5e8b31d841b396336c9b54ea9cc474c8d879c3e8719e9031c20b4e59e68
# ║  1bd1e521fd6790723035b5009ce302731784cdfe2d00fd39da0df93dac3354d7d63d08ae499ff4682cdca09a0a58d3ca7b904f94258b21753325f4f12bf2011c
# ║  2ed5525451abfa6214589d2b4598b3ec03cfda67124236755c5d0fc7ef9227048e143a73644a0b64d66b39f9ce3252fbd108bdcac58a92c567be20022acc2530
# ║  c70b154a452eafb95cfcb67e4d1258dc70a140ab32c6c182d2c73ca942d3f5b44469a4d41a8fa2f1ef74bbe77fbb90cb6fc1a078ed2c679dd8a32755e0262921
# ║  585f399286d1902fc73989234db14b42fe5f1995f6e830ee42ad2aa72a0bdb9f00e9c5a545b5459d2d8aeed4aee82b549db77d5dfa64b398f31979a98501b97b
# ║  6d59db3703c32ba20c4d8d5105f1bfcc8fdb5b94f63b48476d47ed123e8f60ed0d50338ffd47dd447366c804568bfba0f1aa2e3af7707eec3974d221cb0bd47d
# ║  2f01ace50e6dbf0c52c5d76c2a31fc9dc45ff22a9ba42d76c4c7fc516ff60f8ee2ae34c4ea78bbd8c5e9acafaa6ff8e7398488c290d83bb5c4524df3427e2b16
# ║  8c7ac44bcc448d21ad755426c77180d3b36d122dbcd77435805a144d63a1fbf7df001063ea784b2d04a7c3c2c280adb846411b8abc4f3043c7fa784ad1a15bb5
# ║  8443d065c882e6f7c146f584a41ae21d9c5f97fa44b19400e8f2b7b7e046af62e40b3ce64877a8c0c4b23333add36e2f4cdd1c32073efe53deabd448e202b1c0
# ║  c75e3cdfa7693e4635c9fa244db4308f3fbee369b3e16a28c2f2c885b13be750c7e4ed70287f6029724235f324da59f33899b2dd45e065a6df9d9d97df31098a
# ║  182b30315662668d9bcde009152a76a7bfe51d4c5c626f717a8a92a6dcf50614385f88d6e400040f171a405fc90818374d8ca51b274e539529494d7c7ea0acea
# ║  ebed0000000000000000000b121e252d333842
# ╚═══ 1 ═══╝
