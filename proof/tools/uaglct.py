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
  branch    a conditional branch on a secret. RECORDED lists the two that primitives.s contains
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
# branches on a secret in primitives.s: the correction of the low part of w, the hint bit
RECORDED = {("mldsa65_decompose", "B.LE", ("num", 4190208)), ("mldsa65_make_hint", "B.EQ", ("LDRSW", ("slot", 24)))}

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
    branches = {(f, c.fn[f][0][i][0], c.fn[f][0][i][2]) for f, i in c.sites.get("branch", set())}
    return 1 if set(c.sites) - {"multiply", "declassified", "branch"} or branches - RECORDED else 0

if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except u.Refuse as e:
        sys.exit(f"uaglct: refused: {e}")

# ╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
# ║  dosya ─ uaglct.py ◇
# ║  kapsam ─ 25438 bayt ◇
# ║  tarih ─ 2026-12-28 ◇
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  9730b3a6fb7807868bcb6a7dd46562f0b0916becb5583f9c279a0ad67d027f8504c721e3e8bc00a6a02b51387f2fd5375decdf6f5819713fe6c1cdefcbeceb03
# ║
# ║  0152f7b18f8cd76da4b4ffcdf2eddf0ea63ffb10d63c7bda7baff76e845bd186931f3aba49dbfd23a939da22e8c07c0d61ca975327b6a9270dfaf90258ee9778
# ║  207b8265d41f1a2fe3b4ae2bcb0a6f272f246cd568c0dfa5c4713c7db953baa7687ef0b261189eb85e5f620c46b2178c12fee596e6e9b7d8755f74ed58312ff0
# ║  d38bacaba429475303adc89b121eff64095328009eab62b6edbd1798002126563d0b3f455f9fc00e551603d1afc97cf84413be3dbd34ce29e0418bfb402077d1
# ║  23bb0ee6435b8d2b91f680b05e525b82d36518076e83953c5648281be47dde7a3efd848c875cdbf469b3028b9c4e417ac17e04fd3d5704674e567833f1373f82
# ║  907d444b01837bd4d4624a3461ed327bfce676b09e168bc23bca17771c488d53e3b1b9840b47c51c72ba8781c9c415e9d8ffd5e4800ec1b00c3c7e7d3d9098d9
# ║  11a055590e955e9c8369adac4a2de39dbe5f6f03deaeace9d3020f06938be2a9e8d286025662774a86ecf067ce2bca1ed22ec430e01955fcd821c6879e5d096d
# ║  da62bdd0b82d4ab1e13967ead948e3071958d0c466acf66bd5748d3780de0407048c100dd323e12a3a4e5fe0d7069bd420aacab1777123e6b95cc866a6a31237
# ║  3b567d63d14248c99aa027361f3da79d8179ef17d99f147e610129cefaa931e9bc31fa99ea40119001c51fa4b2b46bf25aac07f23fa3efb9a4a1da94f5cfd799
# ║  1aeb83c734b1e01c1f6ab009817381eaf697aad9780621fb8dba70b0d943d55ca0e145583c92ba7f2fbe75b7298787d62d7d7682adbbee4b9366b90f7ec912fd
# ║  adf499ae2a63fb8b474c5ad3e449a89cd166e912130681108e4d92e17f8e4b9e394585189dc1aebef946a31d96f4ee6c41012e191882b9006bfd6c73df4ac983
# ║  e5cca17227bc9337c1f2b3853ed3dbe6fadefe399da2d906ad4bd8050ed7865e5195ea5014c6ddde0776c95a71c59e7d3f26415cf9f82c1f50d23217bd07a37f
# ║  bd7193187be357866fdad95a98c6acfaa4640aad21190486eee5ceaacaf203d08db1f350874a15812e35cdf45d7dda83be648629bcd73d0b45b63ea698103557
# ║  f91e488f2b730918e07d09c359c1fc2c7ab0943a57440a135d6cbf28ad0c8fadb246aa132aa89bd6a468e2e1a4e5f472853b107bd1a6082847cf832738933145
# ║  72644d20c432316a0610eecff1b71aa0f6b18c4b2dc79693845f28e4d8e5a855be7517f6ab4f97435d7dede3dd5e54066859f76975e963ad11396b95e17b80af
# ║  6d2ba5c3d4cf5f793d06cdb55be3bddc01f4f3c10108165ddf12821b3b2dc647048c30aca405ad000f94b49c77639c33808b84463e1078881142a995f62f6512
# ║  2a018fd1dabab7db4662249ad37d70d9bd33ed037900912405cf76ad591db7bfbe9ab22c1460d28900eb41b28a8dab7c506fae346d39090ccde5b2f0e22d7a75
# ║  c6c202a1d34bc2cc8a8a3a37b5e73c643b17def47429575d424f2f1710a6c48fd589c01f5b4be7497c66be70be9663f89a04d3b0bce0c62338b429cc08bed35f
# ║  6b72d4938c07eb271540956466cba85a12c73e4309c85f24a2059e4c43745b0c0af5f8621768d3f9481c72d2591fab32c36063405db20f71708ec50b9d26b3b6
# ║  15ead362403736de008506da0d1ae736fe9e42e078b77146d2fefc6d5dd1694c7d9d7c988128db3ec0c1061594b9d57557d2368ba567b7de6b1088f05926b27b
# ║  a6a8bd7817a4d17f288e2ef5b1d69ce422222152003693e9e2bb7783d360e3e0bdea047048a223b97db4f5f30e2bd20da3c0120bce69ed4062e9011a463842e1
# ║  44652aab05f460b4eea34774b8c5f01c519752cab8ea2d2e4aa9427186ed65cd70d5862740a37f57cc9e6d7950c2ea7f90e265baa26e809458a546b6606f730b
# ║  3d2d9c52fcb6dab012e119a887d9c066f2aa6568ff27aea22c62822c5cd785c44b765d84933f7dc67f20397550702068773dfa2039f552330fbb9a8f98dcd66b
# ║  19a15bd79b8d09d2f572dee9a53cab9a91a5e6891c0c3ecb41e094f4682d9ca9afdc9173710de776990c4f53e04831c19aa06dffbb0741c74c1021c8394d8d91
# ║  6c0596b36a29449fdadbd9211dcd3597769461b257c449dfa93f486afba733641a58a7ff498556f96aeeea30605c353831f7dd8ca110d7871141f3fd1b284c06
# ║  7fbea54b7a7f6ba45afb57921e71e11e569abf0e6d4212fb489697e1ea3d5639a3ddc524a3792b484d678c3ab313349959f7343703f5affcdff68ba0dcf86690
# ║  b7c40df4c35c45f87763b276a9999134cae26c671acc253ef2098005e3a10144bc80afc784ac63ba5de9828bce2d70ed75de4a58bf8c3181f89bc01fa4a4b933
# ║  58bdc9a2d5276ad52e173cc284493a0066dd994a856bdc8168e4f74650cd6465cc2376146fe4285db35fe88bacff0db0a322c20b16c5c31e961229ee978c54a8
# ║  4c216b15bd683d61178734469b38a88d0e4e130147ce9fe4d5d9b34a57acfc12d144b5290c279b07c057684e366c8c7d0aa1511391b3b70f55791d3dba8b054a
# ║  d3806e44d483317a1d59728cfc4aea120389e8bfca63971abb3fb6aa1f8a83c34efe8087c1d739ac2f64fee159f3e0dace3ca0ba9b84888e61f41fc7c793931e
# ║  1c30db011ac739b5496336e62af523347421167f1991bcebfe262e245e74f18f43eb50301e667dda30bdd788cc7489f71b191c7db7ba6ef82ef3d4a3476dfa2b
# ║  b10284822555b9dae3899a0ee868cf66d3835003b9702e419a029c469aa6d0d36dbd2a4e8403a211367db30b304de63a53b2862e91a09c75571b860b80507072
# ║  dd0aaf8c7fc7e353a2faf1af9d28db238100931d3841fa35e2654a828c7b55efa9ece9601e12ee2b566439dc1dab738fdbd64a2318abf25967f9b3c0cfd41db0
# ║  d27b1b09c044d8d2afd95057477614f3021d1828710f16f3fd23186637a609e43c249416dafaa10dab96a3edc18c5474837acd6c43d23e6ef8e92656c4bb6091
# ║  292308c43caf4b581150d36412901bd98701832515b615ed81e3c1a641ec454df81173f5ee0a7951a7f097f32d06e407f8106ad55afa73d030a1b28de8d68101
# ║  e3d91a533ee043fbc475916a205f64594b6847cecea13883c5a8a84b0fb87b4279a349f957f416e1ba31be0bfee001afe44950bda3e220e75cc57c3c1fc3c296
# ║  19246880fb2592da50b6717eb3cb676bd3c194b582a36354adc63aa702826f95771058fe463ca2dc7105d74cc5847ba620a362aae91e9c1279962e6b3d241af6
# ║  a5dd8a7694666af78c960fdf71beabc172407e4ad6f7c4f1597300b2a65038cc724c843ebebdd52cb4b19489f21253d175348aabfba0a0b2dda52fcd2f188b0d
# ║  bbd926839d237a55206e2c14f6ddb12f828969ffabe3c471f5064fb91ddcf1b5199210a0f6ed10ac5953f6ff81f580436e91d1ca86b007b958f43a5b760820ad
# ║  8309f222beda8f7e4d4ff875af7a19b523ebdcf61608aaac1098349a722b3d9ffe77c5744a086df3904a23bb505cdd4d56bdc1589959d95101e890c419c8d86b
# ║  2e80c4989c397ce4c6d58f226799760b89a0ca7cf70869ae0986c1012e83be495266b084eb3a34346a8d30bb806f13d19ee1ed565dc8b2f93e466bd8883cac20
# ║  bb58d41f7e336d9ddd6e1b97944aba92a8debf4d526a4267a81c1d0362eec709e49cabcce815e0736f3edad47b5f3a4419619fe3be2c479028174526ba089cfc
# ║  883d22e5b404b291e23a6dd93fde61e5168534e6e83b32a908953144d1e264a9c380cc32a159ffd66a7abca88e6f4e5f31ea66cfac7f00f2f1093e2e90d33a5e
# ║  e45e07cc7046b1655ed8daa08cb922b8229670c6d99ca37dc59d11d28bee631d4fc2cbc3aafb9cf6c1fd8b6d665fe7a0109b31ecb94ee12978e48c827da2040d
# ║  ba96982bcd9d0e374ef2f8b1d1148db82bf2643c1d1c4db2ba29d88984bb4a95f7ae03632a9a457d8909b07280525a76585afd289e26d7cba31379deda5491f4
# ║  47eefda14fa5ef02306be0f29791c40e914ff67d5575d289390d93f2665afa32f43d3df72648aea0d011ebccf696db88e95f02ff6cd441d187676600da668804
# ║  b9ab95a90ff4a3b26c7cee06c4fbdce709842bd9fff3ceef743e47d375ffe023743091c462f85719f96877963da2b6f5db4dc46e9b059443d2fcf8e27dc01630
# ║  b7c4db9fd0860a4e3ffaf44fe613ff6488368ff88976a1aa404d9d6000595aed5f822376d894552899c25f5be9636c967c636fa05497efdce8a7f5151a6faa13
# ║  26ede37943fef89b0552258c2fb18bbc5fcd272d69b471cf03fe5885a8b0d5228695f5d0a9f1e67b398f9b33ec3bb836df8be795d25d65fa74e4f200f926ef5e
# ║  9e1b337fd9952098cbbdfe09ab50efbf4448d9d5e06ccad5a72ac408333a0a5d3bb78874c64d109de18b182406653468dae4714cb8457b4b7b8fa85923d2659c
# ║  8f38d394e697224f15d6bf251a74e94cf60b3224b9deb679590f2ffaeb04e70069ac2755369ffe748f4d46c5b54436cd54aaab1142eead74361b5d5c8e57edc7
# ║  3043c1b915c41f08aa1b398e8bd508836496da0ae3619330c2b7ac413a2f6fb11cfc18f126e88394e2754ab2de12460672612a044be5a6566d51c37bd68ede43
# ║  1ed67d80233f3286e3cc04deba6390839ee37c1d49402cfe97e5b46e1eeb1cafb56cbeb4aee7713ddd7ab090caa44c0192ffb171ed3989a400e303fdbe509b4b
# ║  3584c3ecd1681d6694c5981c4d1005350dce6ec014477dc35402bd46998638461b49596b2efb89dac917433f5f54796ec7f26242ce9eca31ac57bf861bdf1fff
# ║  6ddef9f60765779c449ff948f09f710fdd161b9ddb692a02cee45f80cbe44752620d6335154857ae52eaaa045be325a5d669ef986f038646adf2924ab6a7f278
# ║  7ac32224024df0e4b956b4081d96c701658922ad2c885c6d36486cc79eceb9f0617260049e3dc3972739f12299be10e61a7fae59f1bfecf7c6f2c9081fba540e
# ║  9ee1dd2e8dca4a17682d1df6888ac7af987982cd2e0990a582391d73089c89219026805a02674b9353ad8b9e99ebc1f7281171f99795e345e3e147fec315cdd6
# ║  296fa0c0ffdfbffeabaa4718749059d000f905c96e0dc9672d252b5853f9cfd2be9025dffff404f099c1f774d52f3c7d925947acc1f96486e41ce7ff01253de2
# ║  5afa097d4a9fbe99bb7326594cc75e7760661426aa4aa9ae78ffabba0a7bba6d3cc151f119a207bface06877c03abab0f735d802bfa467eeca6a4bf73aa037f1
# ║  34adb114fe7c229c4805a7dcf0d45e0e00436238827508ff21f2004c4d5fa9e80bb47026b1c34dc2c14ab16260581eaafd0d19ea7f657585b2756dc6dc0ace56
# ║  cfa8c1474f6c888a8188ba1f0fa846dfc759f3ea74343304edfc5dd5e8b2641c0ddfe4f6815f574e8a35e27b5986d4e533a36d3ae7d42387fd4d65a115e00758
# ║  d50c5a4f35cf7d5ed9e70f66853962b331cea6975e61a2ddea620e9e0614ec20848f2c4ce702661c42a46cd6d5d44f55e54504e729be2a01332885391382b929
# ║  1c1b492739ca40c5c520373dc40da91457621ae0e7f783fa5014a56363702f4ac36a349cb315de9ab82192c8fa80c1d00e6147b4c4c3d8f5f0aa6bcaf69cd467
# ║  c7ff56a729cd675696afd84e458e4301da8ef6ef48320aebf2029a20bb25afb76acc4cd5cbbb23bc75239f21893d2037cd17336441454c0fc670cd3358f61ffa
# ║  ad849a8773b2d35c85e9939fe000b7cd65a1e45fb9534d78e0cb7f445fe9f493587fb16bbcfb90b4cc773d0323a977bf06b5d094f216ea54af8dd1c5fdd0562f
# ║  7fa514a767e431c808b1f46436bb099892dbdc68e899d9b9b00ffb22a027a3a2a2970427351c127fe3ae0e6bcc78b520d4f9e297a4b28bdda64c81ae487d21e3
# ║  28637eb87b0b1b86ff3f96c40008083958fd1486859c517f20939c5cc67412ee26e82f49669960b92b564a24c3675ba2e9103cdb6e8abccdbe4f5c3b7dc72f8d
# ║  cf95c35d3479718283d705ce4b5beae76dd70c36cc5079a7dcddf06cf8dcd8580e79a388e30d4ad6b48f6c75dc5e5f09ec526aab0636bc72a7b3ee3db89abcd1
# ║  fa68158e28ba5891515b7a8a458902839ee38400c3217220839ca6b3a3f47499754494196804f990fef7bfba6d43a3e9186112216a3402372992aec3f8753460
# ║  af97b0b58f0ef5a688ed1d3669be0f20c565c59179f5111a75c3755921e3f6e024d5d8f52ee9afd7bdaf6c219f906a7d61ff7f30f743697cf5986b6c94f40dd4
# ║  cb371d14c462f84f6e590c07434bdace6d8db31aeb972a8e8e60c6331a5ec0005c345decfcf43d1358a05fd9934914632020672fc417118dc4e5ec346ee1936c
# ║  0c8ebc357aa10283218e4b02b6fab8923223416e9dd5c16c93e270d4f4f5990060069cbd75458b30f8a1e4725eb139abfe5814622235b0f9e89c912f6cf60e48
# ║  030d1e2c4382f809687173999bbf0a0b1e797e8a949efd7d85c4d6fbfc0d104250515f719aa9aec7d6494a4f5b8e98e901108c94969dadb1deecf30000000000
# ║  0000000000000000000000070e171d2529303b
# ╚═══ 1 ═══╝
