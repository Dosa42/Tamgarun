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
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  f9d22a06122e5876d21ced9aa261faa1b2b288c7a8cf3a9d717439f3450c21d302c7ff85b6e9f08754d16cbfe6b9d288497552ebecc2dbba5f46d1ec9344ef0a
# ║
# ║  631110c917b8d702aced88711ac5fbb465149c6d832f3d1f49800ec439a6f041f8dbad495495b2d853994a9447fb70d9faef7dfabb71d83270959b6de24e8067
# ║  5891a590c35454dfc6433346f7dadfb43a6fdb41ea32126a41d171a8eac9f15e0b4a70af2803a0c191081d984807cae76464ca8a492315ac866a6eea94c36e7b
# ║  109cef0405daf51c032abaa8ae32a70d838d17993ff641000674d68f9ce51e8c8a99cb2cbaac769c31b9d934fa83f0e809864654561c07e5c0d9a04baf29e961
# ║  4dd37bc9f473f7310c4080547bd868eed790deb7253e6fcf48fe821bfee1d58ac581aade5f3a10e22fbe5b696d57fe8af5905ba5d7b51aca3f68fa8541733ab6
# ║  47c2ae8494239532528278feae9403010e28b3f8246cf8fc524f443f6802ab565c5b354e2faf1f8571c10c5a1092e60febc04066e1f79308aeeb0256f2f4219d
# ║  12a3526e30925df6e2e00d75d9ec5a73a79f700f9df3d043f3874f1bae9484317b326eed740bfc29fe5d2c3769551a20e36ffc619368f52036102879ca06b729
# ║  6738a2abfef984c282b12575e98a2eb8dde3419fa17a38ca8fb5f40c690dcd158c4e6f845c8a2686638f1e96ae5601edf931ebe5b2dc1f67df44c00620b12e60
# ║  50b0d554939b3cec450fb72231102d48a927e94ccf959c557983d60875febf3aee8461351c928e59f4d925754e29781b4b53885c35d2f3615d8917f66bc1a67e
# ║  f50f7821511ad75bfd0a0c95cc6faef6ace614a42513b5c57523bc6944d3be5e98f27649da21ede4e04b4dee144187b4dd858ac64d4e5d46acc60049dd26bf22
# ║  d2caf783d0e3da61f6a7866b34a89a1b02235047dd07404f31e7f209f82bccc9573f027168847f6282dea72d36e9b2eafd41f827ac19214262d829d6922d8b5a
# ║  747d17ee62939219fea1b24ca40d15050330429ad8bacbab01d817cc8aeee4e475968149a0197f19ca1e7df307f9228b5234d3e118b2a446bf71aff9ba2c38fb
# ║  72397de9e4cb2f57dbc250d4de7ffd019515b501de950b3104d4bc362fb14883dd050c7bf2e7b72b01c0b2fa421930070997ed1bc45245546814db4f27a24a92
# ║  3a164393b8fadd9b2a2f5aaaaa28a5c60c10a7200a9434b878426a1a51939c7e8a950994389aed5b06c3d27b0c72a7a64cbdfee78bfd6b5c8e1e414b1ef7d37f
# ║  9d8c1f1c4fad3c93c6dd47acb0b6e5860102759146b05014d688ea6e8dc405994703575a34a14d7ffc6f493c75352f51ec42ef30fb4cabc9f253fae366045092
# ║  80a69f7a395c77a202c29e4330ff210dd71d99aa1774205b16bcdaf40abe769e39691ba534f69d6398b3b32fc079f31615a8e661ee9de5aebd62ad4095066975
# ║  444a215c3ce9e1acc19d9d35042de73eb6e07866db8632e7620e9869e8243f88d01279535c6c6287650df3dd44fb957ad739467b4435d474fb6a47118ff2514b
# ║  a7acaa92cfc24f5a0520301bb15c71d369b9e02af27fbc78fccd5357581c0cfe25af016d755617461438da0eeb6a8de45cf4dfbff1eb5e2be72a5d7656d51250
# ║  e0d6164168be55459d6a3332d350d56dfde08ff526ecfb7b3bd3912ae29549f66d025adce5663ed8bcf1340e0c4e3d5a78fe2c7ddf7095fe5d41460dfa21a172
# ║  b8560602de3988ad09716b648b6fe287ccc3f31d842230162a805b7fb0614afa805fa2f25e3ca8458bce954c613c925d0c8d4151a46402cafb8f1ae71bf56921
# ║  b6ab5369b784162fe281d72ece606d925710882a9d4d886a3b7dc17251c659c78237ce9feb47f8791f1c8997a5a6b51a7772fc33b670b2a7ca1e2425e44ce774
# ║  dc96762e57159fd4d57a700933b04d89464466dd9b7dc37be6da2bf5165332cecb2a537e86b181eef0064c4024c0bc8fc0480aed9230fdc63eca46a68e4d46d7
# ║  dcd29c5ba96548372f2459b2411edef50151ab835ceeaa3e75bcf1de12478e2bce8ced1a44f08e899481e358c923c70ec9e6d3297db59e3fd4321214721eb672
# ║  9385e1f11a6423adeb0957bdfffc4899f3ecbb857b802830636ce4a18ac2375c4d0b5056077ac9e1d03cd2d3780735224c227a9725b689c949c9039ab30db045
# ║  381068fd0971a0dabf2cb0d1d7d432b260f2a8385c4b7c6b49016ded2e4d3c2490c74f82721d428e661d298bf0b0b6470596a2b06c3f38628209e31cadac25da
# ║  e3e14d915d9ffad11c44a93da71095b1de8b9c58702415758025f1c15090ecb5e23b717963936cc28ffcec9bf6f19b0945e73383f762c4101242d8ce011ad6a6
# ║  6181439bcd97fa962c24737d51578f9bde98fd6016a6ada7871b2c5ded3b079280076679f18687f831f803d4cad42f973cdb96e4306a32a7138b905ff112b45c
# ║  5c1f91a988f244d78d9b6d9b99e4b619c6175a4217854e6e34dcfddbca6f80f98fef3d44e7e4cf1609fc26407b40163d94f358eee5704c0550f131cbedfca20a
# ║  a4c9c0593b5f081b2036f04970444a6ec1189ee9a40abfb4d3d6981cda59ae0d37f52158ec9e9d2f8260f744ebf387c2012639cd5dc8698f7ad2ec6a224bfad6
# ║  5cfa23dcf7e78a6fa2259563a8bf074a40879ea85e77562efcdb1b2b24f1c7a45638b07cd58fe660051d8ff19e47d6d161547d2fc0d6ab69883cc81a56974b4f
# ║  0e21b5d3e956c838f4ffec7221b0dd841909d2a22904fcbe90620ceca0642943729a77b17d2355f17c49009569770592b58da12faace1df893eab6e485724ea3
# ║  f2068854ecaeaeddce684782f2bfa42a44edddca6550e69c15e273b06da8ab5640249f641b5483a632f684bfbd2731261e8b55fb867b585a5fe84aa7049bc430
# ║  39281347f5b5e2469fc14003139d027fb089ddf2ba993153ba3b1f16844b5e2f9eedcc8cfe38b31d3fff4014c5674cdaffe4e716f3dc94580c3b520ff3200915
# ║  9887b8bc892bed59b2b22f5f82d50b9687af68b36cc7c394aa423d2b038a28c7aa510e46c53ca150615527424870954e1bc9f3785c66f34abec995efc99db5c1
# ║  aea170dc6bac869d3c6a05ac2e23b713c7bfe48f2d67a11d036ae4ff1543dc3957da742d47d2edbfe316c52f4b69b98e4177781c3fae30f4bbaf3e02c3b36c37
# ║  f2bebadcc0abc016178c7e9f1fccf30a5944c7e8eb195fd49622cd016dfd6c04a2ccc30e243b910f0deac54bdbf0fdc79db98ea22e6298ff6c47e3ed79cb28af
# ║  a12624aebc0d3f403f57c77210c27b25ffe6f287057a0a46b01af5891b7ff8ee0c49f3713a3e16810603d37e6de6925f8fb7a35c83f1801a0758714a5c40d5ee
# ║  39b857d88bccef6321020a2d9ce91586f269eac22a09e85843ec367df88074afec0ee5581a84544512fe579c810c05e8ef9e794384c68d000cf944cf85f2b5a5
# ║  01601573bb42c1d10222d9d937eb7892f4ec0550c6f07a7b79287b9e1a590fc57909ddf064dfb130d5f1ee7511381a670c503301918380b27a228d9077e3a5eb
# ║  64355ebac4a812095fed7ea2108376a247b1ae7b82798244768a51d727b1b1e2a4a8eec683b6610b7437733c2b5ebdd7fe6efe88cd2ec92154b4cdffebe080fb
# ║  486c6ee5d3e7951f4868eb229c6c156338a4ee83a9ec784d180fee598cf2feb45f316ecb4010a4a05b91a317bca922b876f129eb0e9a05ba26e18b606d842f8b
# ║  0a85676157a9070cf32278617eea728b4921c5db7fc6187bec26b8040c73bab23756f7a8bf5c6c5b140f0bf96ddd0a07472157dbebb9da8d30137baef557a5fa
# ║  73c3e0edec74ac28cf536922c3eb93cf0dc33b03ee57da7d7d8dba143d74bd53f53b66a3f1c69e12889b36602588274211e6e270b7c89743ad0fc7fc56960cef
# ║  fd5b2cb09ce012c99363466784018e3b890bece799a4950ee7c70630d5e63c42a905da72030cb7b6059673a94b832af5272973225b74b201de8073c83fe0fb64
# ║  b529a5fa2fb6027b5ce5650ef1827e5e6dca47ec16442def6f0089a56f6a537f45400370afd584b419b450aa6fa5ce03145519f3af2037da5f2c2861d6dc6631
# ║  022b55b3365a6c9612c5587141fb65d222b58980924ff7d62189b7d50cac5dab833ffdbf41fa5aa89c1b1703030a8f7dd2b407292485f459a02f23737a365459
# ║  66b85d2067e67debc8aec61b8b01fd998b93db8243554c9459281248f4f43cdf41d37ed22ec2ddb52c75c31dd95ba9f840397860d7cc976236bcbd6dd9076f6d
# ║  84eb49df4b19cb4c17eace3abfa00d15bad3245a940d155264b13e5fa658526a55940bce39551ea67e3afdda1fbb9e30c5c0ae7d5c8d486db80c1e7e0cd38500
# ║  395a211d23abda3498cf5189be557e1e7ad44b549dbb54e2068eb78ead1f6df648d9a73515cb26f2a55cc8cf352ee321e19e0867e62d05f3076829bbc40f285c
# ║  f969a95d9cd584d5a2279fdda9282596a00ae3999381e8692df529e9e6cc9b79bad13cca8af151e94d0a5ff4ea8bd71e26e53df3fe28221612b5dbfa50e4b98d
# ║  d7dd504fb1c25b09878cf4e99ce3014dd4136a177f0895ed045dc69d3e0b787b4c6aaff8681777597e7068b9c4dc33c43955a2c1b7279eff78c7721e700cd7be
# ║  9ce5ebb8951d030931619be6d789fc2dc1e1d659bd01a2bfb77fbe5969a066aba0838ef579cb47d3d13c4ff0a51039fe6faa0ba8410af7237dab8dadb17e49d6
# ║  55ead4f3f35b24808eebe6e3e8d4309d04b6967f474d7fad9d90a4d5ae3b4c6e540dc7a3ede771f46a29eaea6fa016bebabcdf5c4aad285cf1250a0415d4ee43
# ║  98d72f0c996ec74a6e9ef2ef7ae7681f5c93a1c0f29ab2ecf51135ef5f90f8ee3cbbef88cc1bd1ff32d7bf3353a76da317f17d40aea46e8306bcb13891301a51
# ║  b363875f101ab53372523f06faee07f783cab012562183c6e101cff6c9d652f07869ea31c1c77ca65e61f72fa67bd595cdeceef096d6cc4712c736b4c7dae2c0
# ║  7d4b928810c05963f95e8e6f345feb9ac2ed0c0e3bc0bcfe36b660a279c5989facdf5dc802c40eaadb0256d5d19de854c655b2c6cc4acfaba934db84b5c33bbd
# ║  8615f4de9a25b5042bd3a93e299b4d72e346c94233cf8e170caac2da32a3d26dee558748c634b34762fee1d72baa75d8e19523611e111dd4198c9b852436a21f
# ║  468f714c932a6d3741a75ad9c0112cadc0fca1bf3fbac505f955ed5675b2a98909e022922b7d7747d6dfdba261e83dd4db02da7d49bbdced93d85c05a7800fb6
# ║  2e3405b14b5ef4f5fc0aeff395d912c3e86c233cd6202ae2b2d085d680d1bd3330e53c9dc42343e60a17f13468bc1abdc51a1b150dc3a7012f3b149a59a33a44
# ║  ad8a5d808b66977b6b9d305740aff6a4e7c40bb9f77283ea32d4258fad93a038b7ce3521dab1e5a6ff453cb24cb6a78e620c2e07f17ff81529e0b2fe1281e65a
# ║  0d471a7dbbb97385be43ce04042bde6b8e1fe0608090651bcb880b5e23830e9d5a8c52758d24c9f4096c82c177de204e78559eb7a2925a235a5c7e5ab234e41b
# ║  f88fa60e0af58feab23329a62de9ca08a88ae7bd3dfe9df031e9cf7c3e406ebb0382472f980aae98566297411960ced16a873c7ec16f4372e22933d01edf0d05
# ║  d2395ea2536771e663471015b9403f72dc9d35336e5b83e5cfd2e0cb4e3f96e4af42d90d53582a3763cbdf14b67e1d8862cc66e1834a659ae2c73fdc9e0416bc
# ║  6dab485b801599dcae1546e52d321a5066dbafdbb5f663d2800332614bdc0f60fb98234a2869bbb10f86cedd3ccb2789c575cb5411802e02376d1565134ab882
# ║  846864ec3ea11fb277225e80e5dd094766ec5560a37643438e88d30356daa95488a7a5c48d08594889d6006adf3867be48ad09235297a5c2e5bc1d854bfdd0e0
# ║  979e0aac84bda23614bf37beb579eec8737af873ec8ab8501ad70c72cf642048ba917e02e4dda067dac0d6d61b23ef809ac8b670989dd9bc2fbe6376853b0c5d
# ║  bd53f490e162f126c4c6858994a7e63800c9aef15c703a71a59a72fc1079ea31a61f4cb1baedaa3c77dc7a106e376e460a8670c7d7ad621085a2366a40a4bd00
# ║  262761b1379afeea1a368e133b0ecb38c1f229f7c3e91c870b20f8ac43e94704a34279229f1b809143eefc87276e5cd263b2b4c6c30e3c4f6b31bb21e74f35c3
# ║  cc4ea462a9877d8d6b53f0d3dbfb35405b3bd8ef4209c7c173caa93ad2a41a2c89fa9a3a6959454dce3abd4a4b77766459e958b6104a70f323fa75ededb3b7e5
# ║  810ce6d5af0a77ded68a59d625159fe6c3ff685a658b970c317775e02cda8ac86b5a7f6394aa1d2e318a9560f2d482f981902ebd48525a741bc96dba504af7c6
# ║  67b872b2b2ff69bf40ce2f5a28e1de53a196afedf3dc20dfd0c0877074e4e241564bca65ba8a8a64cf720b4942bb0e2b11edaa3a0575b52e86cd48ac8b6b9e04
# ║  fb07f4214811cb0e9350e0d09775da733923771dd7ec1d4f305801858fb64b152f998a491cc646f388d6b02f1c3159a699286965950e2397ec5c75b19354dc9a
# ║  1e3c83999eb9db37c7d34389b4c6e6e7ea05101c7592c1d2d61f565e666c8187a6cde3ed29398ba4a9bce2f712c5dcdf3059616e818ec6d80000000000000000
# ║  0000000000000000000000070a1119242c3038
# ╚═══ 1 ═══╝
