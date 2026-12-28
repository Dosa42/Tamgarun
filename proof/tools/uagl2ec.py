#!/usr/bin/env python3
# UAGL ─ uagl2ec.py
#
# Copyright (c) 2026 Samet Doğan
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
# Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
# Commercial use needs a separate licence from Samet Doğan.

"""uagl2ec: translate UAGL functions into an EasyCrypt module.

Accepted input; anything else is an error:
  globals   · NAME ─ U64[N] | U32[N] | INT32[N] ─ { v, v, ... } ◇   read-only tables
            · NAME ─ U64 | U32 | INT64 | INT32 ─ v ◇                read-only constants
            · NAME ─ Struct | Struct[N] | U8[N] | U64[N] ─ 0 ◇      writable, kept in memory; also a scalar
                                              that a function assigns. The address of the first one in
                                              .data is unspecified, the others follow at the distances
                                              of the assembly
  structs   □ Name ═╗ ║ field ─ U64[N] | U8[N] | INT32[N] | Struct[N] | U32 | Struct ... ╚═══ k ═══╝
  functions △ f ○ p ─ T ─ ... ─ RET ═╗ ... ╚═══ 1 ═══╝
            params U32, U64, INT64, INT32, S32, @INT32, @U8, @Struct;
            RET U32, U64, INT64, INT32, S32, VOID
  statements
            · v ─ U8|U32|U64|INT64|INT32|S32 ─ expr ◇     · a ─ U64[N] ─ 0 ◇
            · b ─ U8[N] | INT32[N] ─ 0 ◇  · s ─ Struct ─ 0 ◇   kept in memory, in the stack frame,
                                              like an INT32 local v whose address &v is an argument
            · a ─ Struct[N] ─ 0 ◇             the same; a is used only as &a[e]
            · p ─ @U8 ─ &s ─ △ f[0] ◇        the bytes f of the struct s; p is not assigned
            · p ─ @Struct ─ 0 ◇               p ─ q ─ △ field[e] ◇ is then its only form of
                                              assignment and precedes every use
            place ─ expr ◇                    place: v | a[e] | p ─ △ field ─ △ field[e]
            v ─ f ○ arg ─ arg ◇               a callee with stores as the whole right-hand side, or
                                              as an operand after which only locals were read
            p ─ &a[e] ◇                       address of an element of an INT32 or U8 region; p may
                                              point into different regions one after the other
            f ○ arg ─ arg ◇                  a pointer argument may be p, &a[e], &s, &v,
                                              &p ─ △ field ─ △ field[e] or, for an element of
                                              an array of structs, p ─ △ field[e] and &a[e]; p may
                                              be a local or global struct s. A struct whose only
                                              field is Struct[K] is also accepted as K elements of
                                              an array of structs
            __memcpy ○ dst ─ src ─ N ◇       __memset ○ dst ─ n ─ N ◇   N: number or scalar
            ⁿ e < e ═╗ ... ╚═══ k ═══╝        also >, >= and !=
            Φ e != e ═╗ ... ╚═══ k ═══╝       also written e ╱ e; e == e, e < e, e <= e, e > e, e >= e, and
            ▽ ═╗ ... ╚═══ k ═══╝              (cond) ∧ (cond); the ▽ block is optional; array elements
                                              only in a condition without ∧
            → expr ◇                          last statement of the function or of a Φ block without
                                              ▽: the rest of the enclosing block is then the else
                                              part, and a flag ends the blocks and loops around it
  expressions
            | ^ & << >> + - * / %  (precedence low to high, left-associative), ~e, -e, (e),
            numbers, v, a[e], p ─ △ field ─ △ field[e], f ○ arg ─ arg ...  (callee without stores)

  --asm FILE.s         assembler output of the same source. Every function is executed
                       symbolically: each store, call, branch, label and return becomes an
                       event whose operands are terms over the stack slots. The event list
                       must equal the one of the source, and the data of the tables the
                       values of the source. The kind of every `>>` (LSR or ASR) and of every
                       `*` (MUL, SMULL or UMULL) is read from the assembly.
  --region [F.]P=SIZE  element count of @INT32 or @U8 parameter P (of function F); SIZE is a sum of
                       N, N*K, N*K*L with K, L U32 or U64 parameters. Every index is checked against it.
                       The argument for K is a number, a scalar, a constant or a sum or
                       difference of these.
  --use FILE.M=F,...   functions that are called and modelled in module M of FILE.ec
  --at G,...=FILE.G0   the writable objects G are placed relative to the object G0 of FILE.ec

usage: uagl2ec.py SRC.uagl[.md] OUT.ec MODULE FUNC [FUNC...] [--asm FILE.s] [--region ...] [--use ...] [--at ...]
"""
import hashlib, re, sys

VERSION = "uagl2ec 0.17"
OWN = {80}               # array sizes that libjade has no file for: theories/ArrayN.ec

class Refuse(Exception):
    pass

def refuse(msg, line=None):
    raise Refuse(f"line {line}: {msg}" if line else msg)

# ----------------------------------------------------------------- lexing
DASH, TRI, CALL, END, LOOP, OPEN = "\u2500", "\u25b3", "\u25cb", "\u25c7", "\u207f", "\u2550\u2557"
COND = "\u03a6"
NE = "\u2571"
TOK = re.compile(r"\s*(0x[0-9A-Fa-f]+|\d+|[A-Za-z_][A-Za-z0-9_]*|<<|>>|!=|==|>=|<=|[-+*/%^&|~()\[\]<>]|" + NE + "|"
                 + DASH + "|" + TRI + "|" + CALL + "|" + END + ")")

def tokens(s, line):
    out, pos = [], 0
    s = s.rstrip()
    while pos < len(s):
        m = TOK.match(s, pos)
        if not m:
            if s[pos:].strip() == "":
                break
            refuse(f"unknown symbol {s[pos:pos+8]!r}", line)
        out.append("!=" if m.group(1) == NE else m.group(1)); pos = m.end()
    return out

def strip_comments(text):
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            if j < 0:
                refuse("unterminated comment")
            out.append("\n" * text.count("\n", i, j + 2)); i = j + 2
        else:
            out.append(text[i]); i += 1
    return "".join(out)

def body_text(line):
    return re.sub(r"^[\s\u2551]+", "", line).strip()

# ----------------------------------------------------------------- expressions
PREC = {"|": 1, "^": 2, "&": 3, "<<": 4, ">>": 4, "+": 5, "-": 5, "*": 6, "/": 6, "%": 6}

class P:
    def __init__(self, toks, line):
        self.t, self.i, self.line = toks, 0, line
    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None
    def take(self, want=None):
        tok = self.peek()
        if tok is None or (want is not None and tok != want):
            refuse(f"expected {want!r}, found {tok!r}", self.line)
        self.i += 1
        return tok

    def expr(self, minp=1, stop=()):
        lhs = self.unary(stop)
        while True:
            op = self.peek()
            if op not in PREC or PREC[op] < minp:
                return lhs
            self.take()
            rhs = self.expr(PREC[op] + 1, stop)
            lhs = ("bin", op, lhs, rhs)

    def unary(self, stop):
        if self.peek() == "~":
            self.take(); return ("not", self.unary(stop))
        if self.peek() == "-" and re.fullmatch(r"\d+", self.peek(1) or ""):
            self.take(); return ("num", -int(self.take()))
        if self.peek() == "-":
            self.take(); return ("neg", self.unary(stop))
        if self.peek() == "&":
            self.take(); name = self.take(); path = self.path(); idx = None
            if self.peek() == "[":
                self.take("["); idx = self.expr(1, ("]",)); self.take("]")
            return ("fieldaddr", name, path, idx) if path else ("addr", name, idx)
        return self.primary(stop)

    def path(self):
        """─ △ field ─ △ field ..."""
        fs = []
        while self.peek() == DASH and self.peek(1) == TRI:
            self.take(); self.take(); fs.append(self.take())
        return tuple(fs)

    def index(self):
        if self.peek() != "[":
            return None
        self.take("["); idx = self.expr(1, ("]",)); self.take("]")
        return idx

    def primary(self, stop):
        tok = self.peek()
        if tok is None:
            refuse("expression ends early", self.line)
        if tok == "(":
            self.take(); e = self.expr(1, (")", END))
            if self.peek() == END and e[0] == "field":
                self.take()
            self.take(")"); return e
        if re.fullmatch(r"0x[0-9A-Fa-f]+|\d+", tok):
            self.take(); return ("num", int(tok, 0))
        if not re.fullmatch(r"[A-Za-z_]\w*", tok):
            refuse(f"unexpected {tok!r}", self.line)
        name = self.take()
        if self.peek() == CALL:
            self.take()
            if self.peek() == END or self.peek() is None:
                if self.peek():
                    self.take()
                return ("call", name, [])
            args = [self.expr(1, stop + (DASH, END))]
            while self.peek() == DASH and self.peek(1) != TRI:
                self.take(); args.append(self.expr(1, stop + (DASH, END)))
            if self.peek() == END:
                self.take()          # ◇ closes the argument list
            return ("call", name, args)
        path = self.path()
        if path:
            return ("field", name, path, self.index())
        if self.peek() == "[":
            self.take(); idx = self.expr(1, ("]",)); self.take("]")
            return ("index", name, idx)
        return ("var", name)

def parse_place(p):
    name = p.take()
    if not re.fullmatch(r"[A-Za-z_]\w*", name):
        refuse(f"bad assignment target {name!r}", p.line)
    path = p.path()
    if path:
        return ("field", name, path, p.index())
    if p.peek() == "[":
        p.take(); idx = p.expr(1, ("]",)); p.take("]")
        return ("index", name, idx)
    return ("var", name)

# ----------------------------------------------------------------- source model
def parse_source(text):
    lines = strip_comments(text).split("\n")
    glob, structs, funcs, i = {}, {}, {}, 0
    while i < len(lines):
        raw = lines[i]; s = raw.strip(); ln = i + 1
        m = re.match(r"\u00b7\s*(\w+)\s*" + DASH + r"\s*(U64|U32|INT32)\[(\d+)\]\s*" + DASH + r"\s*\{(.*)$", s)
        if m:
            name, ty, n, rest = m.group(1), m.group(2), int(m.group(3)), m.group(4)
            buf = rest
            while "}" not in buf:
                i += 1; buf += " " + body_text(lines[i])
            vals = [int(v, 0) for v in buf.split("}")[0].replace(",", " ").split()]
            if len(vals) != n:
                refuse(f"{name}: {len(vals)} values for [{n}]", ln)
            glob[name] = (ty, n, vals); i += 1; continue
        m = re.fullmatch(r"\u00b7\s*(\w+)\s*" + DASH + r"\s*(U64|U32|INT64|INT32|S32)\s*" + DASH + r"\s*(-?\w+)\s*" + END, s)
        if m and re.fullmatch(r"-?(0x[0-9A-Fa-f]+|\d+)", m.group(3)):
            glob[m.group(1)] = (m.group(2), None, [int(m.group(3), 0)]); i += 1; continue
        m = re.fullmatch(r"\u00b7\s*(\w+)\s*" + DASH + r"\s*(\w+)(?:\[(\d+)\])?\s*" + DASH + r"\s*0\s*" + END, s)
        if m and (m.group(2) in structs or m.group(2) in ("U8", "U64") and m.group(3)):
            glob[m.group(1)] = (m.group(2), int(m.group(3)) if m.group(3) else None, None); i += 1; continue
        m = re.match("\u25a1\\s*(\\w+)\\s*" + OPEN, s)
        if m:
            fields, i = [], i + 1
            while not lines[i].strip().startswith("\u255a"):
                b = body_text(lines[i])
                if b:
                    fields.append(b)
                i += 1
            structs[m.group(1)] = fields; i += 1; continue
        m = re.match("\u25b3\\s*(\\w+)\\s*" + CALL + "(.*)" + OPEN + r"\s*$", s)
        if m:
            name, sig = m.group(1), [x.strip() for x in m.group(2).split(DASH)]
            ret, ps = sig[-1], sig[:-1]
            if len(ps) % 2:
                refuse(f"{name}: odd parameter list", ln)
            params = [(ps[k], ps[k + 1]) for k in range(0, len(ps), 2)]
            body, depth, i = [], 1, i + 1
            while depth:
                t = lines[i].strip()
                if t.startswith("\u255a") or (t.startswith("\u2551") and body_text(t).startswith("\u255a")):
                    depth -= 1
                    if depth:
                        body.append(("close", i + 1))
                else:
                    b = body_text(t)
                    if b.endswith(OPEN):
                        depth += 1
                    if b:
                        body.append((b, i + 1))
                i += 1
            funcs[name] = (params, ret, body, ln); continue
        i += 1
    # scalars that a function assigns are writable
    for params, _, body, _ in funcs.values():
        local = {n for n, _ in params} | {m.group(1) for t, _ in body if t != "close" for m in [re.match(r"\u00b7\s*(\w+)", t)] if m}
        for t, _ in body:
            m = re.match(rf"(\w+)\s*{DASH}\s*(?!\s|{TRI})", t) if t != "close" else None
            if m and m.group(1) in glob and m.group(1) not in local and glob[m.group(1)][1] is None and glob[m.group(1)][2]:
                if glob[m.group(1)][2] != [0]:
                    refuse(f"{m.group(1)}: a writable scalar must start at 0")
                glob[m.group(1)] = (glob[m.group(1)][0], None, None)
    return glob, structs, funcs

# ----------------------------------------------------------------- emission
def ec(name):   return "v_" + name
def fn(name):   return "f_" + name
def gl(name):   return "g_" + name
def ga(name):   return "a_" + name
def num(n):     return f"(W64.of_int {n})" if n >= 0 else f"(W64.of_int ({n}))"
def const(n):   return ((n, ()),)

SIGNED32 = ("INT32", "S32")              # scalars read with LDRSW from their 8-byte slot
SCALARS = ("U32", "U64", "INT64") + SIGNED32
OPS = {"+": "u_add", "-": "u_sub", "*": "u_mul", "/": "u_div", "%": "u_mod", "^": "u_xor",
       "&": "u_and", "|": "u_or", "<<": "u_shl", ">>": "u_shr"}
# element type of a region: load, store, address, pointer
REGION = {"INT32": ("(u_sext32 (loadW32 Glob.mem (u_addr32 {b} {i})))",
                    "Glob.mem <- storeW32 Glob.mem (u_addr32 {b} {i}) (u_trunc32 {v});", "u_lea32", "W32"),
          "U8":    ("(u_zext8 (loadW8 Glob.mem (u_addr8 {b} {i})))",
                    "Glob.mem <- storeW8 Glob.mem (u_addr8 {b} {i}) (u_trunc8 {v});", "u_lea8", "W8")}
WORDS = {**REGION, "U64": ("(loadW64 Glob.mem (u_addr64 {b} {i}))",
                            "Glob.mem <- storeW64 Glob.mem (u_addr64 {b} {i}) {v};")}
MULS = {"MUL": "u_mul", "SMULL": "u_smull", "UMULL": "u_umull"}
ALU = {"ADD": "+", "SUB": "-", "MUL": "MUL", "EOR": "^", "AND": "&", "ORR": "|",
       "LSL": "LSL", "LSR": "LSR", "ASR": "ASR"}
# loop and condition: EasyCrypt operator, branch taken when the block is left
SCALAR_BYTES = {"U8": 1, "U32": 4, "S32": 4, "INT32": 4, "U64": 8, "INT64": 8}
LOOPS = {"<": ("u_lt", "B.GE"), ">": ("u_gt", "B.LE"), ">=": ("u_ge", "B.LT"), "!=": ("! u_eq", "B.EQ")}
CONDS = {**LOOPS, "<=": ("u_le", "B.GT"), "==": ("u_eq", "B.NE")}
AND, ELSE = "\u2227", "\u25bd"

class Fun:
    def __init__(self, name, params, ret, body, ln, ctx):
        self.name, self.params, self.ret, self.body, self.ln, self.ctx = name, params, ret, body, ln, ctx
        self.scal, self.arrs, self.ptrs, self.tmps, self.calls = {}, {}, {}, 0, set()     # scal: name -> type
        self.parr, self.pelem = {}, {}
        for pn, pt in params:
            if pt in SCALARS:
                self.scal[pn] = pt
            elif pt.startswith("@") and pt[1:] in ctx.structs:
                self.ptrs[pn] = pt[1:]
            elif pt in ("@INT32", "@U8"):
                size = ctx.regions.get(f"{name}.{pn}", ctx.regions.get(pn))
                if size is None:
                    refuse(f"{name}: pointer {pn} needs its element count: --region {pn}=N", ln)
                self.parr[pn], self.pelem[pn] = self.region_size(size, ln), pt[1:]
            else:
                refuse(f"{name}: parameter {pn} of type {pt} outside the accepted subset", ln)
        if ret not in SCALARS + ("VOID",):
            refuse(f"{name}: return type {ret} outside the accepted subset", ln)
        self.marr, self.top = {}, 8 * len(params)      # locals in memory: offset in the frame
        self.derived, self.points = self.derived_pointers(), {}     # points: variable -> region, at this statement
        obj = {g: (t, n) for g, (t, n, vals) in ctx.glob.items() if vals is None}                           # writable
        self.sarr = {g: (t, n) for g, (t, n) in obj.items() if n is not None and t in ctx.structs}           # arrays of structs
        self.gobj = {g: t for g, (t, n) in obj.items() if n is None and t in ctx.structs}                    # global structs
        self.gscal = {g: t for g, (t, n) in obj.items() if t in SCALARS and n is None}                                     # global scalars
        self.garr = {g for g, (t, n) in obj.items() if t in ("U8", "U64") and n is not None and g not in {pn for pn, _ in params}}
        self.parr.update({g: const(obj[g][1]) for g in self.garr}); self.pelem.update({g: obj[g][0] for g in self.garr})  # global arrays
        self.taken, self.mscal = ctx.taken([t for t, _ in body if t != "close"]), set()  # scalars used as &v
        self.loads, self.nested_ok, self.flag = 0, set(), False
        self.lptr = set()         # local pointers to structs; in points once assigned
        self.writes_mem = False
        self.shifts = list(ctx.asm_shifts.get(name, [])) if ctx.asm_shifts is not None else None
        self.stmts = []           # statements as trees, compared with the assembly

    def region_size(self, size, ln):
        """N*K*... + ... -> ((N, (K, ...)), ...), the K being unassigned U32 or U64 parameters"""
        out = []
        for term in size.split("+"):
            if not re.fullmatch(r"\d+(\*[A-Za-z_]\w*)*", term):
                refuse(f"{self.name}: region size {size!r}: expected a sum of N*PARAM*...", ln)
            n, *ks = term.split("*")
            for k in ks:
                if (k, "U64") not in self.params and (k, "U32") not in self.params:
                    refuse(f"{self.name}: region size {size!r}: {k} is not a U32 or U64 parameter", ln)
                if any(re.match(rf"{k}\s*{DASH}", t) for t, _ in self.body if t != "close"):
                    refuse(f"{self.name}: region size {size!r}: {k} is assigned in the body", ln)
            out.append((int(n), tuple(ks)))
        return tuple(out)

    @staticmethod
    def size_text(size, args=None):
        """the size as an integer expression; args maps parameters to actual arguments"""
        return " + ".join(" * ".join([str(n)] + [f"to_uint {args[k] if args else ec(k)}" for k in ks]) for n, ks in size)

    def base(self, n):
        """address of element 0 of a region"""
        if n not in self.marr and n not in self.ptrs and (n in self.gobj or n in self.sarr or n in self.garr):
            return ga(n)
        return f"(u_frame v_fp {self.marr[n]})" if n in self.marr else ec(n)

    def region_arg(self, a, pre, checks, line, whole=False):
        """argument that points into a region: (address, offset text or None, element type, size);
        whole: a global struct is accepted as its bytes"""
        if a[0] == "var" and a[1] in self.derived:
            n = self.points.get(a[1])
            if n is None:
                refuse(f"{a[1]}: the region it points into is not fixed here", line)
            return ec(a[1]), f"o_{a[1]}", self.pelem[n], self.parr[n]
        if a[0] == "var" and a[1] in self.parr and a[1] not in self.marr:
            return ec(a[1]), None, self.pelem[a[1]], self.parr[a[1]]
        if a[0] == "addr" and a[1] in self.mscal and a[2] is None:
            return self.base(a[1]), None, "INT32", const(1)
        if whole and a[0] == "addr" and a[2] is None and a[1] in self.gobj and a[1] not in self.marr:
            return self.base(a[1]), None, "U8", const(self.ctx.sizeof(self.gobj[a[1]], line))
        if a[0] == "addr" and a[1] in self.parr and a[2] is not None and self.pelem[a[1]] in REGION:
            base, elem, size, idx = self.base(a[1]), self.pelem[a[1]], self.parr[a[1]], a[2]
        elif a[0] == "fieldaddr" and a[3] is not None:
            base, _, elem, n = self.field(a[1], a[2], line)
            if n is None or elem not in REGION:
                refuse(f"&...[...]: {a[2][-1]} is not an array of U8 or INT32", line)
            size, idx = const(n), a[3]
        else:
            return None
        idx = self.ex(idx, pre, checks, line)
        return f"({REGION[elem][2]} {base} {idx})", f"to_uint {idx}", elem, size

    def struct_arg(self, a, pre, checks, line, want=None):
        """argument that points to a struct: (address, struct name); want is the type of the parameter"""
        if a[0] == "var" and a[1] in self.ptrs:
            self.assigned(a[1], line)
            return ec(a[1]), self.ptrs[a[1]]
        if a[0] == "addr" and a[2] is None and a[1] in self.marr and a[1] not in self.sarr:
            return self.base(a[1]), self.pelem[a[1]]
        if a[0] == "addr" and a[2] is None and a[1] in self.gobj:
            return self.base(a[1]), self.gobj[a[1]]
        if a[0] == "addr" and a[2] is not None and a[1] in self.sarr:
            ty, n = self.sarr[a[1]]; k = 1
            lay = self.ctx.layout(want, line) if want in self.ctx.structs and want != ty else {}
            if len(lay) == 2 and next(iter(lay.values()))[:2] == (0, ty) and next(iter(lay.values()))[2]:
                k = next(iter(lay.values()))[2]
            idx = self.ex(a[2], pre, checks, line)
            checks.append(f"0 <= to_uint {idx} < {n}" if k == 1 else f"0 <= to_uint {idx} /\\ to_uint {idx} + {k} <= {n}")
            return f"(u_leas {self.base(a[1])} {idx} {self.ctx.lg(ty, line)})", ty if k == 1 else want
        if a[0] == "fieldaddr" and a[3] is None:
            base, _, ty, n = self.field(a[1], a[2], line)
            return base, ty if n is None else None
        if a[0] in ("fieldaddr", "field") and a[3] is not None:
            base, _, ty, n = self.field(a[1], a[2], line)
            if n is not None and ty in self.ctx.structs:
                idx = self.ex(a[3], pre, checks, line); checks.append(f"0 <= to_uint {idx} < {n}")
                return f"(u_leas {base} {idx} {self.ctx.lg(ty, line)})", ty
        return None, None

    def assigned(self, p, line):
        if p in self.lptr and p not in self.points:
            refuse(f"{p}: used before an address is assigned on every path", line)

    def call(self, e, pre, checks, line):
        """text of a call; the side conditions of the arguments go to checks"""
        callee = e[1]
        if callee not in self.ctx.funs:
            refuse(f"call to {callee}: callee not extracted", line)
        cf = self.ctx.funs[callee]
        if len(e[2]) != len(cf.params):
            refuse(f"call to {callee}: {len(e[2])} arguments", line)
        args, actual = [], {cpn: ec(a[1]) if a[0] == "var" else num(a[1])
                            for a, (cpn, _) in zip(e[2], cf.params)
                            if a[0] == "var" and a[1] in self.scal or a[0] == "num"}
        def linear(a):
            return a[0] in ("num", "var") or a[0] == "bin" and a[1] in "+-" and linear(a[2]) and linear(a[3])
        actual.update({cpn: self.ex(a, [], [], line) for a, (cpn, cpt) in zip(e[2], cf.params)
                       if cpt in SCALARS and cpn not in actual and linear(a)})
        for a, (cpn, cpt) in zip(e[2], cf.params):
            if cpn in cf.ptrs:
                addr, ty = self.struct_arg(a, pre, checks, line, cf.ptrs[cpn])
                if ty != cf.ptrs[cpn]:
                    refuse(f"call to {callee}: {cpn} needs a pointer to {cf.ptrs[cpn]}", line)
                args.append(addr)
            elif cpn in cf.parr:
                r = self.region_arg(a, pre, checks, line)
                if r is None:
                    refuse(f"call to {callee}: {cpn} needs a region argument", line)
                # the callee's region must lie inside the region the pointer points into
                if any(k not in actual for _, ks in cf.parr[cpn] for k in ks):
                    refuse(f"call to {callee}: the size of {cpn} needs a number, a scalar or a sum of these as argument", line)
                if cf.pelem[cpn] != r[2]:
                    refuse(f"call to {callee}: {cpn} is a region of {cf.pelem[cpn]}", line)
                checks += self.region_check(r[1], self.size_text(cf.parr[cpn], actual), self.size_text(r[3]))
                args.append(r[0])
            else:
                args.append(self.ex(a, pre, checks, line))
        self.calls.add(callee)
        return f"{self.ctx.prefix.get(callee, '')}{fn(callee)}({', '.join(args)})"

    def count(self, e, line):
        """byte count of __memcpy and __memset"""
        return str(e[1]) if e[0] == "num" else f"(to_uint {self.ex(e, [], [], line)})"

    def region_check(self, off, need, have):
        if off is not None:
            return [f"0 <= {off} /\\ {off} + {need} <= {have}"]
        return [] if need == have else [f"{need} <= {have}"]

    def derived_pointers(self):
        """scalars that hold &a[e]: every assignment outside the declaration must have that form"""
        asg = [(m.group(1), m.group(2), ln) for t, ln in self.body if t != "close"
               for m in [re.match(rf"(\w+)\s*{DASH}\s*(.*?)\s*{END}$", t)] if m]
        out = {v for v, rhs, _ in asg if re.fullmatch(r"&\w+\[[^\[\]]*\]", rhs)}
        for v, rhs, ln in asg:
            if v in out and not rhs.startswith("&"):
                refuse(f"{v} holds a pointer and is assigned {rhs!r}", ln)
        return out

    def assigned_in_block(self, i):
        """scalars that receive an address in the block opened by body item i"""
        out, depth = set(), 1
        while depth:
            i += 1; t = self.body[i][0]
            if t == "close":
                depth -= 1; continue
            depth += t.endswith(OPEN)
            m = re.match(rf"(\w+)\s*{DASH}\s*(?!\s|{TRI})(&?)", t)
            if m and (m.group(2) or m.group(1) in self.lptr):
                out.add(m.group(1))
        return out

    def block_returns(self, i):
        """the block opened by body item i contains a return"""
        depth = 1
        while depth:
            i += 1; t = self.body[i][0]
            if t == "close":
                depth -= 1; continue
            depth += t.endswith(OPEN)
            if t.startswith("\u2192"):
                return True
        return False

    @staticmethod
    def join(p, q):
        """the regions known on both paths"""
        return {v: n for v, n in p.items() if q.get(v) == n}

    def tmp(self):
        self.tmps += 1; return f"t{self.tmps}"

    def kind(self, op, line):
        """the instruction that the assembly has for the next `<<`, `>>` or `*`"""
        if self.shifts is None:
            refuse(f"the instruction of `{op}` depends on types: run with --asm", line)
        if not self.shifts:
            refuse(f"--asm: more shifts and products in the source than in the assembly", line)
        kind = self.shifts.pop(0)
        if kind not in {"<<": ("LSL",), ">>": ("LSR", "ASR"), "*": tuple(MULS)}[op]:
            refuse(f"--asm: `{op}` meets {kind} in the assembly", line)
        return kind

    # expression → (ec_text, checks, pre_statements)
    def ex(self, e, pre, checks, line):
        k = e[0]
        if k == "num":
            return num(e[1])
        if k == "var":
            if e[1] in self.mscal:
                self.loads += 1
                return f"(u_sext32 (loadW32 Glob.mem (to_uint {self.base(e[1])})))"
            if e[1] in self.scal:
                return f"(u_ldrsw {ec(e[1])})" if self.scal[e[1]] in SIGNED32 else ec(e[1])
            if e[1] in self.gscal and self.gscal[e[1]] not in SIGNED32 and self.ctx.asm is not None:
                self.loads += 1
                return f"(loadW64 Glob.mem (to_uint {ga(e[1])}))"
            if e[1] in self.ctx.glob and self.ctx.glob[e[1]][1] is None and self.ctx.glob[e[1]][2] and self.ctx.asm is not None:
                return num(self.ctx.glob[e[1]][2][0])
            refuse(f"unknown scalar {e[1]}", line)
        if k == "not":
            return f"(u_not {self.ex(e[1], pre, checks, line)})"
        if k == "neg":
            return f"(u_neg {self.ex(e[1], pre, checks, line)})"
        if k == "bin":
            a, b = self.ex(e[2], pre, checks, line), self.ex(e[3], pre, checks, line)
            op = OPS[e[1]]
            if e[1] in ("<<", ">>", "*"):
                op = {"LSL": "u_shl", "LSR": "u_shr", "ASR": "u_sar", **MULS}[self.kind(e[1], line)]
            return f"({op} {a} {b})"
        if k == "index":
            n, idx = e[1], self.ex(e[2], pre, checks, line)
            if n in self.arrs:
                checks.append(f"0 <= to_uint {idx} < {self.arrs[n]}")
                return f"{ec(n)}.[to_uint {idx}]"
            if n in self.parr:
                self.loads += 1
                checks.append(f"0 <= to_uint {idx} < {self.size_text(self.parr[n])}")
                if self.pelem[n] not in WORDS:
                    refuse(f"{n} is not an array", line)
                return WORDS[self.pelem[n]][0].format(b=self.base(n), i=idx)
            if n in self.ctx.glob and self.ctx.glob[n][1] is not None and self.ctx.glob[n][2]:
                ty, size, _ = self.ctx.glob[n]
                checks.append(f"0 <= to_uint {idx} < {size}")
                self.ctx.used_tables.add(n)
                v = f"{gl(n)}.[to_uint {idx}]"
                return {"U32": f"(u_zext32 {v})", "INT32": f"(u_sext32 {v})"}.get(ty, v)
            refuse(f"unknown array {n}", line)
        if k == "field":
            self.loads += 1
            return self.field_access(e, pre, checks, line)[0]
        if k == "call":
            if e[1] not in self.ctx.pure:
                if self.loads:
                    refuse(f"call to {e[1]}: memory is read before a callee with stores in the same expression", line)
                self.nested_ok.add(e[1]); self.writes_mem = True
            text = self.call(e, pre, checks, line); t = self.tmp()
            pre.append((list(checks), f"{t} <@ {text};"))
            checks.clear()
            return t
        if k in ("addr", "fieldaddr"):
            refuse("an address is accepted only as an argument or as the whole right-hand side of an assignment", line)
        refuse(f"construct {k} outside the accepted subset", line)

    def field(self, p, path, line):
        """p ─ △ f ─ △ g ...: (address, offset, type, element count or None)"""
        local = p in self.marr and self.pelem[p] in self.ctx.structs and p not in self.sarr or p in self.gobj and p not in self.ptrs
        if p not in self.ptrs and not local:
            refuse(f"{p} is not a pointer to a struct", line)
        if line is not None and not local:
            self.assigned(p, line)
        ty, off, n = (self.pelem[p] if p in self.marr else self.gobj[p]) if local else self.ptrs[p], 0, None
        for f in path:
            lay = self.ctx.layout(ty, line) if ty in self.ctx.structs and n is None else {}
            if f not in lay:
                refuse(f"field {f}: not a field of {ty}", line)
            o, ty, n = lay[f]; off += o
        b = self.base(p) if local else ec(p)
        return b if off == 0 else f"(u_fld {b} {off})", off, ty, n

    def field_access(self, e, pre, checks, line, v=None):
        """load text and store text of p ─ △ f ─ △ g[e]"""
        base, _, ty, n = self.field(e[1], e[2], line)
        if ty == "U32" and n is None and e[3] is None:
            return f"(u_zext32 (loadW32 Glob.mem (to_uint {base})))", \
                   f"Glob.mem <- storeW32 Glob.mem (to_uint {base}) (u_trunc32 {v});"
        if ty == "U64" and n is None and e[3] is None:
            return f"(loadW64 Glob.mem (to_uint {base}))", f"Glob.mem <- storeW64 Glob.mem (to_uint {base}) {v};"
        if ty not in ("U64", "U8", "INT32") or n is None or e[3] is None:
            refuse(f"field {e[2][-1]}: only U64[N], INT32[N] and U8[N] elements and U32 and U64 fields are accepted", line)
        idx = self.ex(e[3], pre, checks, line); checks.append(f"0 <= to_uint {idx} < {n}")
        if ty in REGION:
            return REGION[ty][0].format(b=base, i=idx), REGION[ty][1].format(b=base, i=idx, v=v)
        return f"(loadW64 Glob.mem (u_addr64 {base} {idx}))", f"Glob.mem <- storeW64 Glob.mem (u_addr64 {base} {idx}) {v};"

    def emit_checks(self, checks, out, ind):
        for c in checks:
            out.append(f"{ind}UGhost.safe <- UGhost.safe /\\ ({c});")

    def stmt_assign(self, place, rhs_e, line, out, ind):
        pre, checks = [], []; self.loads = 0
        if place[0] == "var" and place[1] in self.lptr:
            v = place[1]
            addr, ty = self.struct_arg(rhs_e, pre, checks, line) if rhs_e[0] == "field" else (None, None)
            if ty != self.ptrs[v] or pre:
                refuse(f"{v}: only {v} ─ q ─ △ field[e] ◇ with an element of type {self.ptrs[v]} is accepted", line)
            self.points[v] = ty
            self.emit_checks(checks, out, ind)
            out.append(f"{ind}{ec(v)} <- {addr};")
            return
        if rhs_e[0] == "addr":
            v, a = place[1], rhs_e[1]
            if place[0] != "var" or v not in self.scal or rhs_e[2] is None or self.pelem.get(a) not in REGION:
                refuse(f"address of {a}: only v ─ &a[e] ◇ with a an INT32 or U8 region is accepted", line)
            self.points[v] = a
            idx = self.ex(rhs_e[2], pre, checks, line)
            for cs, call in pre:
                self.emit_checks(cs, out, ind); out.append(ind + call)
            self.emit_checks(checks, out, ind)
            out.append(f"{ind}o_{v} <- to_uint {idx};")
            lea = REGION[self.pelem[a]][2]
            out.append(f"{ind}{ec(v)} <- ({lea} {self.base(a)} {idx});")
            return
        if rhs_e[0] == "call" and rhs_e[1] not in self.ctx.pure:
            if place[0] != "var" or place[1] not in self.scal or self.ctx.funs.get(rhs_e[1]) and self.ctx.funs[rhs_e[1]].ret == "VOID":
                refuse(f"call to {rhs_e[1]}: the result must go to a scalar", line)
            text = self.call(rhs_e, pre, checks, line)
            for cs, call in pre:
                self.emit_checks(cs, out, ind); out.append(ind + call)
            self.emit_checks(checks, out, ind)
            out.append(f"{ind}{ec(place[1])} <@ {text};"); self.writes_mem = True
            return
        v = self.ex(rhs_e, pre, checks, line)
        lchecks = []
        if place[0] == "var" and place[1] in self.mscal:
            target = f"Glob.mem <- storeW64 Glob.mem (to_uint {self.base(place[1])}) {v};"
            self.writes_mem = True
        elif place[0] == "var" and place[1] in self.gscal and place[1] not in self.scal and self.ctx.asm is not None:
            target = f"Glob.mem <- storeW64 Glob.mem (to_uint {ga(place[1])}) {v};"
            self.writes_mem = True
        elif place[0] == "var":
            if place[1] not in self.scal:
                refuse(f"assignment to unknown scalar {place[1]}", line)
            target = f"{ec(place[1])} <- {v};"
        elif place[0] == "index":
            n = place[1]
            if n in self.parr:
                idx = self.ex(place[2], pre, lchecks, line)
                lchecks.append(f"0 <= to_uint {idx} < {self.size_text(self.parr[n])}")
                if self.pelem[n] not in WORDS:
                    refuse(f"{n} is not an array", line)
                target = WORDS[self.pelem[n]][1].format(b=self.base(n), i=idx, v=v)
                self.writes_mem = True
            elif n in self.arrs:
                idx = self.ex(place[2], pre, lchecks, line)
                lchecks.append(f"0 <= to_uint {idx} < {self.arrs[n]}")
                target = f"{ec(n)}.[to_uint {idx}] <- {v};"
            else:
                refuse(f"assignment to {n}: only local arrays, @INT32 and @U8 parameters are writable here", line)
        else:
            target = self.field_access(place, pre, lchecks, line, v)[1]
            self.writes_mem = True
        for cs, call in pre:
            self.emit_checks(cs, out, ind); out.append(ind + call)
        self.emit_checks(checks + lchecks, out, ind)
        out.append(ind + target)

    def emit(self):
        out, ind, stack, decls, paths = [], "    ", [], [], []
        tails, rets = [0], []     # open else parts of each block; whether each block has a return
        items = self.body
        for idx_item, (txt, line) in enumerate(items):
            if txt == "close":
                if not stack:
                    refuse("unbalanced block closer", line)
                kind = stack.pop(); self.stmts.append(("close", kind))
                for _ in range(1 + tails.pop()):
                    ind = ind[:-2]; out.append(ind + "}")
                self.points = self.join(self.points, paths.pop())
                if rets.pop():
                    if idx_item + 1 < len(items) and items[idx_item + 1][0].startswith(ELSE):
                        refuse("→ in a block that has a ▽ part", line)
                    if self.stmts[-2][0] == "return":
                        out[-1] = ind + "} else {"
                    else:
                        out.append(ind + "if (! b_done) {")
                    ind += "  "; tails[-1] += 1
                continue
            if not txt.endswith(END) and not txt.endswith(OPEN):
                refuse(f"statement without terminator: {txt!r}", line)
            if txt.endswith(OPEN):
                body = txt[:-len(OPEN)].strip()
                if body.startswith(COND):
                    if_open = idx_item
                    parts, rels, texts = body[len(COND):].split(AND), [], []
                    for c in map(str.strip, parts):
                        if len(parts) > 1:
                            if not re.fullmatch(r"\([^()]*\)", c):
                                refuse(f"condition {c!r}: with ∧ every part is written (e rel e)", line)
                            c = c[1:-1]
                        p = P(tokens(c, line), line)
                        a = p.expr(); rel = p.take(); b = p.expr()
                        if p.peek() is not None or rel not in CONDS:
                            refuse("condition: only e != e, e == e, e < e, e <= e, e > e and e >= e are accepted", line)
                        pre, checks = [], []
                        ta, tb = self.ex(a, pre, checks, line), self.ex(b, pre, checks, line)
                        if pre or checks and len(parts) > 1:
                            refuse("condition must not call functions or, with ∧, read arrays", line)
                        self.emit_checks(checks, out, ind)
                        rels.append((rel, a, b))
                        texts.append(f"u_nez {ta}" if rel == "!=" and b == ("num", 0) else f"{CONDS[rel][0]} {ta} {tb}")
                    self.stmts.append(("if", rels))
                    out.append(f"{ind}if ({' /\\ '.join(texts)}) {{")
                    rets.append(self.block_returns(idx_item)); tails.append(0)
                    stack.append("if"); ind += "  "; paths.append(dict(self.points)); continue
                if body == ELSE:
                    if not self.stmts or self.stmts[-1] != ("close", "if"):
                        refuse("▽ without a preceding Φ block", line)
                    self.stmts[-1] = ("else",); out[-1] = f"{ind}}} else {{"
                    if self.assigned_in_block(idx_item) | self.assigned_in_block(if_open):
                        refuse("an address is assigned in a block with ▽", line)
                    rets.append(self.block_returns(idx_item)); tails.append(0)
                    stack.append("else"); ind += "  "; paths.append(dict(self.points)); continue
                if not body.startswith(LOOP):
                    refuse(f"block {body!r} outside the accepted subset", line)
                p = P(tokens(body[len(LOOP):], line), line)
                a = p.expr(); rel = p.take(); b = p.expr()
                if p.peek() is not None or rel not in LOOPS:
                    refuse("loop condition: only a < b, a > b and a >= b are accepted", line)
                pre, checks = [], []
                ta, tb = self.ex(a, pre, checks, line), self.ex(b, pre, checks, line)
                if pre or checks:
                    refuse("loop condition must not read arrays or call functions", line)
                self.stmts.append(("loop", rel, a, b))
                rets.append(self.block_returns(idx_item)); tails.append(0)
                cond = f"{LOOPS[rel][0]} {ta} {tb}"
                out.append(f"{ind}while ({f'! b_done /\\ {cond}' if rets[-1] else cond}) {{"); stack.append("loop"); ind += "  "
                for v in self.assigned_in_block(idx_item):
                    self.points.pop(v, None)
                paths.append(dict(self.points)); continue
            body = txt[:-len(END)].strip()
            if body.startswith("\u00b7"):
                m = re.fullmatch(r"\u00b7\s*(\w+)\s*" + DASH + r"\s*(@?\w+)(\[(\d+)\])?\s*" + DASH + r"\s*(.+)", body)
                if not m or m.group(2) not in SCALARS + tuple(REGION) + ("@U8",) and m.group(2).lstrip("@") not in self.ctx.structs:
                    refuse(f"declaration {body!r} outside the accepted subset", line)
                name, ty, n, init = m.group(1), m.group(2), m.group(4), m.group(5).strip()
                if ty == "@U8":
                    p = P(tokens(init, line), line); e = p.expr()
                    r = self.region_arg(e, [], [], line) if e[0] == "fieldaddr" and e[3] == ("num", 0) and p.peek() is None else None
                    if r is None or r[2] != "U8" or n or stack or any(re.match(rf"{name}\s*{DASH}", t) for t, _ in self.body if t != "close"):
                        refuse(f"declaration {body!r}: a U8 pointer needs ─ &s ─ △ f[0], block level 1 and no assignment", line)
                    self.scal[name] = "@U8"; self.parr[name], self.pelem[name] = r[3], "U8"
                    decls.append(f"var {ec(name)} : W64.t;"); out.append(f"{ind}{ec(name)} <- {r[0]};")
                    self.stmts += [("scalar", name), ("assign", ("var", name), e)]; self.top += 8
                    continue
                if ty.startswith("@"):
                    if init != "0" or n or stack:
                        refuse(f"declaration {body!r}: a pointer needs ─ 0 and block level 1", line)
                    self.lptr.add(name); self.ptrs[name] = ty[1:]; decls.append(f"var {ec(name)} : W64.t;")
                    out.append(f"{ind}{ec(name)} <- {num(0)};")
                    self.stmts += [("scalar", name), ("assign", ("var", name), ("num", 0))]; self.top += 8
                    continue
                if ty in self.ctx.structs or ty in REGION and (n or ty not in SCALARS and ty != "U8"):
                    if init != "0" or n is None and ty in REGION or stack or self.ctx.asm is None:
                        refuse(f"declaration {body!r}: a local in memory needs ─ 0, block level 1 and --asm", line)
                    size = int(n or 1) * (SCALAR_BYTES[ty] if ty in REGION else self.ctx.sizeof(ty, line))
                    if size > 8 and ("setb", self.top + size - 1) not in self.ctx.asm[self.name][0][0]:
                        size = -(-size // 8) * 8          # cleared in words, up to the end of the last slot
                    if n and ty in self.ctx.structs:
                        self.sarr[name] = (ty, int(n))
                    self.marr[name], self.parr[name], self.pelem[name] = self.top, const(int(n) if n else size), ty
                    self.top += -(-size // 8) * 8
                    out.append(f"{ind}Glob.mem <- u_zero Glob.mem (to_uint {self.base(name)}) {size};")
                    self.stmts.append(("mem", name, size)); self.writes_mem = True
                    continue
                if n:
                    if ty != "U64" or init != "0":
                        refuse("local arrays: only U64[N] ─ 0 is accepted", line)
                    self.arrs[name] = int(n); size = int(n)
                    decls.append(f"var {ec(name)} : W64.t Array{size}.t;")
                    out.append(f"{ind}{ec(name)} <- Array{size}.init (fun _ => W64.zero);")
                    self.ctx.arrays.add(size)
                    self.stmts.append(("array", name, size)); self.top += 8 * size
                else:
                    if name in self.taken:
                        if ty not in SIGNED32 or stack or self.ctx.asm is None:
                            refuse(f"&{name}: the address of a scalar needs type INT32, block level 1 and --asm", line)
                        self.mscal.add(name); self.marr[name], self.parr[name], self.pelem[name] = self.top, const(1), "INT32"
                    else:
                        self.scal[name] = ty; decls.append(f"var {ec(name)} : W64.t;")
                    p = P(tokens(init, line), line); e = p.expr()
                    if p.peek() is not None:
                        refuse(f"trailing tokens {p.t[p.i:]}", line)
                    self.stmts += [("scalar", name), ("assign", ("var", name), e)]; self.top += 8
                    self.stmt_assign(("var", name), e, line, out, ind)
                continue
            if body.startswith("\u2192"):
                early = stack[-1:] == ["if"] and items[idx_item + 1][0] == "close"
                if idx_item != len(items) - 1 and not early or stack and not early:
                    refuse("return: only as the last statement of the function or of a Φ block", line)
                p = P(tokens(body[1:], line), line); e = p.expr()
                if p.peek() is not None:
                    refuse(f"trailing tokens {p.t[p.i:]}", line)
                self.stmts.append(("return", e))
                pre, checks = [], []; v = self.ex(e, pre, checks, line)
                for cs, call in pre:
                    self.emit_checks(cs, out, ind); out.append(ind + call)
                self.emit_checks(checks, out, ind)
                if early or tails[0]:
                    out.append(f"{ind}v_ret <- {v};")
                    if len(stack) > 1:
                        out.append(f"{ind}b_done <- true;"); self.flag = True
                else:
                    out.append(f"{ind}return {v};")
                continue
            p = P(tokens(body, line), line)
            if len(p.t) > 1 and p.t[1] == CALL:
                e = p.expr()
                if p.peek() is not None or e[0] != "call":
                    refuse(f"call statement {body!r} outside the accepted subset", line)
                callee = e[1]
                if callee == "__memcpy":
                    pre, checks = [], []
                    if len(e[2]) != 3 or e[2][2][0] not in ("num", "var"):
                        refuse("__memcpy: only dst ─ src ─ N with N a number or a scalar is accepted", line)
                    n, ptr = self.count(e[2][2], line), []
                    for a in e[2][:2]:
                        r = self.region_arg(a, pre, checks, line)
                        if r is None or r[2] != "U8":
                            refuse("__memcpy: only U8 regions are accepted", line)
                        checks += self.region_check(r[1], n, self.size_text(r[3])); ptr.append(r[0])
                    if pre:
                        refuse("__memcpy: arguments must not call functions", line)
                    self.emit_checks(checks, out, ind)
                    out.append(f"{ind}Glob.mem <- u_memcpy Glob.mem (to_uint {ptr[0]}) (to_uint {ptr[1]}) {n};")
                    self.stmts.append(("memcpy", *e[2])); self.writes_mem = True
                    continue
                pre, checks = [], []
                if callee == "__memset":
                    if len(e[2]) != 3 or e[2][1][0] != "num" or e[2][2][0] not in ("num", "var"):
                        refuse("__memset: only dst ─ n ─ N with n a number and N a number or a scalar is accepted", line)
                    r = self.region_arg(e[2][0], pre, checks, line, True); n = self.count(e[2][2], line)
                    if r is None or r[2] not in REGION or pre:
                        refuse("__memset: only U8 and INT32 regions are accepted", line)
                    w = SCALAR_BYTES[r[2]]
                    checks += self.region_check(r[1], n, self.size_text(r[3])) if w == 1 else \
                              self.region_check(f"{w} * {r[1]}" if r[1] else None, n, f"{w} * ({self.size_text(r[3])})")
                    self.emit_checks(checks, out, ind)
                    out.append(f"{ind}Glob.mem <- u_memset Glob.mem (to_uint {r[0]}) (u_trunc8 (W64.of_int {e[2][1][1]})) {n};")
                    self.stmts.append(("memset", *e[2])); self.writes_mem = True
                    continue
                text = self.call(e, pre, checks, line)
                for cs, call in pre:
                    self.emit_checks(cs, out, ind); out.append(ind + call)
                self.emit_checks(checks, out, ind)
                out.append(f"{ind}{text};")
                self.stmts.append(("call", e))
                if self.ctx.funs[callee].writes_mem or callee not in self.ctx.pure:
                    self.writes_mem = True
                continue
            place = parse_place(p); p.take(DASH); rhs = p.expr()
            if p.peek() is not None:
                refuse(f"trailing tokens {p.t[p.i:]}", line)
            self.stmts.append(("assign", place, rhs))
            self.stmt_assign(place, rhs, line, out, ind)
        if stack:
            refuse("unclosed block", self.ln)
        if tails[0]:
            if self.stmts[-1][0] != "return" or "v_ret" in map(ec, self.scal):
                refuse("→ in a block: the function must end with →", self.ln)
            decls.append("var v_ret : W64.t;")
            out += ["    " + "  " * k + "}" for k in reversed(range(tails[0]))] + ["    return v_ret;"]
        if self.flag:
            decls.append("var b_done : bool;"); out.insert(0, "    b_done <- false;")
        if self.shifts:
            refuse(f"--asm: {self.name} has {len(self.shifts)} more shifts and products in the assembly than in the source")
        if self.ctx.asm is not None:
            self.compare(self.ctx.asm[self.name][0])
        # the stack pointer is modelled in functions that keep locals in memory or call one that does
        if self.ctx.framed(self.name):
            if self.ctx.asm is None:
                refuse(f"{self.name}: calls a function with locals in memory: run with --asm")
            size = 16 + self.ctx.asm[self.name][0][1]
            decls.append("var v_fp : W64.t;")
            tail = [out.pop()] if out[-1].startswith("    return ") else []
            out = [f"    v_fp <- (u_sub UStack.v_sp (W64.of_int {size}));", "    UStack.v_sp <- v_fp;"] + out + \
                  [f"    UStack.v_sp <- (u_add v_fp (W64.of_int {size}));"] + tail
        params = ", ".join(f"{ec(n)} : W64.t" for n, _ in self.params)
        rty = "unit" if self.ret == "VOID" else "W64.t"
        tmps = [f"var t{k} : W64.t;" for k in range(1, self.tmps + 1)] + \
               [f"var o_{v} : int;" for v in sorted(self.derived)]
        head = [f"  proc {fn(self.name)} ({params}) : {rty} = {{"] + ["    " + d for d in decls + tmps]
        return head + out + ["  }"]

    # source statements → the events of symexec
    def events(self, got, frame):
        shifts, slot, top = list(self.ctx.asm_shifts[self.name]), {}, 0
        for n, _ in self.params:
            slot[n] = top; top += 8
        ev, labels, open_, ncall = [], 0, [], 0
        def tm(e):
            nonlocal ncall
            k = e[0]
            if k == "num":
                return ("num", e[1] % 2**64)
            if k == "var" and e[1] in self.mscal:
                return ("LDRSW", ("slot", slot[e[1]]))
            if k == "var" and e[1] not in slot:
                return ("load", "W64", ("table", e[1]), ("num", 0))
            if k == "var":
                return ("LDRSW", ("slot", slot[e[1]])) if self.scal.get(e[1]) in SIGNED32 else ("slot", slot[e[1]])
            if k == "not":
                return ("~", tm(e[1]))
            if k == "neg":
                return ("NEG", tm(e[1]))
            if k == "bin":
                a, b = tm(e[2]), tm(e[3])
                return (shifts.pop(0) if e[1] in ("<<", ">>", "*") else e[1], a, b)
            if k == "index":
                base, width = region(e[1])
                return ("load", width, base, tm(e[2]))
            if k in ("field", "fieldaddr") and e[3] and fld(e)[1] in self.ctx.structs:
                base, ty = fld(e)
                return ("+", base, ("LSL", tm(e[3]), ("num", self.ctx.lg(ty, None))))
            if k == "field":
                base, ty = fld(e)
                return ("load", {"U64": "W64", "U8": "W8", "U32": "W32", "INT32": "SW32"}[ty], base,
                        tm(e[3]) if e[3] else ("num", 0))
            if k == "fieldaddr":
                base, ty = fld(e)
                return ("+", base, ("LSL", tm(e[3]), ("num", {"INT32": 2}.get(ty, 0)))) if e[3] else base
            if k == "addr" and e[2] is None:
                return region(e[1])[0]
            if k == "addr":
                base, width = region(e[1]); idx = tm(e[2])
                if e[1] in self.sarr:
                    return ("+", base, ("LSL", idx, ("num", self.ctx.lg(self.sarr[e[1]][0], None))))
                return ("+", base, idx) if width == "W8" else ("+", base, ("LSL", idx, ("num", 2)))
            if k == "call":
                args = [tm(a) for a in e[2]]
                ev.append(("call", e[1], args)); ncall += 1
                return ("result", ncall)
        def fld(e):
            _, off, ty, _ = self.field(e[1], e[2], None)
            if e[1] in self.marr:
                return ("frame", slot[e[1]] + off), ty
            at = ("table", e[1]) if e[1] in self.gobj and e[1] not in slot else ("slot", slot[e[1]])
            return ("+", at, ("num", off)) if off else at, ty
        def region(n):
            if n in self.arrs:
                return ("frame", slot[n]), "W64"
            if n in self.ctx.glob and n not in slot:
                return ("table", n), {"U32": "W32", "INT32": "SW32", "U8": "W8"}.get(self.ctx.glob[n][0], "W64")
            width = {"INT32": "SW32", "U8": "W8"}.get(self.pelem[n])
            return ("frame" if n in self.marr else "slot", slot[n]), width
        def label():
            nonlocal labels
            labels += 1; return labels
        for st in self.stmts:
            k = st[0]
            if k == "scalar":
                slot[st[1]] = top; top += 8
            elif k == "array":
                slot[st[1]] = top
                ev += [("set", top + 8 * i, ("num", 0)) for i in range(st[2])]; top += 8 * st[2]
            elif k == "mem":
                slot[st[1]] = top
                if st[2] % 8:
                    w = st[2] // 8
                    ev += [("set", top + 8 * i, ("num", 0)) for i in range(w)] + [("setb", top + i) for i in range(8 * w, st[2])]
                    top += 8 * w + 8; continue
                ev += [("set", top + 8 * i, ("num", 0)) for i in range(st[2] // 8)]; top += st[2]
                # the clearing loop works in steps of 16 bytes: its last word may lie in the next slot, which
                # belongs to a local declared later or to no local
                if got[len(ev):len(ev) + 1] == [("spare", top)]:
                    if top + 8 > frame:
                        refuse(f"--asm: {self.name}: {st[1]} is cleared past the end of the frame")
                    ev.append(("spare", top))
            elif k == "memcpy":
                ev.append(("memcpy", tm(st[1]), tm(st[2]), tm(st[3])))
            elif k == "memset":
                ev.append(("memset", tm(st[1]), tm(st[2]), tm(st[3])))
            elif k == "assign":
                v, place = tm(st[2]), st[1]
                if place[0] == "var" and place[1] not in slot:
                    ev.append(("store", "W64", ("table", place[1]), ("num", 0), v))
                elif place[0] == "var":
                    ev.append(("set", slot[place[1]], v))
                elif place[0] == "field":
                    base, ty = fld(place)
                    ev.append(("store", {"U64": "W64", "U8": "W8", "U32": "W32", "INT32": "W32"}[ty], base,
                               tm(place[3]) if place[3] else ("num", 0), v))
                else:
                    base, width = region(place[1])
                    ev.append(("store", width.replace("S", ""), base, tm(place[-1]), v))
            elif k == "call":
                tm(st[1])
            elif k == "loop":
                a, b, l1, l2 = tm(st[2]), tm(st[3]), label(), label()
                ev += [("label", l1), (LOOPS[st[1]][1], a, b, l2)]; open_.append((l1, l2))
            elif k == "if":
                l1, l2 = label(), label(); open_.append((l1, l2))
                for rel, a, b in st[1]:
                    a, b = tm(a), tm(b)
                    ev.append(({"!=": "CBZ", "==": "CBNZ"}[rel], a, l1) if rel in ("!=", "==") and b == ("num", 0)
                              else (CONDS[rel][1], a, b, l1))
            elif k == "else":
                l1, l2 = open_[-1]
                ev += [("B", l2), ("label", l1)]
            elif k == "close":
                l1, l2 = open_.pop()
                ev += [("B", l1), ("label", l2)] if st[1] == "loop" else [("label", l2)] if st[1] == "else" else \
                      [("B", l2), ("label", l1), ("label", l2)]
            elif k == "return":
                ev.append(("return", tm(st[1])))
        return ev, top

    def compare(self, asm):
        got, frame, nargs, nested = asm
        src, size = self.events(got, frame)
        for c in nested - self.ctx.pure - self.nested_ok:
            refuse(f"--asm: {self.name}: {c} is called with pushed operands")
        if nargs != len(self.params) or frame < size:
            refuse(f"--asm: {self.name}: {nargs} parameters and a frame of {frame} bytes do not match the source")
        for i, (a, b) in enumerate(zip(src, got)):
            if a != b:
                refuse(f"--asm: {self.name}: event {i + 1}: {b} in the assembly, {a} in the source")
        if len(src) != len(got):
            refuse(f"--asm: {self.name}: {len(src)} events in the source, {len(got)} in the assembly")

class Ctx:
    def __init__(self, glob, structs, funs, regions, prefix=None, source=None):
        self.prefix, self.source = prefix or {}, source or {}     # callee -> module that provides it
        self.glob, self.structs, self.funs, self.pure, self.arrays = glob, structs, funs, set(), set()
        self.regions, self.used_tables = regions, set()
        self.asm_shifts, self.asm = None, None

    @staticmethod
    def taken(text):
        """scalar locals v with &v among the arguments"""
        used = set(re.findall(rf"&(\w+)(?!\w|\s*\[|\s*{DASH}\s*{TRI})", " ".join(text)))
        return {m.group(1) for m in (re.match(rf"\u00b7\s*(\w+)\s*{DASH}\s*(\w+)\s*{DASH}", t) for t in text)
                if m and m.group(1) in used and m.group(2) in SCALARS}

    def framed(self, name):
        """the function keeps locals in memory or calls one that does"""
        text = [t for t, _ in self.source[name][2] if t != "close"]
        return bool(self.taken(text)) or any(m and (m.group(1) == "U8" or m.group(1) in self.structs or m.group(1) == "INT32" and m.group(2)) for m in
                   (re.match(rf"\u00b7\s*\w+\s*{DASH}\s*(\w+)(\[)?", t) for t in text)) or \
            any(self.framed(c) for c in set(re.findall(rf"(\w+)\s*{CALL}", " ".join(text))) if c in self.source)

    def layout(self, name, line):
        """fields of a struct: name -> (offset, type, element count or None); None -> (size, alignment)"""
        at, big, out = 0, 1, {}
        for f in self.structs[name]:
            m = re.fullmatch(r"(\w+)\s*" + DASH + r"\s*(\w+)(?:\[(\d+)\])?", f)
            if not m or m.group(2) not in SCALAR_BYTES and m.group(2) not in self.structs:
                refuse(f"struct {name}: field {f!r} outside the accepted subset", line)
            ty, n = m.group(2), int(m.group(3)) if m.group(3) else None
            size, al = (SCALAR_BYTES[ty],) * 2 if ty in SCALAR_BYTES else self.layout(ty, line)[None]
            at = -(-at // al) * al; out[m.group(1)] = (at, ty, n)
            at += size * (n or 1); big = max(big, al)
        out[None] = (-(-at // big) * big, big)
        return out

    def sizeof(self, name, line):
        """bytes of a local struct: the size rounded up to 8"""
        return -(-self.layout(name, line)[None][0] // 8) * 8

    def objsize(self, g):
        """bytes of a writable global"""
        ty, n, _ = self.glob[g]
        return n * SCALAR_BYTES[ty] if n and ty in SCALAR_BYTES else 8 if ty in SCALARS else (n or 1) * self.sizeof(ty, None)

    def lg(self, name, line):
        """binary logarithm of the size of a struct, the element of an array"""
        size = self.layout(name, line)[None][0]
        if size & (size - 1):
            refuse(f"array of {name}: the element size {size} is not a power of two", line)
        return size.bit_length() - 1

def symexec(name, text):
    """events of one function, frame size, number of parameters, callees reached with pushed operands;
    instructions of the shifts and products, in order"""
    regs, stack, ev, shifts, ncall = {}, [], [], [], 0
    frame, spilled, state, pos, nested = None, 0, "prologue", 0, set()
    def bad(t, why="is outside the modelled instruction set"):
        refuse(f"--asm: {name}: {t!r} {why}")
    code = [t for t in (re.sub(r"\s+", " ", raw.split("//")[0]).strip() for raw in text.split("\n")) if t]
    at = 0
    while at < len(code):
        t = code[at]; at += 1
        def reg(r):
            if r == "XZR":
                return ("num", 0)
            if regs.get(r) is None:
                bad(t, f"reads {r}, which holds no value of this statement")
            return regs[r]
        def settle():             # control flow: nothing may be live in registers or on the stack
            if stack:
                bad(t, "is reached with pushed operands")
            regs.clear()
        if state == "prologue":
            if pos == 1 and t == "MOV X29, SP":
                frame, pos = 0, 2
            m = re.fullmatch(("STP X29, X30, \\[SP, #-16\\]!", "SUB SP, SP, #(\\d+)(, LSL #12)?", "MOV X29, SP")[pos], t)
            if not m:
                bad(t, "is not the expected prologue")
            if pos == 1:
                frame = int(m.group(1)) << (12 if m.group(2) else 0)
                m2 = re.fullmatch("SUB SP, SP, #(\\d+)", code[at]) if m.group(2) else None
                if m2:
                    frame += int(m2.group(1)); at += 1
            pos += 1
            if pos == 3:
                state = "params"
            continue
        if state == "params":
            if t == f"STR X{spilled}, [X29, #{8 * spilled}]" and spilled < 8:
                spilled += 1; continue
            state = "body"
        if t == f".{name}_return:":
            settle(); state, pos = "epilogue", 0; continue
        if state == "epilogue":
            free = f"ADD SP, SP, #{frame}"
            if pos == 0 and not frame:
                pos = 1
            if frame >= 4096:
                free = f"ADD SP, SP, #{frame >> 12}, LSL #12"
                if pos == 0 and frame % 4096:
                    if code[at] != f"ADD SP, SP, #{frame % 4096}":
                        bad(code[at], "is not the expected epilogue")
                    at += 1
            if pos == 3 or t != (free, "LDP X29, X30, [SP], #16", "RET")[pos]:
                bad(t, "is not the expected epilogue")
            pos += 1; continue
        # two loops that the assembler emits for one statement
        ahead = "\n".join(code[at - 1:at + 9])
        m = re.match(r"ADD X10, X29, #(\d+)(, LSL #12)?\n(?:ADD X10, X10, #(\d+)\n)?ADD X11, X10, #(\d+)(, LSL #12)?\n"
                     r"(\.\w+:\n|ADD X11, X11, #(\d+)\n\.\w+:\n)"
                     r"CMP X10, X11\nB\.HS (\.\w+)\nSTP XZR, XZR, \[X10\], #16\nB (\.\w+)\n\8:(\n|$)", ahead)
        if m and m.group(6).endswith(f"{m.group(9)}:\n"):
            lo = (int(m.group(1)) << (12 if m.group(2) else 0)) + int(m.group(3) or 0)
            size = (int(m.group(4)) << (12 if m.group(5) else 0)) + int(m.group(7) or 0)
            settle(); at += 7 + bool(m.group(3)) + bool(m.group(7))
            ev += [("set", lo + i, ("num", 0)) for i in range(0, size, 8)]
            ev += [("spare", lo + size + 7 & ~7)] if 0 < size % 16 <= 8 else []; continue
        ahead = "\n".join(code[at - 1:at + 6])
        m = re.match(r"(\.\w+):\nCBZ X2, (\.\w+)\nLDRB W9, \[X1\], #1\nSTRB W9, \[X0\], #1\n"
                     r"SUB X2, X2, #1\nB \1\n\2:$", ahead)
        if m:
            ev.append(("memcpy", reg("X0"), reg("X1"), reg("X2"))); settle(); at += 6; continue
        ahead = "\n".join(code[at - 1:at + 5])
        m = re.match(r"(\.\w+):\nCBZ X2, (\.\w+)\nSTRB W9, \[X0\], #1\nSUB X2, X2, #1\nB \1\n\2:$", ahead)
        if m:
            ev.append(("memset", reg("X0"), reg("X9"), reg("X2"))); settle(); at += 5; continue
        # labels and branches
        m = re.fullmatch(r"(\.\w+):", t)
        if m:
            settle(); ev.append(("label", m.group(1))); continue
        m = re.fullmatch(r"B (\.\w+)", t)
        if m:
            if m.group(1) == f".{name}_return":
                ev.append(("return", reg("X0")))
            else:
                ev.append(("B", m.group(1)))
            settle(); continue
        m = re.fullmatch(r"CMP (X\d+), (X\d+)", t)
        if m:
            regs["flags"] = (reg(m.group(1)), reg(m.group(2))); continue
        m = re.fullmatch(r"(B\.(?:GE|GT|LE|LT|NE|EQ)) (\.\w+)", t)
        if m:
            ev.append((m.group(1), *reg("flags"), m.group(2))); settle(); continue
        m = re.fullmatch(r"(CBN?Z) (X\d+), (\.\w+)", t)
        if m:
            ev.append((m.group(1), reg(m.group(2)), m.group(3))); settle(); continue
        m = re.fullmatch(r"BL (\w+)", t)
        if m:
            args = []
            while regs.get(f"X{len(args)}") is not None and len(args) < 8:
                args.append(regs[f"X{len(args)}"])
            ev.append(("call", m.group(1), args)); ncall += 1
            if stack:
                nested.add(m.group(1))
            regs.clear(); regs["X0"] = ("result", ncall); continue
        # operand stack
        if t == "STR X9, [SP, #-16]!":
            stack.append(reg("X9")); continue
        m = re.fullmatch(r"LDR (X\d+), \[SP\], #16", t)
        if m:
            if not stack:
                bad(t, "pops an empty stack")
            regs[m.group(1)] = stack.pop(); continue
        # frame slots
        m = re.fullmatch(r"LDR (X\d+), \[X29, #(\d+)\]", t)
        if m:
            regs[m.group(1)] = ("slot", int(m.group(2))); continue
        m = re.fullmatch(r"LDRSW (X\d+), \[X29, #(\d+)\]", t)
        if m:
            regs[m.group(1)] = ("LDRSW", ("slot", int(m.group(2)))); continue
        m = re.fullmatch(r"STR (X\d+|XZR), \[X29, #(\d+)\]", t) or \
            re.fullmatch(r"STP (XZR), XZR, \[X29, #(\d+)\]", t)
        if m:
            v, off = reg(m.group(1)), int(m.group(2))
            if stack:
                bad(t, "stores with pushed operands")
            ev += [("set", off + 8 * i, v) for i in range(2 if t.startswith("STP") else 1)]
            regs.clear(); continue
        m = re.fullmatch(r"STRB WZR, \[X29, #(\d+)\]", t)
        if m:
            settle(); ev.append(("setb", int(m.group(1)))); continue
        m = re.fullmatch(r"ADD (X\d+), X29, #(\d+)(, LSL #12)?", t)
        if m:
            regs[m.group(1)] = ("frame", int(m.group(2)) << (12 if m.group(3) else 0)); continue
        m = re.fullmatch(r"ADD (X\d+), (X\d+), #(\d+)", t)
        if m:
            v, c = reg(m.group(2)), int(m.group(3))
            regs[m.group(1)] = ("frame", v[1] + c) if v[0] == "frame" else ("+", v, ("num", c)); continue
        # tables
        m = re.fullmatch(r"ADRP (X\d+), (\w+)", t)
        if m:
            regs[m.group(1)] = ("page", m.group(2)); continue
        m = re.fullmatch(r"ADD (X\d+), (X\d+), :lo12:(\w+)", t)
        if m:
            if reg(m.group(2)) != ("page", m.group(3)):
                bad(t, "does not complete an ADRP of the same table")
            regs[m.group(1)] = ("table", m.group(3)); continue
        # memory
        m = re.fullmatch(r"LDR (X\d+), \[(X\d+)\]", t)
        if m:
            regs[m.group(1)] = ("load", "W64", reg(m.group(2)), ("num", 0)); continue
        m = re.fullmatch(r"LDR W(\d+), \[(X\d+)\]", t)
        if m:
            regs["X" + m.group(1)] = ("load", "W32", reg(m.group(2)), ("num", 0)); continue
        m = re.fullmatch(r"STR W(\d+), \[(X\d+)\]", t)
        if m:
            if stack:
                bad(t, "stores with pushed operands")
            ev.append(("store", "W32", reg(m.group(2)), ("num", 0), reg("X" + m.group(1)))); regs.clear(); continue
        m = re.fullmatch(r"STR (X\d+), \[(X\d+)\]", t)
        if m:
            if stack:
                bad(t, "stores with pushed operands")
            ev.append(("store", "W64", reg(m.group(2)), ("num", 0), reg(m.group(1)))); regs.clear(); continue
        m = re.fullmatch(r"(LDR|LDRSW|LDRB) ([XW])(\d+), \[(X\d+), (X\d+)(?:, LSL #(\d))?\]", t)
        if m:
            width = {("LDR", "X", "3"): "W64", ("LDR", "W", "2"): "W32", ("LDRSW", "X", "2"): "SW32",
                     ("LDRB", "W", None): "W8"}.get((m.group(1), m.group(2), m.group(6)))
            if width is None:
                bad(t)
            regs["X" + m.group(3)] = ("load", width, reg(m.group(4)), reg(m.group(5))); continue
        m = re.fullmatch(r"(STR|STRB) ([XW])(\d+), \[(X\d+), (X\d+)(?:, LSL #(\d))?\]", t)
        if m:
            width = {("STR", "X", "3"): "W64", ("STR", "W", "2"): "W32",
                     ("STRB", "W", None): "W8"}.get((m.group(1), m.group(2), m.group(6)))
            if width is None:
                bad(t)
            if stack:
                bad(t, "stores with pushed operands")
            ev.append(("store", width, reg(m.group(4)), reg(m.group(5)), reg("X" + m.group(3))))
            regs.clear(); continue
        # constants, moves, arithmetic
        m = re.fullmatch(r"MOVZ? (X\d+), #(\d+)", t)
        if m:
            regs[m.group(1)] = ("num", int(m.group(2))); continue
        m = re.fullmatch(r"MOVN (X\d+), #(\d+)", t)
        if m:
            regs[m.group(1)] = ("num", 2**64 - 1 - int(m.group(2))); continue
        m = re.fullmatch(r"MOVK (X\d+), #(\d+), LSL #(16|32|48)", t)
        if m:
            old, sh = reg(m.group(1)), int(m.group(3))
            if old[0] != "num" or int(m.group(2)) >= 65536:
                bad(t, "does not extend a constant")
            regs[m.group(1)] = ("num", old[1] & ~(0xffff << sh) | int(m.group(2)) << sh); continue
        m = re.fullmatch(r"MOV (X\d+), (X\d+|XZR)", t)
        if m:
            regs[m.group(1)] = reg(m.group(2)); continue
        m = re.fullmatch(r"MVN (X\d+), (X\d+)", t)
        if m:
            regs[m.group(1)] = ("~", reg(m.group(2))); continue
        m = re.fullmatch(r"NEG (X\d+), (X\d+)", t)
        if m:
            regs[m.group(1)] = ("NEG", reg(m.group(2))); continue
        m = re.fullmatch(r"([SU]MULL) (X\d+), W(\d+), W(\d+)", t)
        if m:
            shifts.append(m.group(1))
            regs[m.group(2)] = (m.group(1), reg("X" + m.group(3)), reg("X" + m.group(4))); continue
        m = re.fullmatch(r"ADD (X\d+), (X\d+), (X\d+), LSL #(\d+)", t)
        if m:
            regs[m.group(1)] = ("+", reg(m.group(2)), ("LSL", reg(m.group(3)), ("num", int(m.group(4))))); continue
        m = re.fullmatch(r"UDIV (X\d+), (X\d+), (X\d+)", t)
        if m:
            regs[m.group(1)] = ("/", reg(m.group(2)), reg(m.group(3))); continue
        m = re.fullmatch(r"MSUB (X\d+), (X\d+), (X\d+), (X\d+)", t)
        if m:
            q, b, a = reg(m.group(2)), reg(m.group(3)), reg(m.group(4))
            if q != ("/", a, b):
                bad(t, "is not the remainder of the preceding UDIV")
            regs[m.group(1)] = ("%", a, b); continue
        m = re.fullmatch(r"(\w+) (X\d+), (X\d+), (X\d+)", t)
        if m and m.group(1) in ALU:
            if m.group(1) in ("LSL", "LSR", "ASR", "MUL"):
                shifts.append(m.group(1))
            regs[m.group(2)] = (ALU[m.group(1)], reg(m.group(3)), reg(m.group(4))); continue
        bad(t)
    if (state, pos) != ("epilogue", 3):
        refuse(f"--asm: {name}: no RET")
    # labels are numbered by their first use as a loop or condition pair; a loop starts
    # at a label that a later B returns to
    flow = ("label", "CBZ", "CBNZ", "B.NE", "B.EQ", "B.GE", "B.GT", "B.LE", "B.LT", "B")
    back = {e[-1] for i, e in enumerate(ev) if e[0] == "B" and ("label", e[-1]) in ev[:i]}
    pair, n = {}, 0
    for i, e in enumerate(ev):
        if e[0] not in flow or e[0] in ("label", "B") or e[-1] in pair and e[-1] not in back:
            continue                      # the parts of a ∧ leave to one label
        if i and ev[i - 1][0] == "label" and ev[i - 1][1] in back and e[0] in ("B.GE", "B.LE", "B.LT", "B.EQ"):
            pair[ev[i - 1][1]], pair[e[-1]] = n + 1, n + 2
        else:
            pair[e[-1]] = n + 1
            follow = [ev[j - 1][-1] for j in range(1, len(ev)) if ev[j] == ("label", e[-1]) and ev[j - 1][0] == "B"]
            if len(follow) != 1:
                refuse(f"--asm: {name}: condition without a closing branch")
            pair[follow[0]] = n + 2
        n += 2
    if {e[-1] for e in ev if e[0] in flow} != set(pair) or len(set(pair.values())) != len(pair) \
       or len({e[1] for e in ev if e[0] == "label"}) != sum(e[0] == "label" for e in ev):
        refuse(f"--asm: {name}: labels do not form loops and conditions")
    ev = [(*e[:-1], pair[e[-1]]) if e[0] in flow else e for e in ev]
    return (ev, frame, spilled, nested), shifts

def check_asm(asm_text, names, tables):
    report, shifts = {}, {}
    for n in names:
        m = re.search(rf"^{re.escape(n)}:\n(.*?)^\t\.size\t{re.escape(n)},", asm_text, re.S | re.M)
        if not m:
            refuse(f"--asm: function {n} not found")
        body = m.group(1)
        ex, shifts[n] = symexec(n, body)
        report[n] = ex, sum(1 for l in body.split("\n") if re.match(r"\s+[A-Z]", l))
    # read-only tables: a label in a .rodata section followed by the values of the source
    lines = [l.split("//")[0].strip() for l in asm_text.split("\n")]
    for g, (ty, n, vals) in tables.items():
        if lines.count(f"{g}:") != 1:
            refuse(f"--asm: table {g} not found")
        at = lines.index(f"{g}:")
        if vals is None:
            m = re.fullmatch(r"\.zero\s+(\d+)", lines[at + 1]) or n == 8 and re.fullmatch(r"\.quad\s+0()", lines[at + 1])
            if not m or int(m.group(1) or 8) != n or not re.fullmatch(r"\.align\s+" + ("0" if ty == "U8" else "3"), lines[at - 1]):
                refuse(f"--asm: the object {g} is not {n} zero bytes with the alignment of {ty}")
            continue
        sect = next((l for l in reversed(lines[:at]) if l.startswith(".section") or l in (".text", ".data", ".bss")), "")
        if ".rodata" not in sect:
            refuse(f"--asm: table {g} is in {sect!r}, not in .rodata")
        word, bits = (".quad", 64) if ty == "U64" or n is None else (".word", 32)
        data = [l.split() for l in lines[at + 1:at + 1 + len(vals)]]
        if [len(d) == 2 and d[0] == word and int(d[1], 0) % 2**bits for d in data] != [v % 2**bits for v in vals]:
            refuse(f"--asm: the data of table {g} differ from the source")
    return report, shifts

def data_offsets(asm_text):
    """offset of every label in .data"""
    at, here, out = 0, False, {}
    size = {".byte": 1, ".hword": 2, ".word": 4, ".quad": 8}
    for l in (l.split("//")[0].strip() for l in asm_text.split("\n")):
        if re.match(r"\.section|\.text|\.data|\.bss", l):
            here = l.replace(" ", "").replace("\t", "") in (".section.data", ".data"); continue
        if not here or not l or l.startswith((".global", ".type", ".size")):
            continue
        m = re.fullmatch(r"(\w+):", l)
        if m:
            out[m.group(1)] = at; continue
        d, _, v = l.partition("\t") if "\t" in l else l.partition(" ")
        v = v.strip()
        if d == ".align":
            at = at + 2**int(v) - 1 & -2**int(v)
        elif d == ".zero":
            at += int(v)
        elif d in size:
            at += size[d] * (v.count(",") + 1)
        else:
            refuse(f"--asm: {l!r} in .data")
    return out

def main(argv):
    asm, regions, use, place = None, {}, {}, {}
    while "--at" in argv:
        k = argv.index("--at"); names, to = argv[k + 1].split("="); argv = argv[:k] + argv[k + 2:]
        place.update({n: to.split(".") for n in names.split(",")})
    while "--use" in argv:
        k = argv.index("--use"); mod, names = argv[k + 1].split("="); argv = argv[:k] + argv[k + 2:]
        use.update({n: mod.split(".") for n in names.split(",")})
    while "--asm" in argv or "--region" in argv:
        if "--asm" in argv:
            k = argv.index("--asm"); asm = argv[k + 1]; argv = argv[:k] + argv[k + 2:]
        if "--region" in argv:
            k = argv.index("--region"); nm, n = argv[k + 1].split("="); regions[nm] = n
            argv = argv[:k] + argv[k + 2:]
    if len(argv) < 5:
        sys.exit(__doc__)
    src, out, mod, wanted = argv[1], argv[2], argv[3], argv[4:]
    raw = open(src, "rb").read(); text = raw.decode("utf-8")
    glob, structs, funcs = parse_source(text)
    order, seen = [], set()
    def visit(n):
        if n in seen:
            return
        if n not in funcs:
            refuse(f"function {n} not found")
        seen.add(n)
        for c in sorted(set(re.findall(r"(\w+)\s*" + CALL, " ".join(t for t, _ in funcs[n][2] if t != "close")))):
            if c in funcs and c not in use:
                visit(c)
        order.append(n)
    for w in wanted:
        visit(w)
    ctx = Ctx(glob, structs, {}, regions, {n: use[n][1] + "." for n in use}, funcs)
    for n in use:
        if n not in funcs or n in order:
            refuse(f"--use: {n} is not a function outside the translated ones")
        ctx.funs[n] = Fun(n, funcs[n][0], funcs[n][1], funcs[n][2], funcs[n][3], ctx)
    asm_note, araw = [], None
    if asm:
        araw = open(asm, "rb").read()
        tabs = dict(sorted((g, glob[g]) for g in glob if re.search(rf"\b{g}\b", " ".join(t for n in order for t, _ in funcs[n][2] if t != "close"))))
        objs = [g for g in tabs if tabs[g][2] is None]
        tabs.update({g: (tabs[g][0], ctx.objsize(g), None) for g in objs})
        rep, shifts = check_asm(araw.decode("utf-8"), order, tabs)
        ctx.asm_shifts, ctx.asm = shifts, rep
        asm_note = [f"   assembly  {asm.split('/')[-1]} sha256 {hashlib.sha256(araw).hexdigest()}"] + \
                   [f"     {n}: {rep[n][1]} instructions, {len(rep[n][0][0])} events equal to the source" for n in order]
        if len(tabs) > len(objs):
            asm_note.append(f"     tables and constants in .rodata, equal to the source: {' '.join(g for g in tabs if g not in objs)}")
        if objs:
            asm_note.append(f"     zero-initialised objects of the size in the source: {' '.join(objs)}")
    bodies = []
    for n in order:
        params, ret, body, ln = funcs[n]
        f = Fun(n, params, ret, body, ln, ctx); ctx.funs[n] = f
        bodies.append(f.emit())
        if not f.writes_mem and all(c in ctx.pure for c in f.calls):
            ctx.pure.add(n)
    used_glob = sorted(g for g in glob if glob[g][1] is not None and glob[g][2] and re.search(rf"\b{gl(g)}\b", " ".join(" ".join(b) for b in bodies)))
    sizes = sorted(ctx.arrays | {glob[g][1] for g in used_glob})
    o = ["(* Generated by " + VERSION + ".",
         f"   source    {src.split('/')[-1]} sha256 {hashlib.sha256(raw).hexdigest()}",
         f"   functions {' '.join(order)}"] + \
        (["   regions   " + " ".join(f"{k}={v}" for k, v in sorted(regions.items()))] if regions else []) + \
        asm_note + ["*)",
         "require import AllCore IntDiv List.",
         "from Jasmin require import JWord JMemory."] + \
        (["from JazzEC require import " + " ".join(f"Array{n}" for n in sizes if n not in OWN) + "."] if set(sizes) - OWN else []) + \
        ([f"require import {' '.join(f'Array{n}' for n in sizes if n in OWN)}."] if set(sizes) & OWN else []) + \
        ["require import " + " ".join(["UAGL_Sem"] + sorted({use[n][0] for n in use} | {v[0] for v in place.values()})) + ".", ""]
    for g in used_glob:
        ty, n, vals = glob[g]
        w = {"U32": "W32", "INT32": "W32"}.get(ty, "W64")
        o.append(f"op {gl(g)} : {w}.t Array{n}.t = Array{n}.of_list witness")
        o.append("  [ " + "\n  ; ".join(f"{w}.of_int ({v})" if v < 0 else f"{w}.of_int {v}" for v in vals) + " ].")
        o.append("")
    used_obj = sorted(g for g in glob if glob[g][2] is None and re.search(rf"\b{ga(g)}\b", " ".join(" ".join(b) for b in bodies)))
    if used_obj:
        off = data_offsets(araw.decode("utf-8")); used_obj.sort(key=lambda g: off[g])
        for g in place:
            if g not in used_obj or place[g][1] not in off:
                refuse(f"--at: {g} is not a writable object of these functions, or {place[g][1]} is not an object")
        o += [f"op {ga(g)} : W64.t = {place[g][0]}.{ga(place[g][1])} + W64.of_int {off[g] - off[place[g][1]]}.      (* {g}, {ctx.objsize(g)} bytes *)"
              for g in used_obj if g in place] + ([""] if set(used_obj) <= set(place) else [])
        used_obj = [g for g in used_obj if g not in place]
    if used_obj:
        g0 = used_obj[0]
        o += [f"op {ga(g0)} : W64.t.      (* address of {g0}, {ctx.objsize(g0)} bytes *)"] + \
             [f"op {ga(g)} : W64.t = {ga(g0)} + W64.of_int {off[g] - off[g0]}.      (* {g}, {ctx.objsize(g)} bytes *)" for g in used_obj[1:]] + [""]
    o.append(f"module {mod} = {{")
    for b in bodies:
        o += b; o.append("")
    o.append("}.")
    open(out, "w").write("\n".join(o) + "\n")
    print(f"{out}: {len(order)} functions ({', '.join(order)}), pure: {', '.join(sorted(ctx.pure)) or '-'}")
    for line in asm_note[1:]:
        print(line.strip())

if __name__ == "__main__":
    try:
        main(sys.argv)
    except Refuse as e:
        sys.exit(f"uagl2ec: refused: {e}")

# ╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
# ║  dosya ─ uagl2ec.py ◇
# ║  kapsam ─ 83298 bayt ◇
# ║  tarih ─ 2026-12-28 ◇
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  42ba0b03740b2c222383ea8c6916ea78908f7427e30bcf5e2141e272006edc647e1191b67033d0f9ca9091ee97590f44632ac9a4043e709efd8b97dc9efe5402
# ║
# ║  28a62001a3088967e3f603dfb80accfd486c9bf44166ed9dc0577410a094c7bd8c2396c56dff3c7734fe14204db5dd25c6a0a9ddd7fb888835b1b9c29962f100
# ║  8c3eca48a43ddb86d12ad1a375e0bc0cba32d6779aca82150bc18b6b309ebc533a7ce3ff6fb32450a8d062ece74e75c2149067a3b4a7e6a8b6c5c61a04d98b2e
# ║  6b5aff8bfd628363d838a24c16d97c5eebf15edd94c61027dd39d2c518a98a5e1d0609cb5e409cd34d37a32b66ff90bd50fbe09384c0f5ab4cbcb3012878b1dc
# ║  b9144049802e61ed10f42786f1f212030e897cc115428390278f6688fb43dcda427703a3865ff1184b6edcec10a7d8e894aedbef36795ca4e8782f66167590b0
# ║  cb43ff6d8a3953ee42f1cf671c39976ec37848fea0c9ffff2ce4b80f74d95c5e33614870a8540b58806b048c682ac16edafc1a1ec856f2a7b2d5a1e5c234401f
# ║  419ba1675fc3c5e6e7205947b565f6defe752b20d4c5308b745f0c40fdeaa4f06117f8334b420e7ddf401138d16f9842cacca7c4b9f881be08d3b098e73a70d7
# ║  83055205e0e933ab5f90ac7d1e336506944c877ef5152a02eeb4c4b4b69b8ab0a6d62967987e03b3b28d1392b4ec84b970f8ef55a6e1126a087b344d12f16f2d
# ║  7be5d965543da4e04947a090c3e09b6d2e5d047ca118ce53e48472c7596eb150a2524ccc8bb77d617a289744a9aaf88bbb96106588d66d167c1bc4f1341c8976
# ║  8b7752d7a11d2021f129ee0cca2b8831d342655403fcf35a40979fa6a9aaedf104f107262c5e438687058f2243b0b5c72f8c02fa3af84856b6e0ab737107f88a
# ║  76f224c5a509e8b087d6ec81a8f2c476fe9ab06ece96e040b81c07ee494971d7406a26ba2ca8bdf8eaef7ec046960116ac38e528039dd06d048dac304dc0efac
# ║  974b44e38dbe3f36c34ffa1727efc4aa0bfd82bb29eed3dcc5b3032b331dab1b583cf6ca6eb3782f21e9946ca46f433bf68647128e6adb4f64dc4d4392a16af9
# ║  4925616cec33e21888e396eff87da88d23045cd1caa55a2773a2a12e1cefdfe9b6ffa2d2e0eab6b62b6b890d01dc65364f2542a19c83d86fb0f96c32d59ced3c
# ║  a5e15c8adffb2833437f58ab9d28b8da47f1798373240411e38939bfff136b60041d10eee88dda746fbcc579e0fafcc8decfd9d2ea7e969f263046b1cab9cc4e
# ║  33c538d14afe2dcc82091d6226e848f72ed719833d1f1a7508f35b376f82b2dc5693634a0e93832c062d5305adbf60930ea6dc675cac414382bf07563d87b9e8
# ║  8ebbc60d678b734fa0551a0bc93dcd0b38b317e8948edc337e4cce36495b4e93877acec3d777aa1b171d2de2c0e0ae75d2b748f32117c8b06b5f2f947d610a8c
# ║  5a8151f7400017d40788626e43ce4da7fc842e2ca6154d9698c5e3bb5440e37215060079830ad92256c191f845c1c04d21ad270a57bd9121b96c300fcdb52fa9
# ║  1d620db7402f7a61c673ec7503ce7fb0029faa9b8a83decafa873a5004a9513d09141efc80a40206a85043f9431913204190119c252ed1821392c4dd176ba048
# ║  d3aad8940c990ce6876ef13bcdd3027866e3e28836fc8bb9a357937174d919c12877eb7a422343d08cd2e7934f7974914b785d43069ab09913967f816bbba250
# ║  f05dcf2d6e6afcf75617311982804b03d3197607a92a3d9f12554aa9a885da25630d85c09e6aeb2344d26a6e03c125353f73046840038d807cfce99dc08703b8
# ║  1b5eafd5f41d6b2df99f966d3537bf9c20bacb286f3617a53ead5d7226a0a8ddecd6c535a3a8bb11f21a047c4b08fee1aa9330ccc76f3e0cf4c3d9d0ab40e85a
# ║  bad6b68fb9f3bf6d73e6a6a338d95031d077c6759c28b173ffb42d681dd822154b81529b0b0654f20303518dc3dffb1ae0b3a7c8dee1d2cb8748db7dd1e5f6fa
# ║  ca822bc5356a2fddba4d2e3b53e16061bf26df081d3a27e6a551ef0ce0e9f080fb3290a6e756a08c35cd1ebc4c2998413cff0f29ee012777560692b4bbae3b79
# ║  92614805373f7e7ea4a058f4004bc2d9dffb25744d2426b80dba245cf10e25e0b012d1aab44fd4f712c67f8f9701133ecc0a6957d05919d1a5049363356a3ac0
# ║  889b5cbed5c079be64343590de8b3dfb185b135b5efec9a7301a9012fcbf8c53d6e00a994781e1fba4aa7fa339b57503d05ed583148727424ceb90a34da64f0d
# ║  846cb5126e768acb1bf18b6d18780fb9dab82477b97d981090e40257ac1b62be87ced5b0a00971a77a0f793f53a0d812751e0c27c054794a72ef8052b9e3497d
# ║  543e7f1d5276ed6376d5f73b988fc4f6f6cdefd4b1385b6440cd89e55638cbac2a8a4fe595708dc08aa435722e3a44ba13c113b0ed176012c20e648f1120e5c6
# ║  d29b96502d5a296fcdec7f51e1438922f76a9598c6795ca6505effac9025159d2fc33d8af5a1d80a1c5c920c24a9fe66a75e11a43ca66e2b0d9e9c24997aa909
# ║  09bd62d77cfdb7a6d1f94f02f4e46ab3cf587c91258f32dafb3a7617264212b223ee6f5b413dbc2169ad540e7689d009a6615f6fa6956d02e7b438063142248a
# ║  0f2fd704b21989b2bed5b7fa2421f15f031d3997e03582012cc76632eea62079732c8afd44551aa0cb8230bef2456dbfa6758aa0d6c08944f8f8b123142b3b35
# ║  20a8b9702d2c9103e79a8838035c6988332fe643209f5f315f2b21ca9fdbbfc408b1ef49fb83564e923c7d145b3ac34f8372786c653251b01e027853730d6cae
# ║  0590d93551f3bbdb6004a13548e795c01e6e84b685c1678e7e11e6559d9714331e0cf7097918a7ccaa829039b2210039710ebacbe471893d91eab89d6e8f7d8a
# ║  d56cbfb3f9fb2249a39270bdfb7c2b56340c445593fb5ccf11b158363d2f155a26430dfab69c7fafaeeb362adf90a8f1116eb9b959960b5af70dfb7d0c606e2b
# ║  1cb7ba7c5eb20777a5d25d883b74d28ac2c19951455a40b7075a2be1006f8666222c652528c542d51807b74108e759d69c0fee6bf8adfb8d01cd46bba80aa023
# ║  496598ddc999fcb8496ff262c5ab9a2e827dc32a9d824bef1469a6b18f73938317cc2995fb5e45488e0c0ba8e0460c500c28e849baac0c43545c49d483044f53
# ║  c4203cd06e2cb4a655adde0711c33bfe5928b4c8bc80dda62745b92a15abfad281c2ccea245da5ec3f2f2682df37bc09687d222435411342867f37122bb03b17
# ║  98450b366ae6c6af0771679122d0e66d8bbe7d3e462e060153f0df93854d2d7885239a996e3f78fdb7ca17973251c140e53788379497d02c930e89f80e5b7dce
# ║  092d1911f15668ec9a57908efa31fed13fd0da2ea2af96d8789b25d6734210d480e5d6eaa4e0859185bd97603f95bb5967242b3473fe1d70213c738de464d600
# ║  f13d7036e00ad27f3d7f0b8052987783a1d9ddd99d48bd511b42fad39f009b71d6cbbc6c41c7993ba66a603177b2a995e1c102ed3565858d8743190442cfa11f
# ║  d3cb38e6d6d3820382473e3efd349302ca2d48aa65e87b373f5fff4ed6e94db44b673d0f8154a1a5e3f3e4f02839c328e7d9381482df167fced6969c7e22bc14
# ║  c85cd0dbfb74fe873621d14275c6323e9584b096307309a1314b5ba35b02894bd6c18121f50611a1854cd80864fbee9ef1baf5d4f62cd867da5c63b575144866
# ║  7b6e6e3231bf3e2473b874dcab52c32eedbe3082103ce928e9c6f042133c1c3609b503198348dcce45844808cfb0d8a1045c249374268ef48c949b24e37f6cf4
# ║  d8f68ca7c00f2bb6cfed82e0427080c2243646b85820573651b8ea3ca537103d97f26c6c4c35fc24dfda7ec023664f42fbe0f18b7653c3a6a925f991a5f4bbf9
# ║  8535eb7404742092983a88dac3c691ffe88620c02763e34914b3f5d82d066712eae958d823f236a90a375d4b2218e380430fbe46ac013f443d169e827e5312d5
# ║  466f7f22a062380935b498340062fc685e5b5da734bc4e3a4054a638300d698aa63405ab3860ce486938612676ede989c19c3ef15f453979cb14283c1a9d444a
# ║  6edef53a404d615453a6942c34fd3f5d272aa88b6be9ce465ccb1da2a87f0772671350d05a3d22806b01decdf41c3b8f2b29fedaac228e2d6b98d5cea920eb1a
# ║  f0f4ffb49ea2ba5946274b10a39cc3aedec234334dded785907086cfb5901dfba96a6046d883521befa82636d4b351360e9b3c56afbe5eff71f4dd6748148374
# ║  b538390c6fe13cfe951a0f6b14950218a17bca6b0be2fb6b6963819bd6bbf4bb1e9569aa95670ca15e9774f45d06532e41148be45cc7ad32727ead536b3c1e80
# ║  86be23f7c94078caccc96d5a40ccf4b8c77f806f0b7fa5756da245e79178f1da84c89d9a128a36229088e12039ef71b81dd49cc81d4743babf5bf05a258ed482
# ║  229f8f6f77b8ff63e28c78e1df6c1ca4ce68958e2994f05d240e864f746598cc9e3b7cbe6f83b094f1f32f841bdfe6704d9641cdf9e3fce1e5771cc494adedcd
# ║  bc5536270798511cfac0f4acba4d9b88ab5275678622349cb3ead8757c251a21be3cda003c5528f3d45018e28e9309d2454eccebe0b426d52ecde0097d923f50
# ║  eb0c92be4aba8d01fd991ec3b3540195bc0ea463d639db4935d0608f78886fb7e08f63b3712d83d8573547738a8149218e80edb2007dd633d0ee4bf5be229bee
# ║  af58f1c74a73e7a3936f7ee7d1dbf8ad5c41643f4616834c15b67889b150f23b82f5d0ad334fb8fe2c7844371cb9b69cc7074637a34f4d8641b78fb27a3b823c
# ║  cdf3d65c86c98ac39c5ca92ecceb511c167be2f4676c76279eac8ef525c487da94ced968f45dcde014d8846c66a3452815630687363e512416d2d8efd1d0a316
# ║  4c2c17ce638338e9f7d3961fc46a3fae6122d1c4c0159ce10437ac564504a2773a91daf7d99791d6f119e0e881207793ac0d2b690a21c0a7073bf5805f6c062b
# ║  2d97d14e30d4f274d635e9a57c296ce5ab56800a5ee8470954e0b70ce0bf2d229821047e252230bb2c0615c7f2a4ff305f399d3345f46a3d66383cc81940684c
# ║  482327c30886b01babd992a2bcd5c5784e77181ddd1ad28892124ccf9a3a69729d188247e7cd7d1a28031190ae849cf74d1b58cadc847f67f08440181c0551ae
# ║  3d97fc06e201949e0a73d0573b5ab0155518311ecf4da03f77d26a213ff0d9fd6c1c634d8119601a382c4768a817cc9634cde0d6593e2af18b4cb0d3a40e1140
# ║  5ae0ae9e8f6abe4738d3c014c9e97377511fc7f4a2425ac1d074beadfe704d79da2caba5a56d05fbbf8afd105a8c24fbfa8c97d606a22f27f2fc68c597420894
# ║  b754892a6e4a93037c68bc9cff7129d75514898954f5cbd02fe1f6539839bccefbec577ec3ccca60f447971306692896129c436e2c07fba875c92a638701e411
# ║  a0cb5cdb3f2dc8aedb919fcacfa094cb1140c4e47a4ef7e78c3f7558c9ee0806a0cc381e74f711a34db3e55477d88ddb9115e5336ae36f1ad96a48a49af9d67d
# ║  84f826f4f623725a5a1fcfda17e0a63bc9a7d735a282b74e97cd8ad5af7059c0be8d7bd6ef7d21a0c4485bd821f7ba6ae110a462f5ff346a7d7113ed0e1772ee
# ║  f71b42287fd9d039ebd8469bdb35806fd275060bc963ea63f6e732fde51d6941c24fb38012493edffbb4af6fb3aa43d9ddd003937b79463fdabbeb76920b3942
# ║  50fd465e447f06d1aa0355c5eeadd69b6743c4a341af03cd504d2dbeee457f7d0501d66b2d8c509c89762a2ef5b474e343cf18dac193b33ede220d779ddf4aa8
# ║  131a63481014104633bbdb8944bf17951ad652b3f17573fd160f52dc808e2d485b8e1907fa494fbba99e92b9e2e6e7811bb26afb8057e6d541389a8e11fa2129
# ║  4e50840f39dcead59cabf535eb47b1ce35c0c9f7251c8c87381d8d2e0d767e52ebaa5f67a7039dc00e560a47262b593b8f54bbef2b3734c057c75430a17d40c1
# ║  781430ecb882344e65cfa5df9212ae813c3f765e29ba27fdc922e8ebdcb17c76a136fb03510a8f87d726e19c29b00ca37919002fa6acebbbe4c3df5753928eec
# ║  477afa54cd9ad27dc7087a1b4bb388e934d280457d9fe2fc327201876f48f7285629ba2b3bb480cd952a5b3cfafe6782f8255a0988ad40515daa0d382e132274
# ║  648e0823cf2edc60f4089984ec9d8d9d95345b520e825f7eed42513cddf7502b435f70f9ccdb314e4bf49a75fbaa37ea999996fcc29ddac9eba3875e8b8248e6
# ║  8fadce37433939d0b22ce6687bdd1f3ed5b965e34ac7d0a21d5cf627ca2f4d6789f9b85a373f14b9de5f19e0ef5f5e57c30effc178522e717fee9c27864ea18f
# ║  440ed925482e734f8cfcd501acd5827aeed702ad3f6395b933427aa2deb354e60e2a96707bd4dfbc2f27d18d9bf95891cfc8802009c79add74283392ada004a9
# ║  06132b8d94162285b10d0c99616b7d7b1bb6a28dee7b391e86750a337f6c11c339f5954183e2cb96c73d9b5ab0d9f6b86138522e3d40f743f652e3628eb887cd
# ║  06247586de2d6d939b9eb8bee3f7596fafb1c9dfef0817222e439502142037595e6a97a9b4ba0468759da5c016485a5f6d825ba1a6c2cbe2e3f2fc0000000000
# ║  0000000000000000000000050e151b262c323b
# ╚═══ 1 ═══╝
