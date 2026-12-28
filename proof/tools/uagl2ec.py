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
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  f4d90c6537963511a56fa745783c6e02236db36c150891045f442edd78adf125c2858499fd51ee1e43718d6bf01791db3e4167d50df8ab6c0e4b98ed3df28306
# ║
# ║  6a043e7ddec371b5308883ed52fa2fa8abc03dcab13f9b901a3418202340e285ddeabeb00d226a52c1c18b659b13c059b64962476a4846894edf5c55dedc1b8d
# ║  b799db8fa34a85b7536eb185912bccbcddd31e2eba9d1916a5d762a4f69039179f51828d5eb216faafb65084a9ffb6f442903b3b84ae46b152bafd280b3ce8dc
# ║  b28c9767fd80dd7cdb31de909e8563b4eba476bd39f9e8f34b389b39de36f1faf5c3f93b057a1612fb732aea0de180c21fdc323a6060e178bbea94e76e1f0f84
# ║  961c8cbf1dd611ab4afb6a149b5b973dd179d8af44a22c779eadb4cb15f7d628c2bd548cb7eac61fe1907f78db0880b1bd13030e52ef89d9e60259e6ec4dd9d5
# ║  00263dcb2c214e4e6871522d8f4c7183ede11f1780b14d5b9dc49e3ecb3bf962819f15607c6cfcdd592ce743e5e9b04790b32f92b2318a6d4ceea7d0a06b2840
# ║  13926de2dba81ad87ade894e4fafacf373a05eba4ba026beb2ca14b59f96fce5a2da08b3e16512df0fe721d407623eb2e48b794b4c670ed8bd033ffdb2c8d0b1
# ║  62c2e974666654a47853352a35fe8f838e236d0143b21f9c1a9ea86f72d9a0e2370af4ec8fc9a247b75f4263381444a99a2a34056b532f50e137a87d2a376f5a
# ║  d0514daba9aaa31ed0024d3ba1d5a16bbb35ab197e596a61bb0e8d2d96988297e5f27a65b95cf15176bd2e575f46a88c28d3b2075eb47db8d78899a4a0221e13
# ║  c866609b83f7bf2df06f69b611c90faf1dfbfbda66b5065929d6b2c0d10d414f1c952ad245d9904ed2e1a68ecdb7ee2c39491851337b95775cc8c53f4ef580a8
# ║  c7a75ca47eae6c9dd0a7d400ad9c9bf567055f8d37217fc7525c9483746c6322cc487642d8868cd83c852713fd3aa31e6f12946f0895db3392f91d87b1a15389
# ║  9a161ffadb9326fe5ae0040e720930c20b3452997658a9912f4f92f16f94dd16d3e5bce477f3fcf17ac19f85bc48d5ced02cbcd05d4630b9f09e72c949fab7cc
# ║  f68c2931a2cbde0763e67e0845fb52863e056ca171d1c6f1dbaf1fc49837f0201fa337ab20adee42f1698fe167118cbb8d2312a84e61082455504807328bd05e
# ║  73dae83a36bbda34d58bfd4dc48f78652a2a5485be03e0c8791025b879f06bfcbf54e5e4c236fe09c6962aac02debf842c5799ae2e5e864e69d248154b8db6d7
# ║  92d3586de14c9ea8ecad9f33676bf6dbb3c51765c223ef01f31b7ad6581d6791b39063c9831aa06615f604a5a56afb8dd31c9b6fe4c96a7801af2f94a002311b
# ║  69763f5acd3e3e5642bb6fbdbce06aa10e771ba8db3c2b5b6baa599cb5cbe1c39453e8f7c5679b3f42ae2a95deda904b4a5092d7b96424a236c8d35598c2e010
# ║  0b81156bca55c3037af84daf2679ccc9356441b84c15ae44d3cc87a716680e97891779df97bf46e1864403f066845059692e5291f0b870b48b7762c78204aa53
# ║  6a75a84edc6679279dce42ed357f5eaecef4db704696f82555fd124eb0ba75ce09ed4686f526657f8b033395bfde70b2957b5f19097ea4361b3045a1e74f5401
# ║  c4a2cd59a05745de34dce7d21a85abe0b9d5a357743634cf1ac2ea8d69dd9a5c0a2629c776a1b075fbc44b00e54e36cc43a0f56a61e703e9262e90ffa2930619
# ║  e3406039e40361efe60faddeed6aa9824f1b0c9223ed885ec3eecaa0a796b522f37dd1ee38f414f743a23bfd7c26f4ea027da735092559decd549d51d6cab3fb
# ║  66a7e5371d2b7fd06a86a4520d56e27e9f63fd5be364a1af829b8ad486acde3692ca03dc2f63f3990e71317b234cbe66da39123d98dd414260e3429515aba5b2
# ║  10ddeb2edb7108d02e5d75f163573c5bbaeb37213724af5b8b6f89aac1342366e606c13fff2e9f1ebaeb0f6b8548b2cc2dec9da38cd5f78a74c4b6864132ab85
# ║  7eb8fc0645304feba72ec7ebb7e6daec6ed9d8e2d838ba8ea7ccccac1b1d81a4ddb5db10fd2aad3b22e5a25f0f401aa3b2a1697fbe1a51e0d1ffaf424fc5857a
# ║  d63ad586a1f0f3a543a24a6c0495d368be073b04344e8000b349706e301f3041a398bdd3bf180b50362d08cd8da2e5871c23027e3a71092ba33c0dcab9359bf3
# ║  f4f98ac21cbe1f8057f8490ec4a327715ea51803ff479d32a072b020600408b19d81ed9ee5f3b01a76068fddde57b4940d688daa237331161f749ee6173f7e4b
# ║  95aa62ccc1c028bfbd046d078b34d95913bd52047b9e7462153f82d839ccc795340f3e0a8d978643a052bda147dc71a43f8871bc5fbf2598959a82da907105ad
# ║  8d6113d3bfabb8921e57d6dbe3e3c487c8ae34077252f81ddcf951e071bd7741c4cf7da3584eaa3e569a23b104b23d9e362efbe662839f5725a86d665583cc12
# ║  da909a4da40b30e8c3b5651ff8c9e686a96ef992d9974ad3e5956789bc9285e83dbce1e248b7b2949e0a6c058e82399609d3d3cf6c2b0487783af8932cc1915c
# ║  77cd69c48085b94bbce9b0affdf07f9929b850160aedbaf5acf1ade5a25a2299628c117d6d764e1a537e76ea9be1466450f526b89060874bebb10620d97c28eb
# ║  47ed2a6531fe8da3a6c765b21ee4d036f5aed5eae9579472794055ed3b804211e0f9b9b8d6e0519129250255f9d30096f8cdc2633b1d026ec24322379110aeaa
# ║  9b774caab51e773bbf35f4fd84566c6fb2123880b382c4ba3ca96192d33cee29dc14eaf7da9a0cf7cbb8e2d0c9507eb4bd654162bdd7c2bb004b5215928cfa73
# ║  2cbb1d65645a0f7b3ed76109992baf7d2d0b97c717f6581b387a95fc642b18bc6d47a10ba7181423abfe31628c1fc2da8c5d51056d8dec3836420b43bea88c5a
# ║  a281a27f6a121d8132bcfdc0eece2274e3c2ce0edc3ba8ecaa43fb22ad0b404ea5a5f9776529562eb7c7b57c03769a675f5c4867dc5e30dafcd6c363bdf273fb
# ║  1134e49f67acae43d779da5812399283e83d289bb2f086573f12d9f2b784bcfe69e7fd7df1e62a63d9721f5a233f5ab379929f51a51f4d1b9d429997fba7e237
# ║  05e3ecda01ff41fb8c1ac18e3a9aaf2fe434308d42d8441f4173b1de155c91df842beade4e96a053478e289242abd915f81bb6ad1d1cd59e1150d313cbf685fd
# ║  de8a5c642857881a8ff409c77bbd82ee8e5f979918741d0a1fb7048bd13015ca3da4a37a0fb725aceb0eb4d97d7d63e1356007233b44ce5890b1c407ebe75e2e
# ║  9d24c42ced2804875ec3a7d433df7ffdacc9186480dfe8715aac000ec3a52fb25bdf482bae121ac1965c587c02f3f0e00962d23d60f2e9c38cd1a07f8cafcf17
# ║  4d3c86e265d794e7c95118fa750833ea51f27135a90512144ef95c10ad0fb9950c56752a568957a1fd94bb26020fd57f61fe494c889a5cd963bf036cf61ec945
# ║  f4fe554bef65ab7367e0763eaef8b7ce16e649a9c7b05ac64e076b2817fec6d45335d660c05da6fbc93349c1d8fa67f983a200e8dd5d297ff2fbeb4da9da9a4c
# ║  6b8c54e1609b38278d84f8f988c9fba0fdccba31b525a78d8a5913b0a757ff20f2d4f6428fa559fad10c2f3248e5437604cf751354d399c4ff258d00b2b54a86
# ║  e1e38cbb996f933e681762a13f08c35e99f1af68025912de4d7ef425898ca06d0dab01de949cc9b477922cdac83610d33fc47e90a0119ed2058fd2fd6d1da18b
# ║  58cf5056fb0f2ecc875c8fa2cbb540438e381b132da15cbe40bda397482d06ba58b9251cd900d4934165789d531f79b7e89ee919a0218cb16f205367904c786a
# ║  947804af67921d8e642274007302225b31b07edbb5afe91e41883c8b23738c071e94356a84343674c6e3947e7dc7879acc47ae5df2883051089bce6e99ba8c91
# ║  f33bc6679b462b35650449ca64c898b8be6ca335b920f37eb6b04f2ae8a5f2616f278ee4833abdb6726b10a3f024ab1bc46007e9bd3d782e98e96e1a66d4845a
# ║  b7e1647084c1aa6549b730cf205c794f8a38e13fd699ecbb65d96f6b7699409e654daceebe19845b0ef9e84b896b70b1a1ae70f61c8529d0e9d96a9345c3a655
# ║  3ff960b5f755ada3a571fbff61f6905c69215d1474ab0506763c9a6d7fda2a0b0f98e207b9191d2483e8932cfb024a91595ba8ecf3dbf8bbbf2aebc0c8a83c7f
# ║  add449bba311db364b60d0ea2e655e639581debf3932acfd7382514ff4ef5aa85fece0d32ffc0973f021589b32cbcf2bc858b7be0d2158e24d3cf73f821284dd
# ║  c99a68f3c00157e08ac26bc3b2c1b28c3650de9649a8e6151e7ac3701983da1e7e598ffe04b1f28cb5a470c535fc6c75df73aa12378ef3430a00d091518dc866
# ║  faedee3402560c6efb301dbd6825001180488db23783b24da383442593e00f2d38d67bb878042a559ea0bd93cab68889e9157664af12eb0e24cf2cc6576ad19a
# ║  cd64231c2c6a48415be881f5af3802d4432a9cd5c7462525f4fa47d7de3fe9f62e4ef8489d328e4625856eeeaa691a8e810a532c219af4b0a0d339119ae58666
# ║  66f3da6b407d09ab7a8a849297375959af9ee495e7c857b5682dd0e919f507aed9dfe716abeb2bb94470cd3f71fb1b038c39c907948da32b7955275f0a54fedd
# ║  12fadf1f23a5b154eee7169d6a1c37b61771efe7572442b83ebc2e32d117a48fc42660e3ea51db1b3f8acfa851f0ddfa388198c871edd011f88e43bdd9460986
# ║  342b16613bcc4c856e65f744d735e8619c39be11c1980e14810d8734aaa10a08d8770db59f8b0e347e9629e76cf86aa3f01cad3fbc62c87cddcd6349be6e2b2b
# ║  60c668669a63f81dca48758b72dae84470f900a94fb97dda3fe3bd3ac888fb2c86b6e16d94ace3adef54121908d9bedca1e7eb0934d9713de5f7bfe52d405ec7
# ║  6726f3aef24c59741f26c6b5f0d2ca3c9df7209315f8c7130b968e0a3781b7d4008dff48f8110d4e734589ea3c402e629921c7107e135c905b86ae0a28482b6c
# ║  d5295011021216238a45edff7c011bf48111dde021ff3190a2a7554985a6f9dd25381ae25e25be38982ff380f3d57f029ee64b5225d73d60837cef2125d606d8
# ║  92c0478f00c45b3f3ff11811aefd0bee817040a93b88e3d8ffcb66b2102f860d9f628c799bfb3af2200bbccaed5703f9e3357eb0802ef1fad637b9d67c16ea3d
# ║  c092a889cbb78683bb8e41f8d75174f22504aeff649f037fdb1d73fcedd091eaa412a5daae408325670476cf0aadf0e9e2f7470ba1174aac060313b678abb301
# ║  85a9ebad560021e44da722e6e52ce0bd58d0553e274ee2c89a74b7a952522411238ac202e6557879ea5cbd7635087204db5245bea2ac114a9d5b59612be8b202
# ║  ada83ea748003aa41cde79e7101e10664e9e2017162b6c18283dc423997e8fdf121bca00882ffe19501fb0ff1847be355a4802b672cfcead623373b1cd2750c3
# ║  ff789fc3f43164ab885cb23d8635db8ec495a7998f8fa2303d79d9953a78afd833946c4bf14d0495a99cc581eae2e423ac2517d49687c56b5b47a75d70edc058
# ║  7908aa3efb96c142717b37c5c99a7f978be117857ef1d69d28add2aeb5024e9be483deded29b8760bc73df1ad4573ae2023213e2196f9767a2a568f253b7571d
# ║  37aed3e0f6a274489c84de4d443e3f044a98a3421192647f7bc26af8a41e73d56b6f396f782ef4c22ba064f3573cc7167818b48a0b295eb0d13f554cf42f43c5
# ║  dc43efc0b1855100cf08856dfc894f4a80b9ae8cabc3c46d5aef6e45dde493d130d6b8a534a6a51ba2c36d3e382129b59b727dff7c74a6aee5bb1455e04c0497
# ║  5130ac1755e00f189680324cb61805723042b29ce27b4c107bece15c462e97943a8a56c39e415a7d7508729a554610cc0da622d966244c81997637e266b2845d
# ║  2f0b7122fa34ae3ede8635a02afe3945ea53bf3ba37b2512cd84de6b8caab613c8695c33927c89e3172391c99e78bca848c8fc2b728b0c5944833a893b35325d
# ║  d4bf9c81e36f479569f62bb6d8eb0e97231b0a50946225d3692607a13d25f74ca21a52a2d92ca0277a86f7b507d3096776c575e464cfe5c7cf75fdee6fb81d15
# ║  6b98b88f5040f26f59d6814b51514d9b6c7e17b7b9241ba734a09350fccbd9a19c2c1ff9d23543ed4c3bdd7f874ada11dc941a4fbafe6230a66c7a55337c627f
# ║  5509ac7840fbdb2d5f07376288b760a8328e46923e71d1b5b6f6807f82c2f35b48b24041dac71baa072377a5b305fa8ba11269bc585b21b6d01dd1152c21f4bf
# ║  96b45fbca2ea65d46bd55fec4019da64e57dfd51485d4487d4ec4ab710bfc418e2a00140c44c45fd778f6ea84a78b70e4d683f7ac926e090fc10cbdcd489b62d
# ║  9808bf0826768f63d6fb063e8e8143f16e8cbc437959a829327801c1d63f2d1c12f52a97553eb419117f7b6300d18afde98915e83f051b4e7026e4f872529559
# ║  be143da9493e03df07c8e31e471c9fc443115173c069f62474827749d6d8e30573322360be98f013a1a87dc414d2595b0396fb3b2a538891f82ed3726a3800cc
# ║  2640436466b2e0e1eb203d6581b3131528333a3e5fbabe317683878aa4a7b8edff394249acb5b8bfd207182a2c2e828a97aa020f4c90adb8b9edf21023000000
# ║  0000000000000000000000090e172129323b3d
# ╚═══ 1 ═══╝
