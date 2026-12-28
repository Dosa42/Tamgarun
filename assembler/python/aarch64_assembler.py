# UAGL ─ aarch64_assembler.py
#
# Copyright (c) 2026 Samet Doğan
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
# Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
# Commercial use needs a separate licence from Samet Doğan.

"""
UAGL v3 → AArch64 Assembler
=============================
Converts UAGL v3 .uagl source directly to GNU AArch64 assembly (.s).

Mapping table (canonical):
  △ func ○ p1─T1─p2─T2─RETTYPE ═╗  →  function prologue (STP, ADRP, etc.)
  ╚═══ N ═══╝                    →  epilogue / RET
  · name ─ TYPE ─ val ◇          →  stack slot allocation + init
  name ─ val ◇                   →  assignment (MOV/STR/LDR)
  Φ cond ═╗                      →  conditional branch (CBZ/CBNZ/B.cc)
  ▽ ═╗                           →  else clause (B + label)
  ⁿ cond ═╗                      →  loop (B + label at top)
  → val ◇                        →  return (MOV X0 + epilogue jump)
  □ ◇                            →  DSB SY + ISB
  ○ dst ─ SYSREG ◇               →  MRS dst, sysreg
  ○ SYSREG ─ src ◇               →  MSR sysreg, src
  Ω ○ args ◇                     →  SMC #0
  func ○ arg1 ─ arg2 ◇           →  BL func (args in X0..X7)
  ∅ ◇                            →  NOP
  /* comment */                   →  // comment
"""

import re
import os
import base64
import hashlib
import json
from pathlib import Path
from dataclasses import dataclass, field
from typing import Optional

# ---------------------------------------------------------------------------
# AArch64 register allocation (simplified linear)
# ---------------------------------------------------------------------------

# General purpose: X0..X7 = args/return, X8..X15 = caller-saved temp
# X19..X28 = callee-saved, X29=FP, X30=LR, X31=SP/XZR

# UAGL type → AArch64 register size
TYPE_TO_REG = {
    'UINT8': 'W', 'INT8': 'W',
    'UINT16': 'W', 'INT16': 'W',
    'UINT32': 'W', 'INT32': 'W',
    'UINT64': 'X', 'INT64': 'X',
    'FLOAT': 'S', 'DOUBLE': 'D',
    'BOOL': 'W', 'CHAR': 'W',
    'PTR': 'X', 'VOID': 'X',
    'GVector': 'X',
}

# Known AArch64 system registers
SYSREG_MAP = {
    'MPIDR_EL1':  'MPIDR_EL1',
    'CPACR_EL1':  'CPACR_EL1',
    'SCTLR_EL1':  'SCTLR_EL1',
    'DAIF':       'DAIF',
    'VBAR_EL1':   'VBAR_EL1',
    'ELR_EL1':    'ELR_EL1',
    'SPSR_EL1':   'SPSR_EL1',
    'SP_EL0':     'SP_EL0',
    'SP_EL1':     'SP_EL1',
    'TTBR0_EL1':  'TTBR0_EL1',
    'TTBR1_EL1':  'TTBR1_EL1',
    'TCR_EL1':    'TCR_EL1',
    'ESR_EL1':    'ESR_EL1',
    'FAR_EL1':    'FAR_EL1',
    'TPIDR_EL0':  'TPIDR_EL0',
    'TPIDR_EL1':  'TPIDR_EL1',
    'CNTPCT_EL0': 'CNTPCT_EL0',
    'CNTP_CTL_EL0': 'CNTP_CTL_EL0',
}

# UAGL comparison operators → AArch64 branch conditions
CMP_TO_BRANCH = {
    '>':  'B.GT', '<':  'B.LT',
    '>=': 'B.GE', '<=': 'B.LE',
    '△':  'B.EQ', '╱':  'B.NE',
    '∧':  'B.NE', '∨':  'B.NE',
}

# ---------------------------------------------------------------------------
# Token types
# ---------------------------------------------------------------------------

class TK:
    FUNC_DEF   = 'FUNC_DEF'     # △ name ○ params ─ RETTYPE ═╗
    BLOCK_OPEN = 'BLOCK_OPEN'   # ═╗
    BLOCK_CLOSE= 'BLOCK_CLOSE'  # ╚═══ N ═══╝
    VAR_DECL   = 'VAR_DECL'     # · name ─ TYPE ─ val ◇
    ASSIGN     = 'ASSIGN'       # name ─ val ◇  (or name ─ expr ◇)
    RETURN     = 'RETURN'       # → val ◇
    IF         = 'IF'           # Φ cond ═╗
    ELSE       = 'ELSE'         # ▽ ═╗
    LOOP       = 'LOOP'         # ⁿ cond ═╗
    CALL       = 'CALL'         # func ○ args ◇
    BARRIER    = 'BARRIER'      # □ ◇
    SCOPE      = 'SCOPE'        # ○ dst ─ SRC ◇  (MRS/MSR/cache)
    VALIDATE   = 'VALIDATE'     # Ω ○ args ◇  (SMC)
    NOP        = 'NOP'          # ∅ ◇
    PRAGMA     = 'PRAGMA'       # #PRAGMA ...
    COMMENT    = 'COMMENT'      # /* ... */
    MODULE_OPEN= 'MODULE_OPEN'  # ╔═ NAME ═╗
    STRUCT_DEF = 'STRUCT_DEF'   # □ name ═╗
    FIELD      = 'FIELD'        # ║  name ─ TYPE
    GLOBAL     = 'GLOBAL'       # · name ─ TYPE ─ val ◇  (top-level)
    TUPLE_RECV = 'TUPLE_RECV'   # ← a ─ b ─ fn ○ args ◇   (Bug #59: 2-tuple destructure)
    UNKNOWN    = 'UNKNOWN'


@dataclass
class Token:
    kind: str
    raw: str
    line_no: int
    data: dict = field(default_factory=dict)


# ---------------------------------------------------------------------------
# Lexer
# ---------------------------------------------------------------------------

FUNC_DEF_RE   = re.compile(r'^△\s+(\w+)\s*○\s*(.+?)\s*═╗\s*$')
VAR_DECL_RE   = re.compile(r'^(?:║\s*)+·\s+(\w+)\s*─\s*([\w\[\]@]+)\s*─\s*(.+?)\s*◇\s*$')
ASSIGN_RE     = re.compile(r'^(?:║\s*)+(\w[\w.]*(?:\[[^\]]+\])?(?:\s*─\s*△\s*\w+(?:\[[^\]]+\])?)*)\s*─\s*(.+?)\s*◇\s*$')
RETURN_RE     = re.compile(r'^(?:║\s*)*→\s+(.+?)\s*◇\s*$')
IF_RE         = re.compile(r'^(?:║\s*)*Φ\s+(.+?)\s*═╗\s*$')
ELSE_RE       = re.compile(r'^(?:║\s*)*▽\s*═╗\s*$')
LOOP_RE       = re.compile(r'^(?:║\s*)*ⁿ\s+(.+?)\s*═╗\s*$')
CALL_RE       = re.compile(r'^(?:║\s*)+(\w+)\s+○\s*(.*?)\s*◇\s*$')
BARRIER_RE    = re.compile(r'^(?:║\s*)*□\s*◇\s*$')
SCOPE_RE      = re.compile(r'^(?:║\s*)*○\s+(.+?)\s*◇\s*$')
VALIDATE_RE   = re.compile(r'^(?:║\s*)*Ω\s+○\s*(.*?)\s*◇\s*$')
NOP_RE        = re.compile(r'^(?:║\s*)*∅\s*◇\s*$')
BLOCK_CLOSE_RE= re.compile(r'^(?:║\s*)*╚═══\s*(\d+)\s*═══╝\s*$')
MODULE_OPEN_RE= re.compile(r'^╔═\s*(\w+)\s*═╗\s*$')
STRUCT_OPEN_RE= re.compile(r'^□\s+(\w+)\s*═╗\s*$')
FIELD_RE      = re.compile(r'^\s*║\s{1,2}(\w+)\s*─\s*([\w\[\]]+)\s*$')
PRAGMA_RE     = re.compile(r'^#PRAGMA\s+(.+)$')
COMMENT_RE    = re.compile(r'^\s*/\*.*\*/\s*$')
GLOBAL_RE     = re.compile(r'^·\s+(\w+)\s*─\s*([\w\[\]]+)\s*─\s*(.+?)\s*◇\s*$')
# Bug #59: tuple destructure — receive 2-value tuple from a function call.
#   ← a ─ b ─ fn ○ arg1 ─ arg2 ◇   (a ← X0, b ← X1)
# Matches BEFORE ASSIGN_RE because `←` is non-word so ASSIGN_RE wouldn't match
# anyway, but order kept explicit for safety.
TUPLE_RECV_RE = re.compile(r'^(?:║\s*)+←\s+(\w+)\s*─\s*(\w+)\s*─\s*(\w+)\s*○\s*(.*?)\s*◇\s*$')


_INLINE_COMMENT_RE = re.compile(r'\s*/\*[^*]*(?:\*(?!/)[^*]*)*\*/\s*$')
_BLOCK_COMMENT_OPEN_RE = re.compile(r'/\*')
_BLOCK_COMMENT_CLOSE_RE = re.compile(r'\*/')


def _collapse_multiline_array_globals(src: str) -> str:
    """Pre-pass: collapse multi-line array initializers into single lines.

    Recognized open: line of form `· NAME ─ TYPE[N] ─ {` (brace at end).
    Recognized close: any line whose stripped content is `}` or `} ◇`,
    optionally prefixed with `║`.
    Body lines: `║  v1, v2, v3,` — strip `║` and trailing comma.

    Turns the multi-line block into:  `· NAME ─ TYPE[N] ─ [v1,v2,v3] ◇`
    so the existing GLOBAL_RE matches.
    """
    lines = src.split('\n')
    out = []
    i = 0
    open_re = re.compile(r'^(·\s+\w+\s*─\s*\w+\[\d+\]\s*─\s*)\{\s*$')
    close_re = re.compile(r'^(?:║\s*)*\}\s*(?:◇\s*)?$')
    while i < len(lines):
        m = open_re.match(lines[i].strip())
        if not m:
            out.append(lines[i])
            i += 1
            continue
        prefix = m.group(1)
        values = []
        i += 1
        while i < len(lines):
            stripped = lines[i].strip()
            if close_re.match(stripped) or stripped.startswith('╚═══'):
                break
            l = stripped
            if l.startswith('║'):
                l = l.lstrip('║').strip()
            l = l.rstrip(',').strip()
            if l:
                for tok in l.split(','):
                    tok = tok.strip()
                    if tok:
                        values.append(tok)
            i += 1
        i += 1  # consume the closing line
        out.append(f"{prefix}[{','.join(values)}] ◇")
    return '\n'.join(out)


def lex_uagl(src: str) -> list[Token]:
    src = _collapse_multiline_array_globals(src)
    tokens = []
    in_block_comment = False
    for no, raw in enumerate(src.split('\n'), 1):
        line = raw.strip()
        if not line:
            continue

        if in_block_comment:
            tokens.append(Token(TK.COMMENT, raw, no, {'text': line}))
            if _BLOCK_COMMENT_CLOSE_RE.search(line):
                in_block_comment = False
            continue
        if _BLOCK_COMMENT_OPEN_RE.search(line) and not _BLOCK_COMMENT_CLOSE_RE.search(line):
            tokens.append(Token(TK.COMMENT, raw, no, {'text': line}))
            in_block_comment = True
            continue

        if not (line.startswith('/*') and line.endswith('*/')):
            line = _INLINE_COMMENT_RE.sub('', line)
            if not line:
                continue

        if m := PRAGMA_RE.match(line):
            tokens.append(Token(TK.PRAGMA, raw, no, {'value': m.group(1)}))
        elif COMMENT_RE.match(line) or line.startswith('//'):
            tokens.append(Token(TK.COMMENT, raw, no, {'text': line}))
        elif m := MODULE_OPEN_RE.match(line):
            tokens.append(Token(TK.MODULE_OPEN, raw, no, {'name': m.group(1)}))
        elif m := STRUCT_OPEN_RE.match(line):
            tokens.append(Token(TK.STRUCT_DEF, raw, no, {'name': m.group(1)}))
        elif m := FIELD_RE.match(line):
            tokens.append(Token(TK.FIELD, raw, no, {'name': m.group(1), 'type': m.group(2)}))
        elif m := BLOCK_CLOSE_RE.match(line):
            tokens.append(Token(TK.BLOCK_CLOSE, raw, no, {'depth': int(m.group(1))}))
        elif m := FUNC_DEF_RE.match(line):
            tokens.append(Token(TK.FUNC_DEF, raw, no, {
                'name': m.group(1), 'params_raw': m.group(2)
            }))
        elif m := VAR_DECL_RE.match(line):
            tokens.append(Token(TK.VAR_DECL, raw, no, {
                'name': m.group(1), 'type': m.group(2), 'value': m.group(3)
            }))
        elif m := GLOBAL_RE.match(line):
            tokens.append(Token(TK.GLOBAL, raw, no, {
                'name': m.group(1), 'type': m.group(2), 'value': m.group(3)
            }))
        elif m := TUPLE_RECV_RE.match(line):
            tokens.append(Token(TK.TUPLE_RECV, raw, no, {
                'var1': m.group(1), 'var2': m.group(2),
                'func': m.group(3), 'args': m.group(4),
            }))
        elif m := RETURN_RE.match(line):
            tokens.append(Token(TK.RETURN, raw, no, {'value': m.group(1)}))
        elif m := IF_RE.match(line):
            tokens.append(Token(TK.IF, raw, no, {'cond': m.group(1)}))
        elif ELSE_RE.match(line):
            tokens.append(Token(TK.ELSE, raw, no))
        elif m := LOOP_RE.match(line):
            tokens.append(Token(TK.LOOP, raw, no, {'cond': m.group(1)}))
        elif BARRIER_RE.match(line):
            tokens.append(Token(TK.BARRIER, raw, no))
        elif m := VALIDATE_RE.match(line):
            tokens.append(Token(TK.VALIDATE, raw, no, {'args': m.group(1)}))
        elif m := SCOPE_RE.match(line):
            tokens.append(Token(TK.SCOPE, raw, no, {'args': m.group(1)}))
        elif NOP_RE.match(line):
            tokens.append(Token(TK.NOP, raw, no))
        elif m := CALL_RE.match(line):
            tokens.append(Token(TK.CALL, raw, no, {
                'func': m.group(1), 'args': m.group(2)
            }))
        elif m := ASSIGN_RE.match(line):
            tokens.append(Token(TK.ASSIGN, raw, no, {
                'target': m.group(1), 'value': m.group(2)
            }))
        else:
            if line and not line.startswith('╔') and not line.startswith('╚') and '║' not in line[:2]:
                tokens.append(Token(TK.UNKNOWN, raw, no))

    return tokens


# ---------------------------------------------------------------------------
# Code generator state
# ---------------------------------------------------------------------------

@dataclass
class FuncState:
    name: str
    params: list           # [(name, type), ...]
    ret_type: str
    locals: dict           # name → (stack_offset, type)
    stack_size: int = 0
    label_counter: int = 0
    depth: int = 0         # block nesting
    stack_alloc_idx: int = -1   # index of placeholder line in out[] for prologue SUB SP

    def next_label(self, prefix='L') -> str:
        self.label_counter += 1
        return f".{self.name}_{prefix}{self.label_counter}"

    def alloc_local(self, name: str, utype: str) -> int:
        """Allocate stack slot, return offset from SP. Offsets start at 0
        and grow upward, each slot rounded up to 8-byte alignment."""
        size = type_size(utype)
        aligned = (size + 7) & ~7
        offset = self.stack_size
        self.stack_size += aligned
        self.locals[name] = (offset, utype)
        return offset

    def offset_of(self, name: str) -> Optional[int]:
        if name in self.locals:
            return self.locals[name][0]
        return None

    def type_of(self, name: str) -> str:
        if name in self.locals:
            return self.locals[name][1]
        # Bug #41: globals weren't visible to type_of, so &global ─ △ field
        # accesses fell through to UINT64 → INT32 stride fallback.
        if name in _GLOBAL_TABLE:
            return _GLOBAL_TABLE[name]
        return 'UINT64'


def type_size(utype: str) -> int:
    """Return byte size of UAGL type. Recurses into user structs via the
    layout cache; empty/unsized arrays default to 8 (PTR)."""
    sz, _ = _type_size_align(utype) if '@' not in utype else (8, 8)
    if utype.strip() == 'VOID':
        return 0
    return sz


def reg_for(name: str, state: FuncState, size: str = 'X') -> str:
    """Map a UAGL variable name to an AArch64 register or memory ref"""
    # Check if it's a parameter (X0..X7)
    for i, (pname, ptype) in enumerate(state.params):
        if pname == name:
            prefix = TYPE_TO_REG.get(ptype, 'X')
            return f"{prefix}{i}"
    # Check if it's a local
    off = state.offset_of(name)
    if off is not None:
        return f"[X29, #{off}]"
    # Assume global / extern
    return f"// global {name}"


_TYPE_TOKEN_RE = re.compile(r'^@?[A-Za-z_][\w]*(?:\[\d+\])?$')

def _looks_like_type(tok: str) -> bool:
    """A type token is one of: built-in primitives (UINT8/INT32/PTR/...),
    user struct names (KeccakState, Poly, ...), pointer-to-anything (@T),
    or sized array (T[N])."""
    return bool(_TYPE_TOKEN_RE.match(tok)) and (
        tok.startswith('@') or
        tok in {'UINT8','INT8','UINT16','INT16','UINT32','INT32','UINT64','INT64',
                'U8','S8','U16','S16','U32','S32','U64','S64',
                'FLOAT','DOUBLE','BOOL','CHAR','VOID','PTR','GVector'} or
        '[' in tok or
        # User-defined struct: starts with uppercase letter
        (tok[0:1].isupper() and not tok.isupper())
    )


def parse_params(raw: str) -> tuple[list, str]:
    """Parse 'p1 ─ T1 ─ p2 ─ T2 ─ RETTYPE' → ([(p1,T1),(p2,T2)], RETTYPE)
    Last token is always the return type."""
    parts = [p.strip() for p in re.split(r'\s*─\s*', raw) if p.strip()]
    if not parts:
        return [], 'VOID'
    ret_type = parts[-1]
    body = parts[:-1]
    params = []
    i = 0
    while i < len(body):
        name = body[i]
        if i + 1 < len(body) and _looks_like_type(body[i + 1]):
            params.append((name, body[i + 1]))
            i += 2
        else:
            params.append((name, 'UINT64'))
            i += 1
    return params, ret_type


def parse_condition(cond: str) -> tuple[str, str, str]:
    """
    Parse 'a > b', 'a △ b', 'a < b' etc.
    Returns (lhs, op, rhs)
    """
    for op in ['>=', '<=', '△', '╱', '∧', '∨', '>', '<', '==', '!=']:
        if op in cond:
            parts = cond.split(op, 1)
            return parts[0].strip(), op, parts[1].strip()
    # Single operand — test non-zero
    return cond.strip(), '╱', '0'


def _strip_outer_parens(s: str) -> str:
    """Strip a single layer of balanced outer parens, repeatedly."""
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        depth = 0
        balanced_at_end = True
        for i, c in enumerate(s):
            if c == '(': depth += 1
            elif c == ')': depth -= 1
            if depth == 0 and i < len(s) - 1:
                balanced_at_end = False
                break
        if not balanced_at_end:
            return s
        s = s[1:-1].strip()
    return s


# Precedence (lowest first) — outer split tries lowest precedence first.
# Right-to-left scan within a precedence class for left-associative grouping.
_BINOP_PRECEDENCE = [
    ('|',),
    ('^',),
    ('&',),
    ('<<', '>>'),
    ('+', '-'),
    ('*', '/', '%'),
]


# Module-level struct table threaded by AArch64Generator before each gen() call.
# Lookup `_STRUCT_TABLE[struct_name][field_name] -> field_type`.
_STRUCT_TABLE: dict = {}

# Module-level global array element-type registry. Populated as each .uagl file
# is compiled (so cross-file lookups work in the multi-file build pipeline).
# Maps global symbol name -> declared element type ("U64", "INT32", ...).
# Without this, the codegen would default every global array to INT32 — which
# breaks U64 arrays (e.g. KECCAK_RC) by reading 4-byte slices with sign
# extension instead of full 8-byte lanes.
_GLOBAL_TABLE: dict = {}


def _elem_log2(elem: str) -> int:
    """log2(byte stride) for an element type. Falls through to struct sizes
    via `_STRUCT_TABLE` when `elem` names a user struct: returns log2 of the
    struct size when it's a power of two (e.g. Poly = 1024B → 10).

    For non-power-of-two struct sizes, returns 3 (8-byte) — callers that need
    accurate strides for those should compute `MUL idx, sizeof(struct)` and
    not rely on `LSL #N`. We don't currently have that case in the codebase.
    """
    if elem in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
        return 0
    if elem in ('UINT16', 'U16', 'INT16', 'S16'):
        return 1
    if elem in ('UINT32', 'U32', 'INT32', 'S32', 'FLOAT'):
        return 2
    if elem in _STRUCT_TABLE:
        _, total = _compute_struct_layout(elem)
        if total > 0 and (total & (total - 1)) == 0:
            return total.bit_length() - 1
    return 3


def _struct_field_elem_stride(struct_name: str, field_name: str,
                               default_elem: str = 'INT32') -> tuple:
    """Look up element type & log2 stride for a struct array field.
    Returns (elem_type_name, log2_stride). Falls back to default_elem
    when the lookup fails (unknown struct or field — typical for cross-file
    references that this single-file compiler doesn't resolve)."""
    sname = struct_name.lstrip('@')
    fields = _STRUCT_TABLE.get(sname, {})
    ftype = fields.get(field_name)
    if ftype and '[' in ftype:
        elem = ftype[:ftype.index('[')]
    else:
        elem = default_elem
    return elem, _elem_log2(elem)


def _global_array_elem_stride(name: str, default_elem: str = 'INT32') -> tuple:
    """Look up element type & log2 stride for a global array (or scalar).
    Falls back to default_elem when the symbol isn't registered."""
    elem = _GLOBAL_TABLE.get(name, default_elem)
    return elem, _elem_log2(elem)


# Cached struct layouts: name → ({field: byte_offset}, total_size_bytes)
_STRUCT_LAYOUTS: dict = {}


def _type_size_align(ftype: str) -> tuple:
    """Return (size_bytes, alignment_bytes) for a UAGL type, recursing into
    nested struct fields when needed."""
    ftype = ftype.strip().lstrip('@')
    # Pointer (anything starting with @) — handled by lstrip above when called
    # from inside a struct field; explicit pointer types map here too.
    if ftype == 'PTR':
        return 8, 8
    # Array T[N]
    m = re.match(r'^([A-Za-z_]\w*)\s*\[(\d+)\]$', ftype)
    if m:
        elem_t, n = m.group(1), int(m.group(2))
        elem_sz, elem_align = _type_size_align(elem_t)
        return n * elem_sz, elem_align
    # Primitives
    prim = {
        'U8': 1, 'UINT8': 1, 'I8': 1, 'INT8': 1, 'BOOL': 1, 'CHAR': 1,
        'U16': 2, 'UINT16': 2, 'I16': 2, 'INT16': 2,
        'U32': 4, 'UINT32': 4, 'I32': 4, 'INT32': 4, 'S32': 4, 'FLOAT': 4,
        'U64': 8, 'UINT64': 8, 'I64': 8, 'INT64': 8, 'S64': 8,
        'F64': 8, 'DOUBLE': 8, 'GVector': 32,
    }
    if ftype in prim:
        sz = prim[ftype]
        return sz, sz if sz <= 8 else 8
    # Nested struct
    if ftype in _STRUCT_TABLE:
        layout, total = _compute_struct_layout(ftype)
        return total, 8
    # Unknown — treat as pointer-sized
    return 8, 8


def _compute_struct_layout(struct_name: str) -> tuple:
    """Resolve struct field offsets + total size, with natural alignment per
    field. Result cached so repeated lookups don't re-walk the field map.
    Returns ({field_name: byte_offset}, total_size_bytes)."""
    if struct_name in _STRUCT_LAYOUTS:
        return _STRUCT_LAYOUTS[struct_name]
    fields = _STRUCT_TABLE.get(struct_name, {})
    layout: dict = {}
    offset = 0
    max_align = 1
    # Pre-seed cache to allow self-referential pointers (rare but safe).
    _STRUCT_LAYOUTS[struct_name] = (layout, 0)
    for fname, ftype in fields.items():
        sz, align = _type_size_align(ftype)
        if align > 1:
            offset = (offset + align - 1) & ~(align - 1)
        layout[fname] = offset
        offset += sz
        if align > max_align:
            max_align = align
    if max_align > 1:
        offset = (offset + max_align - 1) & ~(max_align - 1)
    result = (layout, offset)
    _STRUCT_LAYOUTS[struct_name] = result
    return result


def _field_offset(struct_name: str, field_name: str) -> int:
    """Look up byte offset of a field within a struct (after layout caching)."""
    sname = struct_name.lstrip('@')
    layout, _ = _compute_struct_layout(sname)
    return layout.get(field_name, 0)


def _field_type(struct_name: str, field_name: str) -> str:
    """Return the declared type of a struct field, or '' if unknown."""
    sname = struct_name.lstrip('@')
    return _STRUCT_TABLE.get(sname, {}).get(field_name, '')


def _emit_struct_base_addr(name: str, declared_type: str, reg: str,
                            state: 'FuncState', out: list) -> None:
    """Put the address of `name` (a local struct/array, global struct/array,
    or pointer param) into `reg`. For a pointer param the spill slot already
    holds the pointer value we want; for an inline struct/array local we
    materialise the address as `X29 + offset`; for a non-pointer global we
    materialise via `ADRP + ADD :lo12:` (NOT `LDR`, which would dereference)."""
    is_pointer = declared_type.startswith('@') or declared_type == 'PTR'
    off = state.offset_of(name) if state else None
    if off is not None and not is_pointer:
        for ln in _aarch64_addsub_imm_lines('ADD', reg, 'X29', off,
                                            f"// &{name}"):
            out.append(ln)
        return
    # Bug #42: non-pointer global (struct/array buffer) — materialise its address,
    # don't dereference. Without this, &_dbg_t_global ─ △ vec[0] would emit
    # `LDR X0, [X9]`, treating the buffer as a pointer to itself.
    if name in _GLOBAL_TABLE and not is_pointer:
        out.append(f"\tADRP\t{reg}, {name}")
        out.append(f"\tADD\t{reg}, {reg}, :lo12:{name}\t// &{name} (global)")
        return
    emit_load_value(name, reg, state, out)


def _fp_ldr_lines(dst_reg: str, off: int, comment: str = '') -> list:
    """`LDR dst, [X29, #off]` with a fallback for offsets beyond the 12-bit
    scaled-immediate range (max ~32760 for X-register loads). Big offsets get
    materialised via X16 (IP0, scratch per AArch64 ABI) and a 0-offset load."""
    if 0 <= off <= 32760 and off % 8 == 0:
        return [f"\tLDR\t{dst_reg}, [X29, #{off}]\t{comment}"]
    lines = _aarch64_addsub_imm_lines('ADD', 'X16', 'X29', off,
                                       f'// big-off addr ({off})')
    lines.append(f"\tLDR\t{dst_reg}, [X16]\t{comment}")
    return lines


def _fp_str_lines(src_reg: str, off: int, comment: str = '') -> list:
    if 0 <= off <= 32760 and off % 8 == 0:
        return [f"\tSTR\t{src_reg}, [X29, #{off}]\t{comment}"]
    lines = _aarch64_addsub_imm_lines('ADD', 'X16', 'X29', off,
                                       f'// big-off addr ({off})')
    lines.append(f"\tSTR\t{src_reg}, [X16]\t{comment}")
    return lines


def _decode_uagl_string(raw: str) -> bytearray:
    """Decode a UAGL string literal payload (between the quotes) into bytes.
    Supports the C-style escapes commonly needed for UART/log strings:
    \\n \\r \\t \\\\ \\" \\' \\0 \\xHH. Other backslashes pass through literally."""
    out = bytearray()
    i = 0
    while i < len(raw):
        c = raw[i]
        if c == '\\' and i + 1 < len(raw):
            esc = raw[i+1]
            if   esc == 'n':  out.append(0x0a); i += 2
            elif esc == 'r':  out.append(0x0d); i += 2
            elif esc == 't':  out.append(0x09); i += 2
            elif esc == '\\': out.append(0x5c); i += 2
            elif esc == '"':  out.append(0x22); i += 2
            elif esc == "'":  out.append(0x27); i += 2
            elif esc == '0':  out.append(0x00); i += 2
            elif esc == 'x' and i + 3 < len(raw):
                try:
                    out.append(int(raw[i+2:i+4], 16)); i += 4
                except ValueError:
                    out.append(ord(c)); i += 1
            else:
                out.append(ord(c)); i += 1
        else:
            out.extend(c.encode('utf-8'))
            i += 1
    return out


def _aarch64_addsub_imm_lines(op: str, dst: str, src: str, imm: int, comment: str = '') -> list:
    """Encode `op dst, src, #imm` legally for AArch64.
    AArch64 ADD/SUB takes a 12-bit unsigned immediate, optionally shifted left 12.
    For values that don't fit, splits into multiple instructions or uses X9 scratch."""
    if imm == 0:
        # Caller wants `dst = src` (typically `X11 = X29` for the local at
        # offset 0). Returning [] worked when callers initialized dst to src
        # earlier, but for fresh writes (e.g. `X11 = &local0`) it left the
        # destination uninitialized → silent garbage reads. Emit MOV when the
        # registers differ; skip when they're identical (true no-op).
        if dst == src:
            return []
        return [f"\tMOV\t{dst}, {src}\t{comment} // imm=0 → MOV"]
    high = imm & ~0xFFF       # multiple-of-4096 part
    low  = imm & 0xFFF        # remainder 0..4095
    if high == 0:
        return [f"\t{op}\t{dst}, {src}, #{low}\t{comment}"]
    if (high >> 12) <= 0xFFF:
        # Encodable as shifted-12: emit shifted then optional low remainder
        lines = [f"\t{op}\t{dst}, {src}, #{high >> 12}, LSL #12\t{comment}"]
        if low:
            lines.append(f"\t{op}\t{dst}, {dst}, #{low}")
        return lines
    # Too big for either form — load into X9 scratch then register form
    lines = [f"\tMOVZ\tX9, #{imm & 0xFFFF}"]
    if (imm >> 16) & 0xFFFF:
        lines.append(f"\tMOVK\tX9, #{(imm >> 16) & 0xFFFF}, LSL #16")
    if (imm >> 32) & 0xFFFF:
        lines.append(f"\tMOVK\tX9, #{(imm >> 32) & 0xFFFF}, LSL #32")
    lines.append(f"\t{op}\t{dst}, {src}, X9\t{comment}")
    return lines


def _has_top_level(s: str, ch: str) -> bool:
    """True if `ch` appears at paren+bracket depth 0 in s."""
    paren = bracket = 0
    for c in s:
        if c == '(': paren += 1
        elif c == ')': paren -= 1
        elif c == '[': bracket += 1
        elif c == ']': bracket -= 1
        elif paren == 0 and bracket == 0 and c == ch:
            return True
    return False


def _split_binop(s: str):
    """Find the lowest-precedence top-level binary op.
    Returns (lhs, op, rhs) or None.
    Tracks (), [] depth and stops scanning at the leftmost top-level ○ (call) —
    everything from the call's function name onwards is treated as an atomic
    call expression, so ops inside call arguments don't get picked up."""
    s = _strip_outer_parens(s)

    # Find leftmost top-level ○; restrict scan to before its function name.
    call_start = len(s)
    paren = bracket = 0
    for i, c in enumerate(s):
        if c == '(': paren += 1
        elif c == ')': paren -= 1
        elif c == '[': bracket += 1
        elif c == ']': bracket -= 1
        elif paren == 0 and bracket == 0 and c == '○':
            j = i - 1
            while j >= 0 and s[j].isspace(): j -= 1
            while j >= 0 and (s[j].isalnum() or s[j] == '_'): j -= 1
            call_start = j + 1
            break

    for ops in _BINOP_PRECEDENCE:
        paren = bracket = 0
        i = call_start - 1
        while i >= 0:
            c = s[i]
            if c == ')': paren += 1
            elif c == '(': paren -= 1
            elif c == ']': bracket += 1
            elif c == '[': bracket -= 1
            elif paren == 0 and bracket == 0:
                for op in ops:
                    L = len(op)
                    if i - L + 1 >= 0 and s[i-L+1:i+1] == op:
                        lhs = s[:i-L+1].strip()
                        rhs = s[i+1:].strip()
                        if lhs and rhs:
                            return lhs, op, rhs
            i -= 1
    return None


def _operand_aarch64_type(operand: str, state: FuncState) -> str:
    """Best-effort type inference for an operand string.

    Recognises params/locals via the function state, globals via
    `_GLOBAL_TABLE`, and array subscripts (returning the element type).
    Falls back to UINT64 — that's the historical default and the codegen
    treats it as an unsigned 64-bit register, which is wrong for signed
    operations but harmless when widening multiplies are not involved.
    """
    operand = operand.strip()
    # Strip outer parens (binop wraps subexpressions in parens)
    while operand.startswith('(') and operand.endswith(')') and _has_top_level(operand[1:-1], ' '):
        # Only strip when balanced — bail on unbalanced cases
        try:
            stripped = _strip_outer_parens(operand)
            if stripped == operand:
                break
            operand = stripped
        except Exception:
            break
    if state:
        for pname, ptype in state.params:
            if pname == operand:
                return ptype
        if state.offset_of(operand) is not None:
            return state.type_of(operand)

    # Bug #44: struct field subscript: obj ─ △ field[idx] — element type from field type
    m = re.match(r'^(\w+)\s*─\s*△\s*(\w+)\s*\[[^\]]+\]$', operand)
    if m:
        obj, field = m.group(1), m.group(2)
        obj_t = None
        if state:
            for pname, ptype in state.params:
                if pname == obj:
                    obj_t = ptype.lstrip('@')
                    break
            if obj_t is None and state.offset_of(obj) is not None:
                obj_t = state.type_of(obj).lstrip('@')
        if obj_t is None and obj in _GLOBAL_TABLE:
            obj_t = _GLOBAL_TABLE[obj].lstrip('@')
        if obj_t:
            elem, _log2 = _struct_field_elem_stride(obj_t, field)
            return elem

    # Struct field (no subscript): obj ─ △ field
    m = re.match(r'^(\w+)\s*─\s*△\s*(\w+)$', operand)
    if m:
        obj, field = m.group(1), m.group(2)
        obj_t = None
        if state:
            for pname, ptype in state.params:
                if pname == obj:
                    obj_t = ptype.lstrip('@')
                    break
            if obj_t is None and state.offset_of(obj) is not None:
                obj_t = state.type_of(obj).lstrip('@')
        if obj_t:
            ftype = _field_type(obj_t, field)
            if ftype:
                return ftype.split('[')[0]

    # Array subscript: return element type (decays @T or T[N] to T)
    m = re.match(r'^(\w+)\[([^\]]+)\]$', operand)
    if m:
        arr = m.group(1)
        arr_t = None
        if state and state.offset_of(arr) is not None:
            arr_t = state.type_of(arr)
        if arr_t is None:
            arr_t = _GLOBAL_TABLE.get(arr)
        if arr_t:
            arr_t = arr_t.strip()
            if arr_t.startswith('@'):
                return arr_t[1:]
            if '[' in arr_t:
                return arr_t[:arr_t.index('[')]
            return arr_t

    # Bare global symbol
    if re.match(r'^[A-Za-z_]\w*$', operand) and operand in _GLOBAL_TABLE:
        return _GLOBAL_TABLE[operand]

    return 'UINT64'


def emit_load_value(val: str, reg: str, state: FuncState, out: list,
                    result_type: str = 'UINT64'):
    """Emit instruction to load a value into a register.

    Priority order:
      1. Immediate integer
      2. Zero/null/bool
      3. UAGL ─ ─ (add/increment)
      4. Outer parens stripped, recurse
      5. Array subscript arr[idx]
      6. Float literal
      7. Binary operator (precedence-aware, with register save/restore)
      8. Arrow/field access obj ─ △ field
      9. Function call result
      10. Parameter register
      11. Local variable
      12. Global symbol (ADRP)
    """
    import struct as _struct
    val = val.strip().rstrip('◇').strip()
    if not val:
        out.append(f"\tMOV\t{reg}, XZR")
        return

    # 1. Immediate integer (decimal, hex 0x..., binary 0b...)
    int_match = re.match(r'^(-?)(0x[0-9a-fA-F]+|0b[01]+|\d+)$', val)
    if int_match:
        n = int(int_match.group(2), 0)
        if int_match.group(1) == '-':
            n = -n
        if n == 0:
            out.append(f"\tMOV\t{reg}, XZR")
        elif 0 <= n <= 0xFFFF:
            out.append(f"\tMOV\t{reg}, #{n}")
        elif -0x8000 <= n < 0:
            out.append(f"\tMOVN\t{reg}, #{(~n) & 0xFFFF}")
        else:
            # Large positive: use MOVZ + MOVK
            out.append(f"\tMOVZ\t{reg}, #{n & 0xFFFF}")
            if (n >> 16) & 0xFFFF:
                out.append(f"\tMOVK\t{reg}, #{(n >> 16) & 0xFFFF}, LSL #16")
            if n > 0xFFFFFFFF and (n >> 32) & 0xFFFF:
                out.append(f"\tMOVK\t{reg}, #{(n >> 32) & 0xFFFF}, LSL #32")
            if n > 0xFFFFFFFFFFFF and (n >> 48) & 0xFFFF:
                out.append(f"\tMOVK\t{reg}, #{(n >> 48) & 0xFFFF}, LSL #48")
        return

    # 2. Named zero/null/bool
    if val in ('0', 'NULL', 'false', 'VOID'):
        out.append(f"\tMOV\t{reg}, XZR"); return
    if val in ('1', 'true'):
        out.append(f"\tMOV\t{reg}, #1"); return

    # 3. UAGL ─ ─ (add/increment): "a ─ ─ b" means a + b
    m = re.match(r'^(.+?)\s*─\s*─\s*(.+)$', val)
    if m:
        lhs_e = m.group(1).strip()
        rhs_e = m.group(2).strip()
        emit_load_value(lhs_e, 'X9',  state, out, _operand_aarch64_type(lhs_e, state))
        out.append("\tSTR\tX9, [SP, #-16]!")
        emit_load_value(rhs_e, 'X10', state, out, _operand_aarch64_type(rhs_e, state))
        out.append("\tLDR\tX9, [SP], #16")
        out.append(f"\tADD\t{reg}, X9, X10")
        return

    # 4. Outer parens — strip and recurse
    if val.startswith('(') and val.endswith(')'):
        stripped = _strip_outer_parens(val)
        if stripped != val:
            emit_load_value(stripped, reg, state, out, result_type)
            return

    # 5. Array subscript: arr[idx_expr]  (idx_expr can be any expression)
    m = re.match(r'^(\w+)\[([^\]]+)\]$', val)
    if m:
        arr_name, idx_expr = m.group(1), m.group(2).strip()
        # Special-case `mem[addr]` — raw byte-address dereference for MMIO.
        # Standard array subscript would scale by element stride (LSL #2/#3),
        # but MMIO drivers (UART, GIC, etc.) need direct `LDR Wn, [addr]`.
        # Width defaults to 32-bit (W register) since that's the typical
        # MMIO width on AArch64. (For 8/16/64-bit MMIO add `mem8/mem16/mem64`
        # later if needed.)
        if arr_name == 'mem':
            emit_load_value(idx_expr, 'X10', state, out)
            wreg = 'W' + reg[1:] if reg.startswith('X') else reg
            out.append(f"\tLDR\t{wreg}, [X10]\t// mem[addr] MMIO read 32-bit")
            return
        emit_load_value(idx_expr, 'X10', state, out)
        off = state.offset_of(arr_name) if state else None
        if off is not None:
            arr_type = state.type_of(arr_name)
            # Pointer slot (param or local @T): LDR the address out of the slot.
            # Inline array slot (local T[N]): the slot itself IS the storage,
            # so just take its address with ADD.
            if arr_type.startswith('@') or arr_type == 'PTR':
                out.append(f"\tLDR\tX11, [X29, #{off}]\t// load ptr {arr_name}")
            else:
                for ln in _aarch64_addsub_imm_lines('ADD', 'X11', 'X29', off):
                    out.append(ln)
        else:
            out.append(f"\tADRP\tX11, {arr_name}")
            out.append(f"\tADD\tX11, X11, :lo12:{arr_name}")
        # Element stride based on type. For pointers @T, element type is T.
        # For inline arrays T[N], also T. For globals, look up the registered
        # element type (so U64 arrays like KECCAK_RC are loaded as 8-byte lanes,
        # not sign-extended 4-byte words at the wrong stride).
        if off is not None:
            tname = state.type_of(arr_name)
            if tname.startswith('@'):
                elem_t = tname[1:]
            elif '[' in tname:
                elem_t = tname[:tname.index('[')]
            else:
                elem_t = tname
        else:
            elem_t, _ = _global_array_elem_stride(arr_name)

        wreg = 'W' + reg[1:] if reg.startswith('X') else reg
        if elem_t in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
            out.append(f"\tLDRB\t{wreg}, [X11, X10]\t// {arr_name}[idx] byte")
        elif elem_t in ('INT32', 'S32'):
            out.append(f"\tLDRSW\t{reg}, [X11, X10, LSL #2]\t// {arr_name}[idx] INT32")
        elif elem_t in ('UINT32', 'U32'):
            out.append(f"\tLDR\t{wreg}, [X11, X10, LSL #2]\t// {arr_name}[idx] U32")
        else:
            out.append(f"\tLDR\t{reg}, [X11, X10, LSL #3]\t// {arr_name}[idx] 8B")
        return

    # 5b. Unary minus prefix: -expr  → load expr, NEG it
    if val.startswith('-') and not re.match(r'^-?\d+$', val):
        inner = val[1:].strip()
        if inner:
            emit_load_value(inner, reg, state, out, result_type)
            out.append(f"\tNEG\t{reg}, {reg}")
            return

    # 5b'. Bitwise NOT prefix: ~expr  → load expr, MVN
    if val.startswith('~'):
        inner = val[1:].strip()
        if inner:
            emit_load_value(inner, reg, state, out, result_type)
            out.append(f"\tMVN\t{reg}, {reg}")
            return

    # 5c. Address-of: &var  /  &arr[idx]  /  &obj ─ △ field  /  &obj ─ △ field[idx]
    if val.startswith('&'):
        inner = val[1:].strip()
        # &name → address of variable
        if re.match(r'^\w+$', inner):
            if state and state.offset_of(inner) is not None:
                for ln in _aarch64_addsub_imm_lines('ADD', reg, 'X29', state.offset_of(inner)):
                    out.append(ln)
            else:
                out.append(f"\tADRP\t{reg}, {inner}")
                out.append(f"\tADD\t{reg}, {reg}, :lo12:{inner}")
            return
        # &arr[idx_expr] → arr base + idx * sizeof(elem)
        m = re.match(r'^(\w+)\[([^\]]+)\]$', inner)
        if m:
            arr, idx = m.group(1), m.group(2).strip()
            emit_load_value(idx, 'X10', state, out)
            off = state.offset_of(arr) if state else None
            if off is not None:
                arr_type = state.type_of(arr)
                # Pointer/array param: LOAD the pointer value out of the spill slot
                if arr_type.startswith('@') or arr_type == 'PTR':
                    out.append(f"\tLDR\t{reg}, [X29, #{off}]\t// load ptr {arr}")
                    elem_t = arr_type[1:] if arr_type.startswith('@') else 'UINT8'
                else:
                    for ln in _aarch64_addsub_imm_lines('ADD', reg, 'X29', off):
                        out.append(ln)
                    elem_t = arr_type[:arr_type.index('[')] if '[' in arr_type else arr_type
            else:
                out.append(f"\tADRP\t{reg}, {arr}")
                out.append(f"\tADD\t{reg}, {reg}, :lo12:{arr}")
                elem_t, _ = _global_array_elem_stride(arr)
            log2 = _elem_log2(elem_t)
            if log2 == 0:
                out.append(f"\tADD\t{reg}, {reg}, X10\t// &{arr}[idx] byte addr")
            else:
                out.append(f"\tADD\t{reg}, {reg}, X10, LSL #{log2}\t// &{arr}[idx] {elem_t}")
            return
        # &obj ─ △ field[idx] → obj_ptr + field_offset + idx * stride
        m = re.match(r'^(\w+)\s*─\s*△\s*(\w+)\s*\[([^\]]+)\]$', inner)
        if m:
            obj, field, idx = m.group(1), m.group(2), m.group(3).strip()
            obj_t = state.type_of(obj) if state else '@'
            elem, log2 = _struct_field_elem_stride(obj_t, field)
            f_off = _field_offset(obj_t, field)
            _emit_struct_base_addr(obj, obj_t, reg, state, out)
            if f_off:
                for ln in _aarch64_addsub_imm_lines('ADD', reg, reg, f_off,
                                                    f"// .{field} offset"):
                    out.append(ln)
            emit_load_value(idx, 'X10', state, out)
            out.append(f"\tADD\t{reg}, {reg}, X10, LSL #{log2}\t// &.{field}[idx] {elem}")
            return
        # &obj ─ △ field → obj_ptr + field_offset
        m = re.match(r'^(\w+)\s*─\s*△\s*(\w+)$', inner)
        if m:
            obj, field = m.group(1), m.group(2)
            obj_t = state.type_of(obj) if state else '@'
            f_off = _field_offset(obj_t, field)
            _emit_struct_base_addr(obj, obj_t, reg, state, out)
            if f_off:
                for ln in _aarch64_addsub_imm_lines('ADD', reg, reg, f_off,
                                                    f"// &.{field}"):
                    out.append(ln)
            else:
                out.append(f"\t// &.{field}  (offset 0)")
            return

    # 5d. Struct field with subscript: obj ─ △ field[idx]
    m = re.match(r'^(\w+)\s*─\s*△\s*(\w+)\s*\[([^\]]+)\]$', val)
    if m:
        obj, field, idx = m.group(1), m.group(2), m.group(3).strip()
        obj_t = state.type_of(obj) if state else '@'
        elem, log2 = _struct_field_elem_stride(obj_t, field)
        f_off = _field_offset(obj_t, field)
        _emit_struct_base_addr(obj, obj_t, 'X11', state, out)
        if f_off:
            for ln in _aarch64_addsub_imm_lines('ADD', 'X11', 'X11', f_off,
                                                f"// .{field} offset"):
                out.append(ln)
        emit_load_value(idx, 'X10', state, out)
        wreg = 'W' + reg[1:] if reg.startswith('X') else reg
        if elem in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
            out.append(f"\tLDRB\t{wreg}, [X11, X10]\t// .{field}[idx] byte")
        elif elem in ('INT32', 'S32'):
            out.append(f"\tLDRSW\t{reg}, [X11, X10, LSL #{log2}]\t// .{field}[idx] INT32")
        elif elem in ('UINT32', 'U32', 'FLOAT'):
            out.append(f"\tLDR\t{wreg}, [X11, X10, LSL #{log2}]\t// .{field}[idx] U32")
        elif log2 > 3:
            # Bug #43: struct/large-element field — value-load is impossible
            # (struct doesn't fit in a register, and AArch64 LDR LSL max is #3).
            # Return the address instead — caller is invariably passing it as a
            # pointer argument (e.g. `u ─ △ vec[i]` to a fn taking @Poly).
            out.append(f"\tADD\t{reg}, X11, X10, LSL #{log2}\t// &.{field}[idx] {elem} (addr)")
        else:
            out.append(f"\tLDR\t{reg}, [X11, X10, LSL #{log2}]\t// .{field}[idx] 8B")
        return

    # 6. Float literal — compare as integer bits (kappa thresholds)
    try:
        f = float(val)
        bits = _struct.unpack('<I', _struct.pack('<f', f))[0]
        lo16 = bits & 0xFFFF
        hi16 = (bits >> 16) & 0xFFFF
        out.append(f"\tMOVZ\tW9, #{lo16:#06x}  // float {f} lo")
        if hi16:
            out.append(f"\tMOVK\tW9, #{hi16:#06x}, LSL #16  // float {f} hi")
        if reg != 'X9' and reg != 'W9':
            out.append(f"\tMOV\t{reg}, X9  // float {f}")
        return
    except (ValueError, Exception):
        pass

    # 6b. Function call (must come before binary op so `f ○ a * b` parses as
    # call with arg `a * b`, not as `(f ○ a) * b`).
    if _has_top_level(val, '○'):
        m = re.match(r'^(\w+)\s*○\s*(.*)$', val)
        if m:
            emit_call(m.group(1), m.group(2), state, out)
            if reg != 'X0':
                out.append(f"\tMOV\t{reg}, X0")
            return

    # 7. Binary operator (precedence-aware, paren-aware, with register save/restore)
    binop = _split_binop(val)
    if binop:
        lhs_e, op, rhs_e = binop
        lhs_t = _operand_aarch64_type(lhs_e, state)
        rhs_t = _operand_aarch64_type(rhs_e, state)
        emit_load_value(lhs_e, 'X9', state, out, lhs_t)
        # Save outer X9 across rhs computation (which also uses X9 internally)
        out.append("\tSTR\tX9, [SP, #-16]!")
        emit_load_value(rhs_e, 'X10', state, out, rhs_t)
        out.append("\tLDR\tX9, [SP], #16")

        signed = lhs_t.startswith('INT') or rhs_t.startswith('INT') \
                 or result_type.startswith('INT')
        if op == '*':
            # SMULL/UMULL Wd, Wn, Wm — genuine 32×32 → 64 widening, reads ONLY
            # the low 32 bits of each X register. Safe ONLY when both operands
            # are actually 32-bit; otherwise upper bits silently truncate.
            #
            # Bugs #67 + #70 root-caused here: U64×U64 (or default-typed
            # literal × U64) was emitting UMULL Wd, …, losing high bits.
            # Examples:
            #   • X25519 fe_mul `38 * prod` where prod ≤ 2^34 (Bug #70)
            #   • ChaCha20 U32 ADD/LSL accumulation past 2^32 (Bug #67's
            #     multiplication-path sister case)
            #
            # Fix: only widen when BOTH operands are demonstrably 32-bit-or-
            # smaller. Anything 64-bit (or unknown / default UINT64) uses
            # `MUL Xd, X9, X10` — 64×64 → low 64, C `uint64_t *` semantics.
            _NARROW_TYPES = ('INT32', 'UINT32', 'INT16', 'UINT16',
                             'INT8',  'UINT8',  'BOOL',  'CHAR',  'BYTE',
                             'S32',   'U32',    'S16',   'U16',   'S8', 'U8')
            lhs_narrow = lhs_t in _NARROW_TYPES
            rhs_narrow = rhs_t in _NARROW_TYPES
            if result_type in ('INT64', 'UINT64', 'S64', 'U64') \
                    and lhs_narrow and rhs_narrow:
                # Genuine 32×32 → 64 widening
                if signed:
                    out.append(f"\tSMULL\t{reg}, W9, W10")
                else:
                    out.append(f"\tUMULL\t{reg}, W9, W10")
            else:
                # 64×64 → 64 (low bits) — same as C's uint64_t * uint64_t.
                # Result truncates naturally on store to narrower destination.
                out.append(f"\tMUL\t{reg}, X9, X10")
        elif op == '/':
            out.append(f"\t{'SDIV' if signed else 'UDIV'}\t{reg}, X9, X10")
        elif op == '%':
            div = 'SDIV' if signed else 'UDIV'
            out.append(f"\t{div}\tX11, X9, X10")
            out.append(f"\tMSUB\t{reg}, X11, X10, X9")
        elif op == '<<':
            out.append(f"\tLSL\t{reg}, X9, X10")
        elif op == '>>':
            # Arithmetic shift for signed, logical for unsigned
            out.append(f"\t{'ASR' if signed else 'LSR'}\t{reg}, X9, X10")
        else:
            ops = {'+':'ADD', '-':'SUB', '&':'AND', '|':'ORR', '^':'EOR'}
            out.append(f"\t{ops.get(op,'ADD')}\t{reg}, X9, X10")
        return

    # 7. Arrow/field (multi-level + optional trailing subscript):
    #    obj ─ △ f1 [─ △ f2 [─ △ f3 …]] [\[idx\]]
    # Walks the struct layout cache, adding each field's byte offset to the
    # base pointer, then emits a final LDR sized to the leaf type.
    m = re.match(r'^(\w+)((?:\s*─\s*△\s*\w+)+)(?:\s*\[([^\]]+)\])?$', val)
    if m:
        obj, fields_raw, idx = m.group(1), m.group(2), m.group(3)
        obj_t = state.type_of(obj) if state else '@'
        cur_t = obj_t.lstrip('@').strip()
        if '[' in cur_t:
            cur_t = cur_t[:cur_t.index('[')]
        _emit_struct_base_addr(obj, obj_t, reg, state, out)
        leaf_t = cur_t
        for fld in re.findall(r'─\s*△\s*(\w+)', fields_raw):
            f_off = _field_offset(cur_t, fld)
            if f_off:
                for ln in _aarch64_addsub_imm_lines('ADD', reg, reg, f_off,
                                                    f"// .{fld}"):
                    out.append(ln)
            ftype = _field_type(cur_t, fld)
            inner = ftype.lstrip('@').strip()
            if '[' in inner:
                inner = inner[:inner.index('[')]
            cur_t = inner
            leaf_t = inner
        wreg = 'W' + reg[1:] if reg.startswith('X') else reg
        if idx:
            emit_load_value(idx.strip(), 'X10', state, out)
            log2 = _elem_log2(leaf_t)
            if leaf_t in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
                out.append(f"\tLDRB\t{wreg}, [{reg}, X10]")
            elif leaf_t in ('INT32', 'S32'):
                out.append(f"\tLDRSW\t{reg}, [{reg}, X10, LSL #{log2}]")
            elif leaf_t in ('UINT32', 'U32', 'FLOAT'):
                out.append(f"\tLDR\t{wreg}, [{reg}, X10, LSL #{log2}]")
            else:
                out.append(f"\tLDR\t{reg}, [{reg}, X10, LSL #{log2}]")
        else:
            if leaf_t in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
                out.append(f"\tLDRB\t{wreg}, [{reg}]")
            elif leaf_t in ('INT32', 'S32'):
                out.append(f"\tLDRSW\t{reg}, [{reg}]")
            elif leaf_t in ('UINT32', 'U32', 'FLOAT'):
                out.append(f"\tLDR\t{wreg}, [{reg}]")
            else:
                out.append(f"\tLDR\t{reg}, [{reg}]")
        return

    # 8. Function call result: func ○ args
    m = re.match(r'^(\w+)\s*○\s*(.*)$', val)
    if m:
        emit_call(m.group(1), m.group(2), state, out)
        if reg != 'X0':
            out.append(f"\tMOV\t{reg}, X0")
        return

    # 9. Local variable (params are spilled into locals at function entry,
    #    so this branch finds both params and proper locals via the same
    #    [X29, #off] mechanism — robust against X0..X7 clobber by BL calls.)
    if state:
        off = state.offset_of(val)
        if off is not None:
            # For signed 32-bit locals, sign-extend on load. A foreign function
            # that writes the local via an `@INT32` pointer uses `STR W` (4B)
            # which leaves the upper 32 bits of the 8-byte slot stale (= 0
            # from zero-init). A subsequent 64-bit `LDR X` then reads a
            # spurious positive value where the source was negative — breaking
            # signed compares like `Φ a0 > 0` in `use_hint` (Bug #49).
            ltype = state.type_of(val) if hasattr(state, 'type_of') else ''
            if ltype in ('INT32', 'S32') and reg.startswith('X'):
                out.append(f"\tLDRSW\t{reg}, [X29, #{off}]\t// signed-load INT32 local")
            else:
                out.append(f"\tLDR\t{reg}, [X29, #{off}]")
            return

    # 11. Global symbol (ADRP + LDR)
    # Sanity: must be a valid asm symbol (alphanumeric + underscore)
    if re.match(r'^[A-Za-z_]\w*$', val):
        out.append(f"\tADRP\tX9, {val}")
        out.append(f"\tADD\tX9, X9, :lo12:{val}")
        out.append(f"\tLDR\t{reg}, [X9]")
        return

    # Fallback
    out.append(f"\t// unresolved: {val}")


def _split_call_args(args_raw: str) -> list:
    """Split call args on ─ at paren+bracket depth 0 only.
    UAGL field-access subexpressions like `obj ─ △ field` stay together."""
    args_raw = args_raw.rstrip().rstrip('◇').rstrip()
    parts = []
    paren = bracket = 0
    cur = []
    i = 0
    while i < len(args_raw):
        c = args_raw[i]
        if c == '(': paren += 1
        elif c == ')': paren -= 1
        elif c == '[': bracket += 1
        elif c == ']': bracket -= 1
        elif paren == 0 and bracket == 0 and c == '─':
            # Look ahead: if this ─ is followed by `△` (field accessor),
            # it's NOT an arg separator — keep accumulating.
            rest = args_raw[i+1:].lstrip()
            if rest.startswith('△'):
                cur.append(c)
                i += 1
                continue
            piece = ''.join(cur).strip()
            if piece:
                parts.append(piece)
            cur = []
            i += 1
            continue
        cur.append(c)
        i += 1
    last = ''.join(cur).strip()
    if last:
        parts.append(last)
    return parts


def emit_call(func: str, args_raw: str, state: FuncState, out: list):
    """Emit BL function call, loading args into X0..X7"""
    args = _split_call_args(args_raw)

    # Bug #56: __memcpy(dst, src, n) intrinsic — inline byte-copy loop
    # instead of `BL memcpy`. Saves a stack frame and eliminates the need
    # to provide a libc-style memcpy on bare-metal. Replaces 4-line UAGL
    # byte-copy loops that recur 5+ times in sign/verify/keygen.
    if func == '__memcpy':
        if len(args) != 3:
            out.append(f"\t// __memcpy expects (dst, src, n), got {len(args)} args")
            return
        emit_load_value(args[0], 'X0', state, out)   # dst
        emit_load_value(args[1], 'X1', state, out)   # src
        emit_load_value(args[2], 'X2', state, out)   # n (count in bytes)
        # Inline byte-copy loop. Use a unique label per call site.
        tag = state.next_label('memcpy') if state else '.memcpy_tmp'
        out.append(f"{tag}_top:")
        out.append(f"\tCBZ\tX2, {tag}_end")
        out.append(f"\tLDRB\tW9, [X1], #1")
        out.append(f"\tSTRB\tW9, [X0], #1")
        out.append(f"\tSUB\tX2, X2, #1")
        out.append(f"\tB\t{tag}_top")
        out.append(f"{tag}_end:")
        return

    # Bug #57: __asm__("raw asm") inline — emit the literal asm directly.
    # Useful for system register access (MSR/MRS), cache ops (DC/IC),
    # barriers (DSB/ISB), interrupt control. Multi-line strings split on
    # \n. Arguments cannot be passed (UAGL doesn't have asm constraints);
    # use the surrounding UAGL code to set up registers, then __asm__ to
    # execute the privileged op, then read results from registers.
    if func == '__asm__':
        if len(args) != 1 or not args[0].strip().startswith('"'):
            out.append(f"\t// __asm__ expects single string literal, got: {args}")
            return
        raw = args[0].strip()[1:-1]
        text = _decode_uagl_string(raw).decode('utf-8', errors='replace')
        for line in text.split('\n'):
            line = line.strip()
            if line:
                out.append(f"\t{line}")
        return

    # Bug #56b: __memset(dst, byte_val, n) — inline byte-set loop.
    if func == '__memset':
        if len(args) != 3:
            out.append(f"\t// __memset expects (dst, byte_val, n), got {len(args)} args")
            return
        emit_load_value(args[0], 'X0', state, out)
        emit_load_value(args[1], 'X9', state, out)
        emit_load_value(args[2], 'X2', state, out)
        tag = state.next_label('memset') if state else '.memset_tmp'
        out.append(f"{tag}_top:")
        out.append(f"\tCBZ\tX2, {tag}_end")
        out.append(f"\tSTRB\tW9, [X0], #1")
        out.append(f"\tSUB\tX2, X2, #1")
        out.append(f"\tB\t{tag}_top")
        out.append(f"{tag}_end:")
        return

    # Bug #58: function pointer call. If `func` is a local variable or a
    # global that holds a function address (typically declared as `· name ─
    # U64 ─ &target_fn ◇`), we need an INDIRECT call (BLR Xn) instead of the
    # direct `BL <symbol>`. Heuristic: `func` is in a known variable table.
    # Direct calls (named functions) hit BL via the else branch.
    is_indirect = False
    if state and state.offset_of(func) is not None:
        is_indirect = True   # local var
    elif func in _GLOBAL_TABLE:
        is_indirect = True   # global var

    if is_indirect:
        # Resolve target into X9 BEFORE loading args (X0..X7), since arg loads
        # may clobber X9 themselves. Spill X9 across arg loads via the stack.
        emit_load_value(func, 'X9', state, out)
        out.append("\tSTR\tX9, [SP, #-16]!\t// spill fn ptr across arg loads")
        for i, arg in enumerate(args[:8]):
            emit_load_value(arg, f"X{i}", state, out)
        out.append("\tLDR\tX9, [SP], #16\t// reload fn ptr")
        out.append(f"\tBLR\tX9\t// indirect call via {func}")
        return

    # Load arguments (direct call)
    for i, arg in enumerate(args[:8]):
        dst_reg = f"X{i}"
        emit_load_value(arg, dst_reg, state, out)

    # Handle special builtins
    if func == 'println':
        out.append(f"\tBL\tuagl_println")
    elif func == 'print':
        out.append(f"\tBL\tuagl_print")
    else:
        out.append(f"\tBL\t{func}")


def emit_comparison(cond: str, true_label: str, state: FuncState, out: list):
    """Emit compare + branch instruction"""
    lhs, op, rhs = parse_condition(cond)

    # Load lhs into X9
    emit_load_value(lhs, 'X9', state, out)

    # Special: single value test
    if rhs == '0' and op in ('╱', '!='):
        out.append(f"\tCBNZ\tX9, {true_label}")
        return
    if rhs == '0' and op in ('△', '=='):
        out.append(f"\tCBZ\tX9, {true_label}")
        return

    # Load rhs into X10
    emit_load_value(rhs, 'X10', state, out)
    out.append(f"\tCMP\tX9, X10")

    branch = CMP_TO_BRANCH.get(op, 'B.NE')
    out.append(f"\t{branch}\t{true_label}")


def emit_scope(args: str, state: FuncState, out: list):
    """○ args ◇ — MRS/MSR/cache/SP set/SP read"""
    args = args.strip()

    # MRS: ○ dst ─ SYSREG
    m = re.match(r'^(\w+)\s*─\s*(\w+)$', args)
    if m:
        dst, sysreg = m.group(1), m.group(2)
        if sysreg.upper() in SYSREG_MAP:
            out.append(f"\tMRS\tX9, {SYSREG_MAP[sysreg.upper()]}")
            # Store to local or param
            off = state.offset_of(dst)
            if off:
                out.append(f"\tSTR\tX9, [X29, #{off}]")
            else:
                out.append(f"\tMOV\tX0, X9\t// {dst} = {sysreg}")
            return
        # MSR: ○ SYSREG ─ src
        if dst.upper() in SYSREG_MAP:
            emit_load_value(sysreg, 'X9', state, out)
            out.append(f"\tMSR\t{SYSREG_MAP[dst.upper()]}, X9")
            return

    # SP set: ○ stack_base ◇ (stack pointer init)
    if re.match(r'^\w+$', args):
        varname = args
        off = state.offset_of(varname)
        if off:
            out.append(f"\tLDR\tX9, [X29, #{off}]")
        else:
            out.append(f"\tADRP\tX9, {varname}")
            out.append(f"\tADD\tX9, X9, :lo12:{varname}")
        out.append(f"\tMOV\tSP, X9\t// set SP from {varname}")
        return

    # Cache flush: ○ addr ◇
    m = re.match(r'^(\w+)$', args)
    if m:
        addr = m.group(1)
        emit_load_value(addr, 'X9', state, out)
        out.append(f"\tDC\tCIVAC, X9")
        return

    out.append(f"\t// SCOPE: {args}")


# ---------------------------------------------------------------------------
# Main code generator
# ---------------------------------------------------------------------------

class AArch64Generator:
    """Generates AArch64 GNU assembly from UAGL v3 token stream"""

    def __init__(self, source_name: str = ''):
        self.source_name = source_name
        self.out: list[str] = []
        self.func: Optional[FuncState] = None
        self.in_struct = False
        self.in_module = False
        self.block_stack: list[dict] = []  # if/loop block contexts
        self.globals: list[dict] = []
        self.structs: list[dict] = []
        # String literals declared as local CHAR/U8 array initializers get
        # staged here and emitted in .rodata at file footer (see
        # `_emit_local_decl` string branch + `_emit_file_footer` rodata block).
        self._rodata_strings: list = []   # [(label, bytes, original_quoted_str)]
        # When an `if` body closes without an inline `▽` (else marker), the
        # closer leaves an unfinished jump-over-else dangling. The next token
        # decides what happens: a standalone `▽ ═╗` block consumes it as the
        # else clause; anything else means there was no else, and we just
        # materialise the end label here.
        self._pending_if_end: Optional[str] = None

    def _struct_field_type(self, struct_name: str, field_name: str) -> Optional[str]:
        """Look up a struct field's declared type. Strip leading '@' from
        struct_name (so '@KeccakState' resolves to 'KeccakState')."""
        sname = struct_name.lstrip('@')
        for s in self.structs:
            if s['name'] == sname:
                for f in s['fields']:
                    if f['name'] == field_name:
                        return f['type']
        return None

    def _array_field_stride(self, struct_name: str, field_name: str,
                             default_elem: str = 'INT32') -> tuple:
        """Return (elem_type, log2_stride) for a struct field that is an
        array. Falls back to default_elem if the struct/field can't be
        resolved (cross-file struct or pre-existing tests)."""
        ftype = self._struct_field_type(struct_name, field_name)
        if ftype and '[' in ftype:
            elem = ftype[:ftype.index('[')]
        else:
            elem = default_elem
        if elem in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
            return elem, 0
        if elem in ('UINT16', 'U16', 'INT16', 'S16'):
            return elem, 1
        if elem in ('UINT32', 'U32', 'INT32', 'S32', 'FLOAT'):
            return elem, 2
        return elem, 3   # default 8-byte (UINT64/INT64/PTR/DOUBLE/struct ptr)

    def emit(self, line: str = ''):
        self.out.append(line)

    def gen(self, tokens: list[Token]) -> str:
        self._emit_file_header()

        # Pre-pass: register all STRUCT_DEF + FIELD tokens into the global table
        # BEFORE generating function bodies, so field-access codegen can resolve
        # struct field types (cross-file works because the table is module-level
        # and persists across assemble_uagl calls).
        cur_struct = None
        for tok in tokens:
            if tok.kind == TK.STRUCT_DEF:
                cur_struct = tok.data['name']
                _STRUCT_TABLE.setdefault(cur_struct, {})
            elif tok.kind == TK.FIELD and cur_struct is not None:
                _STRUCT_TABLE[cur_struct][tok.data['name']] = tok.data['type']
            elif tok.kind == TK.BLOCK_CLOSE and cur_struct is not None:
                cur_struct = None

        for tok in tokens:
            # If a previous if-close left a pending end label and this token
            # isn't the standalone else marker, materialise it now — the if
            # had no else, so the jump-over-else target lands right here.
            if (self._pending_if_end is not None
                    and tok.kind != TK.ELSE
                    and tok.kind != TK.COMMENT):
                self.emit(f"{self._pending_if_end}:")
                self._pending_if_end = None
            self._dispatch(tok)
        if self._pending_if_end is not None:
            self.emit(f"{self._pending_if_end}:")
            self._pending_if_end = None

        self._emit_file_footer()
        return '\n'.join(self.out)

    def _dispatch(self, tok: Token):
        k = tok.kind

        if k == TK.PRAGMA:
            self.emit(f"\t// #PRAGMA {tok.data['value']}")
        elif k == TK.COMMENT:
            text = tok.data.get('text', '').strip('/* ').strip(' */')
            self.emit(f"\t// {text}")
        elif k == TK.MODULE_OPEN:
            self.in_module = True
            self.emit(f"\n\t// MODULE: {tok.data['name']}")
        elif k == TK.STRUCT_DEF:
            self.in_struct = True
            self.structs.append({'name': tok.data['name'], 'fields': []})
            self.emit(f"\t// STRUCT {tok.data['name']}")
        elif k == TK.FIELD and self.in_struct:
            if self.structs:
                self.structs[-1]['fields'].append(tok.data)
        elif k == TK.GLOBAL:
            self._emit_global(tok.data)
        elif k == TK.FUNC_DEF:
            self._begin_function(tok)
        elif k == TK.BLOCK_CLOSE:
            self._end_block(tok)
        elif k == TK.VAR_DECL and self.func:
            self._emit_local_decl(tok.data)
        elif k == TK.ASSIGN and self.func:
            self._emit_assign(tok.data)
        elif k == TK.RETURN and self.func:
            self._emit_return(tok.data)
        elif k == TK.TUPLE_RECV and self.func:
            self._emit_tuple_recv(tok.data)
        elif k == TK.IF and self.func:
            self._emit_if(tok.data)
        elif k == TK.ELSE and self.func:
            self._emit_else()
        elif k == TK.LOOP and self.func:
            self._emit_loop(tok.data)
        elif k == TK.CALL and self.func:
            emit_call(tok.data['func'], tok.data.get('args', ''), self.func, self.out)
        elif k == TK.BARRIER:
            self.emit(f"\tDSB\tSY")
            self.emit(f"\tISB")
        elif k == TK.SCOPE and self.func:
            emit_scope(tok.data['args'], self.func, self.out)
        elif k == TK.VALIDATE and self.func:
            args = tok.data.get('args', '')
            arg_list = [a.strip() for a in re.split(r'\s*─\s*', args) if a.strip()]
            for i, a in enumerate(arg_list[:4]):
                emit_load_value(a, f'X{i}', self.func, self.out)
            self.emit(f"\tSMC\t#0")
        elif k == TK.NOP:
            self.emit(f"\tNOP")

    # ── File header ──────────────────────────────────────────────────────────

    def _emit_file_header(self):
        self.emit(f"// Generated by UAGL v3 → AArch64 Assembler")
        self.emit(f"// Source: {self.source_name}")
        self.emit(f"// AArch64 GNU assembly (AArch64 ELF)")
        self.emit(f"")
        self.emit(f"\t.arch\tarmv8-a")
        self.emit(f"\t.text")
        self.emit(f"")

    def _emit_file_footer(self):
        # Data section for globals. Array element width must match the type the
        # loads use as stride (`LSL #2` for U32, `LSL #3` for U64). Emitting
        # everything as `.quad` would silently corrupt U32 arrays (e.g.
        # KECCAK_ROT[N] would read the high half of the previous .quad as 0).
        # Scalars stay 8-byte for simplicity — `LDR W` still reads the low 32.
        if self.globals:
            self.emit(f"\n\t.section\t.data")
            # Bug #55 + Bug #72: globals with a concrete initializer are CONST
            # tables (DILITHIUM_ZETAS, KECCAK_RC, AES_RCON, CHACHA20_C0,
            # DILITHIUM_K, banner strings, …) — they belong in .rodata so a
            # stray runtime write traps instead of silently corrupting the
            # lookup. Globals with init=`0` are zero-init buffers, and `&symbol`
            # scalars are function-pointer-swap globals (Bug #58) — both stay
            # in .data (writable).
            current_section = '.data'
            for g in self.globals:
                name = g['name']
                utype = g['type']
                val   = (g.get('value', '0') or '0').strip()
                # Per-global section selector
                want_section = '.data'
                if '[' in utype and (
                    (val.startswith('[') and val.endswith(']')) or
                    (val.startswith('{') and val.endswith('}')) or   # Bug #72
                    (val.startswith('"') and val.endswith('"'))
                ):
                    want_section = '.rodata'
                elif '[' not in utype:
                    # Bug #72: scalar global with concrete non-zero integer
                    # literal → .rodata (it's a const lookup value, not a
                    # runtime-mutable buffer). Zero-init scalars and `&symbol`
                    # pointers stay in .data.
                    try:
                        if int(val, 0) != 0:
                            want_section = '.rodata'
                    except (ValueError, TypeError):
                        pass
                if want_section != current_section:
                    self.emit(f"\t.section\t{want_section}")
                    current_section = want_section

                is_array = '[' in utype
                # Element size & directive picked from the declared type.
                # Scalars emit `.quad` (8 bytes) for codegen simplicity, so they
                # need 8-byte alignment regardless of declared width — emitting
                # `.align 2` (4-byte) would silently mis-align and trip every
                # subsequent `LDR X` access into the data section.
                if is_array:
                    elem_t = utype[:utype.index('[')].strip()
                    elem_sz, directive, align_log2 = self._global_emit_shape(elem_t)
                else:
                    elem_t = utype.strip()
                    elem_sz, directive, _ = self._global_emit_shape(elem_t)
                    align_log2 = 3   # scalar always emits .quad

                # Struct element types (e.g. `Poly[30]`, `Polyveck`): use the
                # struct's actual byte size, not the 8-byte default. Without
                # this, `Poly[30]` allocated 240B (= 30 × 8B) instead of 30720B,
                # causing every write to A[1..29] to corrupt later globals
                # (Bug #48 — root cause of sign hang & verify -1 in Faz 10b/c).
                if elem_t in _STRUCT_TABLE:
                    _, struct_sz = _compute_struct_layout(elem_t)
                    elem_sz = struct_sz
                    align_log2 = 3
                    directive = '.skip'  # not really emitted; .zero is used below

                self.emit(f"\t.global\t{name}")
                self.emit(f"\t.align\t{align_log2}")
                self.emit(f"{name}:")

                # String literal initializer: value is `"text..."` (Bug #51).
                # Common UART banner / log strings: `· s ─ U8[16] ─ "Hello\n"`.
                # Decode standard C escapes (\n \r \t \\ \" \0 \xHH) into bytes,
                # emit as `.ascii` + `.zero` padding to the declared length.
                # If no NUL is present in the literal AND there's room, append
                # one — most callers (uart_puts) expect a NUL terminator.
                if (is_array and elem_t in ('U8', 'UINT8', 'CHAR', 'INT8', 'I8', 'BOOL')
                        and val.startswith('"') and val.endswith('"') and len(val) >= 2):
                    decoded = _decode_uagl_string(val[1:-1])
                    declared = 1
                    m_count = re.search(r'\[(\d+)\]', utype)
                    if m_count:
                        declared = int(m_count.group(1))
                    if 0 not in decoded and len(decoded) < declared:
                        decoded.append(0)   # auto-NUL terminate
                    if len(decoded) > declared:
                        decoded = decoded[:declared]
                    # Emit as .byte 0xNN, ... — works even with embedded NULs
                    # (which `.ascii "..."` would terminate early on some asms).
                    self.emit(f"\t.byte\t{', '.join(f'0x{b:02x}' for b in decoded)}\t// {val}")
                    if len(decoded) < declared:
                        self.emit(f"\t.zero\t{declared - len(decoded)}")
                    continue

                # Array initializer: value is "[v1,v2,v3,...]" or "{v1,v2,...}".
                # Bug #61: single-line `· name ─ U8[N] ─ {v1,v2,...} ◇` was
                # emitting `.zero N` because we only checked for `[...]`. The
                # multi-line preprocessor (`_collapse_multiline_array_globals`)
                # converts `{...}` to `[...]` for multi-line cases, but
                # single-line never went through it. Now we accept both.
                if is_array and (
                    (val.startswith('[') and val.endswith(']')) or
                    (val.startswith('{') and val.endswith('}'))
                ):
                    elems = [e.strip() for e in val[1:-1].split(',') if e.strip()]
                    declared = 1
                    m_count = re.search(r'\[(\d+)\]', utype)
                    if m_count:
                        declared = int(m_count.group(1))
                    for e in elems[:declared]:
                        try:
                            n = int(e, 0)
                            self.emit(f"\t{directive}\t{n}")
                        except ValueError:
                            self.emit(f"\t{directive}\t0  // unparsed: {e}")
                    if declared > len(elems):
                        self.emit(f"\t.zero\t{(declared - len(elems)) * elem_sz}")
                    continue

                # Struct-typed scalar global: emit zero-filled buffer of total
                # struct size (avoids emitting an 8-byte .quad for a 6144-byte
                # Polyveck, which would silently truncate every store past byte 7).
                if not is_array and elem_t in _STRUCT_TABLE:
                    self.emit(f"\t.zero\t{elem_sz}\t// struct {elem_t} ({elem_sz}B)")
                    continue

                # Array global with single-value initializer (= 0 typically):
                # use .zero to get the EXACT byte count. Previously we emitted
                # `.quad 0` (8 bytes regardless of elem width) + `.zero (N-1)*elem_sz`
                # which over-allocated by 8-elem_sz bytes for U8/U16/U32 arrays —
                # silently corrupting subsequent globals' addresses (Bug #47).
                if is_array:
                    m_count = re.search(r'\[(\d+)\]', utype)
                    count = int(m_count.group(1)) if m_count else 1
                    try:
                        n = int(val, 0)
                    except (ValueError, TypeError):
                        n = 0
                    if n == 0:
                        self.emit(f"\t.zero\t{count * elem_sz}\t// {utype}")
                    else:
                        # Non-zero scalar fill into element-0 only, rest zero.
                        self.emit(f"\t{directive}\t{n}\t// {utype}[0]")
                        if count > 1:
                            self.emit(f"\t.zero\t{(count - 1) * elem_sz}")
                    continue

                # Scalar single-value (always .quad for alignment).
                # `& symbol` initializer (e.g. `· hash_fn ─ U64 ─ &shake256`)
                # stores the address of the symbol — the linker resolves it
                # to the actual function/global address at link time. Used
                # for function pointer tables and dispatch (Bug #58).
                try:
                    n = int(val, 0)
                    self.emit(f"\t.quad\t{n}\t// {utype}")
                except (ValueError, TypeError):
                    if val.startswith('&'):
                        sym = val[1:].strip()
                        if re.match(r'^[A-Za-z_]\w*$', sym):
                            self.emit(f"\t.quad\t{sym}\t// {utype} = &{sym}")
                            continue
                    self.emit(f"\t.quad\t0  // {val}")

        # String literal payloads for local CHAR/U8 array initializers.
        # Each entry was registered by `_emit_local_decl` when it encountered
        # `· s ─ U8[N] ─ "text"`; we emit the bytes here in .rodata.
        if self._rodata_strings:
            self.emit(f"\n\t.section\t.rodata")
            for label, payload, original in self._rodata_strings:
                self.emit(f"\t.align\t0")
                self.emit(f"{label}:")
                self.emit(f"\t.byte\t{', '.join(f'0x{b:02x}' for b in payload)}\t// {original}")

        self.emit(f"\n\t.end")
        # Trailing newline so GNU as doesn't warn "end of file not at end of a line"
        self.emit("")

    @staticmethod
    def _global_emit_shape(elem_t: str) -> tuple:
        """Return (elem_size_bytes, asm_directive, align_log2) for a primitive."""
        if elem_t in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
            return 1, '.byte', 0
        if elem_t in ('UINT16', 'U16', 'INT16', 'S16'):
            return 2, '.short', 1
        if elem_t in ('UINT32', 'U32', 'INT32', 'S32', 'FLOAT'):
            return 4, '.word', 2
        return 8, '.quad', 3

    # ── Global variable ──────────────────────────────────────────────────────

    def _emit_global(self, data: dict):
        self.globals.append(data)
        # Register element type so other functions in this (and later) compiles
        # can look up the correct load/store width and stride.
        name = data['name']
        typ = data['type'].strip()
        m = re.match(r'^(\w+)\s*\[', typ)
        elem = m.group(1) if m else typ
        _GLOBAL_TABLE[name] = elem
        self.emit(f"\t// global: {name} : {typ}")

    # ── Function ─────────────────────────────────────────────────────────────

    def _begin_function(self, tok: Token):
        name = tok.data['name']
        params_raw = tok.data['params_raw']
        params, ret_type = parse_params(params_raw)

        self.func = FuncState(
            name=name, params=params, ret_type=ret_type, locals={}
        )
        self.block_stack = []

        # Header files: emit weak symbol so linker picks .c definition
        is_header = self.source_name.endswith('.h') or '.h.' in self.source_name
        if is_header:
            self.emit(f"\n\t.weak\t{name}  // header decl")
        else:
            self.emit(f"\n\t.global\t{name}")
        self.emit(f"\t.type\t{name}, %function")
        self.emit(f"{name}:")
        self.emit(f"\t// params: {params}  ret: {ret_type}")

        # Prologue: save FP, LR. Reserve a placeholder for stack alloc, then
        # set FP to AFTER the alloc so X29 points at the bottom of the local
        # frame. Local accesses use [X29, #off] with positive offsets — robust
        # against SP changes from save/restore push/pop during nested binop
        # codegen.
        self.emit(f"\tSTP\tX29, X30, [SP, #-16]!")
        self.func.stack_alloc_idx = len(self.out)
        self.emit("")
        self.emit(f"\tMOV\tX29, SP")

        # Spill incoming param registers (X0..X7) to stack slots so subsequent
        # function calls can clobber X0..X7 without losing the caller's args.
        # Each param gets a regular local slot via alloc_local, accessed by name
        # like any other local from now on.
        self._spill_idx = len(self.out)  # remember where to inject STR lines
        for i, (pname, ptype) in enumerate(params[:8]):
            off = self.func.alloc_local(pname, ptype)
            self.emit(f"\tSTR\tX{i}, [X29, #{off}]\t// spill param {pname}")

        # Push a block context for the function body
        self.block_stack.append({'kind': 'function', 'name': name})

    def _end_block(self, tok: Token):
        if self.in_struct:
            self.in_struct = False
            return

        if not self.block_stack:
            return

        ctx = self.block_stack.pop()

        if ctx['kind'] == 'function':
            # Function epilogue
            name = ctx['name']
            # Patch the prologue stack alloc placeholder now that total is known.
            # Use multi-instruction encoding when imm > 12 bits.
            if self.func and self.func.stack_alloc_idx >= 0:
                if self.func.stack_size:
                    aligned = (self.func.stack_size + 15) & ~15
                    lines = _aarch64_addsub_imm_lines('SUB', 'SP', 'SP', aligned,
                                                     f"// alloc {aligned}B locals")
                    self.out[self.func.stack_alloc_idx] = '\n'.join(lines)
                # else leave placeholder as empty string
            self.emit(f"\n.{name}_return:")
            # Restore SP if stack was used
            if self.func and self.func.stack_size:
                aligned = (self.func.stack_size + 15) & ~15
                for ln in _aarch64_addsub_imm_lines('ADD', 'SP', 'SP', aligned, '// free locals'):
                    self.emit(ln)
            self.emit(f"\tLDP\tX29, X30, [SP], #16")
            self.emit(f"\tRET")
            self.emit(f"\t.size\t{name}, . - {name}")
            self.func = None
            self.in_module = False

        elif ctx['kind'] == 'if':
            end_label  = ctx.get('end_label')
            else_label = ctx.get('else_label')
            if not ctx.get('else_emitted'):
                # No inline else seen yet. Emit the jump-over-else and the
                # else label now; defer the end label so a following
                # standalone `▽ ═╗` block can splice in its body. If no else
                # follows, the gen() driver materialises end_label on the
                # next non-comment token.
                if else_label and end_label:
                    self.emit(f"\tB\t{end_label}")
                    self.emit(f"{else_label}:")
                    self._pending_if_end = end_label
                elif else_label:
                    self.emit(f"{else_label}:")
            elif end_label:
                self.emit(f"{end_label}:")

        elif ctx['kind'] == 'else':
            end_label = ctx.get('end_label')
            if end_label:
                self.emit(f"{end_label}:")

        elif ctx['kind'] == 'loop':
            # Jump back to loop top
            top_label = ctx['top_label']
            end_label = ctx['end_label']
            self.emit(f"\tB\t{top_label}")
            self.emit(f"{end_label}:")

    # ── Local variable ────────────────────────────────────────────────────────

    def _emit_local_decl(self, data: dict):
        if not self.func:
            return
        name  = data['name']
        utype = data['type']
        val   = data.get('value', '0')

        # Allocate stack space if first use (no SUB SP here — patched in prologue)
        if name not in self.func.locals:
            self.func.alloc_local(name, utype)

        off = self.func.offset_of(name)
        self.emit(f"\t// let {name}: {utype} = {val}")

        # Inline array zero-init: T[N] = 0  → zero N*sizeof(T) bytes at [X29, #off]
        # (emitting a single STR would leave elements [1..N-1] holding stack
        # garbage, which broke f1600's C/D/B local arrays.)
        arr_m = re.match(r'^(\w+)\s*\[\s*(\d+)\s*\]$', utype.strip())
        if arr_m and val.strip() in ('0', '{}', '{ 0 }', ''):
            elem_t = arr_m.group(1)
            n = int(arr_m.group(2))
            total_bytes = n << _elem_log2(elem_t)
            self._emit_zero_block(off, total_bytes)
            return

        # Local string literal init: `· s ─ CHAR[N] ─ "text\n"` (Bug #51 local).
        # Stage the bytes in .rodata then memcpy to the stack slot at function
        # entry — this generates ~6 instructions plus the rodata payload, which
        # beats N inline STRBs once N grows past ~10 bytes.
        v = val.strip()
        if (arr_m and arr_m.group(1) in ('U8','UINT8','CHAR','INT8','I8','BOOL')
                and v.startswith('"') and v.endswith('"') and len(v) >= 2):
            n = int(arr_m.group(2))
            decoded = _decode_uagl_string(v[1:-1])
            if 0 not in decoded and len(decoded) < n:
                decoded.append(0)   # auto-NUL
            if len(decoded) > n:
                decoded = decoded[:n]
            # Stash the literal in module-level .rodata; emit a runtime copy.
            label = self.func.next_label('strlit')
            self._rodata_strings.append((label, decoded, v))
            # memcpy: X10=src(.rodata), X11=dst(stack), copy `len(decoded)` bytes,
            # then zero the rest of the slot. (next_label already returns a
            # leading-dot label like `.fn_strlit1`, so use it as-is.)
            self.emit(f"\tADRP\tX10, {label}")
            self.emit(f"\tADD\tX10, X10, :lo12:{label}")
            # X11 = &local. _aarch64_addsub_imm_lines handles off==0 by
            # emitting MOV (since dst != src) — no special case needed here.
            for ln in _aarch64_addsub_imm_lines('ADD', 'X11', 'X29', off,
                                                 f'// &{name} = stack base'):
                self.emit(ln)
            self.emit(f"\tMOV\tX12, #{len(decoded)}")
            tag = self.func.next_label('strlit_cp')
            self.emit(f"{tag}:")
            self.emit(f"\tCBZ\tX12, {tag}_end")
            self.emit(f"\tLDRB\tW9, [X10], #1")
            self.emit(f"\tSTRB\tW9, [X11], #1")
            self.emit(f"\tSUB\tX12, X12, #1")
            self.emit(f"\tB\t{tag}")
            self.emit(f"{tag}_end:")
            # Zero the remainder of the stack slot
            tail = n - len(decoded)
            if tail > 0:
                self._emit_zero_block(off + len(decoded), tail)
            return

        # Inline struct zero-init: NamedStruct = 0  → zero its full layout
        # (Shake256State is 348 bytes — single STR would leave most of the
        # buffer holding whatever the previous frame left behind).
        u = utype.strip()
        if u in _STRUCT_TABLE and val.strip() in ('0', '{}', '{ 0 }', ''):
            _, total_bytes = _compute_struct_layout(u)
            self._emit_zero_block(off, total_bytes)
            return

        emit_load_value(val, 'X9', self.func, self.out, utype)
        self.emit(f"\tSTR\tX9, [X29, #{off}]")

    def _emit_zero_block(self, off: int, total_bytes: int):
        """Zero `total_bytes` of contiguous stack memory starting at [X29, #off].
        Uses STP XZR, XZR for 16-byte runs, STR XZR for 8-byte tails, and falls
        back to a runtime loop for arrays larger than 256 bytes (to avoid
        emitting hundreds of inline stores)."""
        if total_bytes <= 0:
            return

        if total_bytes <= 256:
            pos = 0
            while pos + 16 <= total_bytes:
                cur = off + pos
                if -512 <= cur <= 504 and cur % 8 == 0:
                    self.emit(f"\tSTP\tXZR, XZR, [X29, #{cur}]")
                else:
                    # Same alignment trap as STR XZR: STP at unaligned address
                    # may fault on cortex-a53. Decompose into 4× STR WZR
                    # (4-byte stores are always naturally aligned for our
                    # 4-byte-multiple stack offsets).
                    self.emit(f"\tSTR\tWZR, [X29, #{cur}]")
                    self.emit(f"\tSTR\tWZR, [X29, #{cur + 4}]")
                    self.emit(f"\tSTR\tWZR, [X29, #{cur + 8}]")
                    self.emit(f"\tSTR\tWZR, [X29, #{cur + 12}]")
                pos += 16
            while pos + 8 <= total_bytes:
                cur = off + pos
                if 0 <= cur <= 32760 and cur % 8 == 0:
                    self.emit(f"\tSTR\tXZR, [X29, #{cur}]")
                else:
                    # Unaligned 8B slot: emit two STR WZR instead of STR XZR
                    # via X10. STR XZR at unaligned address may trap on
                    # cortex-a53 (and on Exynos S-Boot may leave SCTLR.A=1).
                    # STR WZR is a 4-byte store — naturally aligned for all
                    # 4-byte-multiple offsets, which UAGL stack offsets always
                    # are. Two writes cost +1 cycle vs one STR X but boot loop
                    # for an alignment fault costs hours of debugging.
                    self.emit(f"\tSTR\tWZR, [X29, #{cur}]")
                    self.emit(f"\tSTR\tWZR, [X29, #{cur + 4}]")
                pos += 8
            while pos + 4 <= total_bytes:
                cur = off + pos
                self.emit(f"\tSTR\tWZR, [X29, #{cur}]")
                pos += 4
            while pos < total_bytes:
                cur = off + pos
                self.emit(f"\tSTRB\tWZR, [X29, #{cur}]")
                pos += 1
            return

        # Large block: runtime loop. X10 = cursor, X11 = end.
        for ln in _aarch64_addsub_imm_lines('ADD', 'X10', 'X29', off,
                                            '// zero-init cursor'):
            self.emit(ln)
        for ln in _aarch64_addsub_imm_lines('ADD', 'X11', 'X10', total_bytes,
                                            '// zero-init end'):
            self.emit(ln)
        top = self.func.next_label('zinit_top')
        end = self.func.next_label('zinit_end')
        self.emit(f"{top}:")
        self.emit("\tCMP\tX10, X11")
        self.emit(f"\tB.HS\t{end}")
        self.emit("\tSTP\tXZR, XZR, [X10], #16")
        self.emit(f"\tB\t{top}")
        self.emit(f"{end}:")

    # ── Assignment ────────────────────────────────────────────────────────────

    def _emit_assign(self, data: dict):
        target = data['target'].strip()
        val    = data['value'].strip()

        # Bug #4: increment shorthand "lvalue ─ ─ ◇" means lvalue = lvalue + 1.
        # Recognized lvalue shapes (each has a corresponding emit path below
        # AND a load path in emit_load_value, so `target + 1` round-trips):
        #   simple var        → x ─ ─ ◇
        #   array element     → arr[i] ─ ─ ◇
        #   struct field      → s ─ △ v ─ ─ ◇
        #   struct field arr  → obj ─ △ vec[i] ─ ─ ◇
        # Originally only the simple-var case was handled (the other 3 fell
        # through to emit_load_value which produced `// unresolved: ─` and
        # broke at link time). Extending the recognized shapes closes the
        # gap surfaced by the verify suite and reduces a class of silent
        # codegen failures.
        if val == '─':
            simple_var   = re.match(r'^\w+$', target)
            array_elem   = re.match(r'^\w+\[[^\]]+\]$', target)
            struct_field = re.match(r'^\w+\s*─\s*△\s*\w+(\[[^\]]+\])?$', target)
            if simple_var or array_elem or struct_field:
                val = f"{target} + 1"

        self.emit(f"\t// {target} = {val}")
        # Load value into X9
        emit_load_value(val, 'X9', self.func, self.out)

        # Determine store destination
        # 1a. Struct field with subscript target: obj ─ △ field[idx]
        m = re.match(r'^(\w+)\s*─\s*△\s*(\w+)\s*\[([^\]]+)\]$', target)
        if m:
            obj, field, idx = m.group(1), m.group(2), m.group(3).strip()
            obj_t = self.func.type_of(obj) if self.func else '@'
            elem, log2 = _struct_field_elem_stride(obj_t, field)
            f_off = _field_offset(obj_t, field)
            self.emit("\tSTR\tX9, [SP, #-16]!")  # save value across obj/idx loads
            _emit_struct_base_addr(obj, obj_t, 'X11', self.func, self.out)
            if f_off:
                for ln in _aarch64_addsub_imm_lines('ADD', 'X11', 'X11', f_off,
                                                    f"// .{field} offset"):
                    self.emit(ln)
            emit_load_value(idx, 'X10', self.func, self.out)
            self.emit("\tLDR\tX9, [SP], #16")
            if elem in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
                self.emit(f"\tSTRB\tW9, [X11, X10]\t// .{field}[idx] byte")
            elif elem in ('UINT32', 'U32', 'INT32', 'S32', 'FLOAT'):
                self.emit(f"\tSTR\tW9, [X11, X10, LSL #{log2}]\t// .{field}[idx] 32b")
            else:
                self.emit(f"\tSTR\tX9, [X11, X10, LSL #{log2}]\t// .{field}[idx] {elem}")
            return

        # 1b. Field access target: obj ─ △ field
        m = re.match(r'^(\w+)\s*─\s*△\s*(\w+)$', target)
        if m:
            obj_name, field_name = m.group(1), m.group(2)
            obj_t = self.func.type_of(obj_name) if self.func else '@'
            f_off = _field_offset(obj_t, field_name)
            ftype = _field_type(obj_t, field_name)
            _emit_struct_base_addr(obj_name, obj_t, 'X10', self.func, self.out)
            if f_off:
                for ln in _aarch64_addsub_imm_lines('ADD', 'X10', 'X10', f_off,
                                                    f"// .{field_name} offset"):
                    self.emit(ln)
            inner = ftype.lstrip('@').strip()
            if '[' in inner:
                inner = inner[:inner.index('[')]
            if inner in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
                self.emit(f"\tSTRB\tW9, [X10]\t// .{field_name} byte")
            elif inner in ('UINT32', 'U32', 'INT32', 'S32', 'FLOAT'):
                self.emit(f"\tSTR\tW9, [X10]\t// .{field_name} 32b")
            else:
                self.emit(f"\tSTR\tX9, [X10]\t// .{field_name}")
            return

        # 2. Array index target: arr[idx_expr]
        m = re.match(r'^(\w+)\[([^\]]+)\]$', target)
        if m:
            arr, idx = m.group(1), m.group(2).strip()
            # Special-case `mem[addr] = value` — raw byte-address MMIO write.
            # Like the read side: byte-address dereference, no element scaling.
            # Width 32-bit (W register) — typical for MMIO control registers.
            if arr == 'mem':
                self.emit("\tSTR\tX9, [SP, #-16]!")
                emit_load_value(idx, 'X10', self.func, self.out)
                self.emit("\tLDR\tX9, [SP], #16")
                self.emit(f"\tSTR\tW9, [X10]\t// mem[addr] = val (MMIO 32b)")
                return
            # Save value (X9) across idx computation which clobbers X9
            self.emit("\tSTR\tX9, [SP, #-16]!")
            emit_load_value(idx, 'X10', self.func, self.out)
            self.emit("\tLDR\tX9, [SP], #16")
            off = self.func.offset_of(arr) if self.func else None
            if off is not None:
                arr_t = self.func.type_of(arr)
                if arr_t.startswith('@') or arr_t == 'PTR':
                    self.emit(f"\tLDR\tX11, [X29, #{off}]\t// load ptr {arr}")
                else:
                    for ln in _aarch64_addsub_imm_lines('ADD', 'X11', 'X29', off):
                        self.emit(ln)
            else:
                self.emit(f"\tADRP\tX11, {arr}")
                self.emit(f"\tADD\tX11, X11, :lo12:{arr}")
                arr_t, _ = _global_array_elem_stride(arr)
            # Element type & store width
            elem_t = arr_t[1:] if arr_t.startswith('@') else (arr_t[:arr_t.index('[')] if '[' in arr_t else arr_t)
            if elem_t in ('UINT8', 'U8', 'INT8', 'S8', 'BOOL', 'CHAR'):
                self.emit(f"\tSTRB\tW9, [X11, X10]\t// {arr}[idx] byte")
            elif elem_t in ('INT32', 'UINT32', 'S32', 'U32'):
                self.emit(f"\tSTR\tW9, [X11, X10, LSL #2]\t// {arr}[idx] 32b")
            else:
                self.emit(f"\tSTR\tX9, [X11, X10, LSL #3]\t// {arr}[idx] 64b")
            return

        # 3. Local variable
        if self.func:
            off = self.func.offset_of(target)
            if off is not None:
                self.emit(f"\tSTR\tX9, [X29, #{off}]")
                return

        # 4. Global store
        if re.match(r'^[A-Za-z_]\w*$', target):
            self.emit(f"\tADRP\tX11, {target}")
            self.emit(f"\tADD\tX11, X11, :lo12:{target}")
            self.emit(f"\tSTR\tX9, [X11]")

    # ── Return ────────────────────────────────────────────────────────────────

    def _emit_return(self, data: dict):
        val = data.get('value', '0')
        if val != '◇' and val.strip():
            ret_t = self.func.ret_type if self.func else 'UINT64'
            # Bug #59: tuple-return — `→ v1 ‖ v2 ◇` returns v1 in X0 and v2 in X1.
            # The `‖` (U+2016 DOUBLE VERTICAL LINE) is a top-level separator only;
            # we don't try to be smart about nested expressions because the language
            # doesn't have ‖ anywhere else. Caller destructures via `← a ─ b ─ fn ○ …`.
            if '‖' in val:
                parts = [p.strip() for p in val.split('‖', 1)]
                if len(parts) == 2 and parts[0] and parts[1]:
                    # Compute v2 first into X1 — but X1 will be clobbered by v1's
                    # emit_load_value if v1 itself involves a function call. Strategy:
                    # spill v2 to stack, compute v1 to X0, reload v2 to X1.
                    emit_load_value(parts[1], 'X9', self.func, self.out, ret_t)
                    self.emit("\tSTR\tX9, [SP, #-16]!\t// spill v2 across v1 eval")
                    emit_load_value(parts[0], 'X0', self.func, self.out, ret_t)
                    self.emit("\tLDR\tX1, [SP], #16\t// reload v2 into X1")
                    fname = self.func.name if self.func else 'unknown'
                    self.emit(f"\tB\t.{fname}_return")
                    return
            emit_load_value(val, 'X0', self.func, self.out, ret_t)
        fname = self.func.name if self.func else 'unknown'
        self.emit(f"\tB\t.{fname}_return")

    # Bug #59: tuple destructure at the call site.
    #   ← v1 ─ v2 ─ fn ○ args ◇    // v1 ← X0, v2 ← X1
    # Both v1 and v2 must already be declared as locals. The call follows the
    # standard ABI (X0..X7 for args), and we spill X0/X1 to v1/v2's local slots
    # IMMEDIATELY after BL/BLR before any other code can touch them.
    def _emit_tuple_recv(self, data: dict):
        var1 = data['var1'].strip()
        var2 = data['var2'].strip()
        func = data['func'].strip()
        args = data.get('args', '')
        self.emit(f"\t// ← {var1} ─ {var2} ─ {func} ○ {args}")
        emit_call(func, args, self.func, self.out)
        # Stash X1 to var2 BEFORE storing X0 — neither store touches X1, but if a
        # future change adds an addressing-mode helper that uses W1 for the offset
        # we'd corrupt the second return. Order chosen for forward-safety.
        for tname, treg in ((var2, 'X1'), (var1, 'X0')):
            off = self.func.offset_of(tname)
            if off is not None:
                self.emit(f"\tSTR\t{treg}, [X29, #{off}]\t// {tname} ← {treg}")
            else:
                # Global fallback. Rare for tuple-recv (locals more idiomatic).
                self.emit(f"\tADRP\tX11, {tname}")
                self.emit(f"\tADD\tX11, X11, :lo12:{tname}")
                self.emit(f"\tSTR\t{treg}, [X11]\t// {tname} ← {treg} (global)")

    # ── If/else ───────────────────────────────────────────────────────────────

    def _emit_simple_cmp(self, cond: str, else_label: str):
        """Emit one simple comparison; jump to else_label if condition is FALSE.
        Saves LHS (X9) across RHS evaluation to avoid clobber by nested binops."""
        cond = _strip_outer_parens(cond)
        lhs, op, rhs = parse_condition(cond)
        emit_load_value(lhs, 'X9', self.func, self.out)
        if rhs == '0' and op in ('╱', '!='):
            self.emit(f"\tCBZ\tX9, {else_label}")
        elif rhs == '0' and op in ('△', '=='):
            self.emit(f"\tCBNZ\tX9, {else_label}")
        else:
            # Save X9 (lhs) across rhs computation, which may use X9/X10 as scratch.
            self.emit("\tSTR\tX9, [SP, #-16]!")
            emit_load_value(rhs, 'X10', self.func, self.out)
            self.emit("\tLDR\tX9, [SP], #16")
            self.emit(f"\tCMP\tX9, X10")
            inv = {'>':'B.LE', '<':'B.GE', '>=':'B.LT', '<=':'B.GT',
                   '==':'B.NE', '!=':'B.EQ',
                   '△':'B.NE', '╱':'B.EQ'}
            self.emit(f"\t{inv.get(op, 'B.EQ')}\t{else_label}")

    def _split_top_level(self, s: str, ch: str):
        """Return (lhs, rhs) splitting at the leftmost top-level `ch`, or None."""
        paren = bracket = 0
        for i, c in enumerate(s):
            if c == '(': paren += 1
            elif c == ')': paren -= 1
            elif c == '[': bracket += 1
            elif c == ']': bracket -= 1
            elif paren == 0 and bracket == 0 and c == ch:
                return s[:i].strip(), s[i+1:].strip()
        return None

    def _emit_if(self, data: dict):
        cond = data['cond']
        if not self.func:
            return
        else_label = self.func.next_label('else')
        end_label  = self.func.next_label('end')

        cond_stripped = _strip_outer_parens(cond)

        # Compound condition: ∧ (AND) — short-circuit cascade.
        # Both A and B must hold; either failing → jump to else.
        and_split = self._split_top_level(cond_stripped, '∧')
        if and_split:
            a, b = and_split
            self._emit_simple_cmp(a, else_label)
            self._emit_simple_cmp(b, else_label)
        else:
            # Compound condition: ∨ (OR) — short-circuit cascade.
            # If A → enter body. If B → enter body. Else → else_label.
            or_split = self._split_top_level(cond_stripped, '∨')
            if or_split:
                a, b = or_split
                body_label = self.func.next_label('orbody')
                # if A: jump to body. Trick: emit "jump to else if !A; jump to body"
                a_else = self.func.next_label('orelse')
                self._emit_simple_cmp(a, a_else)
                self.emit(f"\tB\t{body_label}")
                self.emit(f"{a_else}:")
                self._emit_simple_cmp(b, else_label)
                self.emit(f"{body_label}:")
            else:
                self._emit_simple_cmp(cond_stripped, else_label)

        self.block_stack.append({
            'kind': 'if',
            'else_label': else_label,
            'end_label': end_label,
            'else_emitted': False,
        })

    def _emit_else(self):
        # Standalone-else case: the preceding `if` body block already closed.
        # `_end_block` planted `B end_label` + `else_label:` and parked the
        # end label in `_pending_if_end`. Consume it and push an `else` ctx
        # so the matching `╚` can finally emit `end_label:`.
        if self._pending_if_end is not None:
            end_label = self._pending_if_end
            self._pending_if_end = None
            self.block_stack.append({'kind': 'else', 'end_label': end_label})
            return

        # Inline-else case: still inside the open `if` block.
        if not self.block_stack:
            return
        ctx = self.block_stack[-1]
        if ctx['kind'] != 'if':
            return

        end_label  = ctx['end_label']
        else_label = ctx['else_label']

        self.emit(f"\tB\t{end_label}")
        self.emit(f"{else_label}:")
        ctx['else_emitted'] = True
        self.block_stack[-1] = {'kind': 'else', 'end_label': end_label}

    # ── Loop ─────────────────────────────────────────────────────────────────

    def _emit_loop(self, data: dict):
        cond = data['cond']
        if not self.func:
            return

        top_label = self.func.next_label('loop_top')
        end_label = self.func.next_label('loop_end')

        self.emit(f"{top_label}:")

        # Evaluate condition — branch to end if FALSE.
        # Save X9 (lhs) across rhs computation to avoid clobber.
        lhs, op, rhs = parse_condition(_strip_outer_parens(cond))
        emit_load_value(lhs, 'X9', self.func, self.out)

        if rhs == '0' and op in ('╱', '!='):
            self.emit(f"\tCBZ\tX9, {end_label}")
        elif rhs == '0' and op in ('△', '=='):
            self.emit(f"\tCBNZ\tX9, {end_label}")
        else:
            self.emit("\tSTR\tX9, [SP, #-16]!")
            emit_load_value(rhs, 'X10', self.func, self.out)
            self.emit("\tLDR\tX9, [SP], #16")
            self.emit(f"\tCMP\tX9, X10")
            inv = {'>':'B.LE', '<':'B.GE', '>=':'B.LT', '<=':'B.GT',
                   '==':'B.NE', '!=':'B.EQ',
                   '△':'B.NE', '╱':'B.EQ'}
            self.emit(f"\t{inv.get(op,'B.EQ')}\t{end_label}")

        self.block_stack.append({
            'kind': 'loop',
            'top_label': top_label,
            'end_label': end_label,
        })


# ---------------------------------------------------------------------------
# Embedded UAGL Braille Latin source loader
# ---------------------------------------------------------------------------

_UAGLBR_MAGIC = b"UAGL-BRAILLE-LATIN/1\n"
_UAGLBR_FORMAT = "UAGL-BRAILLE-LATIN"
_UAGLBR_VERSION = 1
_UAGLBR_SCHEMA = {
    "bitmap_b64", "char_count", "encoding", "format", "payload_sha256",
    "payload_size", "source_sha256", "source_size", "target_count", "version",
}
_UAGLBR_LOWER_PATTERNS = {
    "a": 0x01, "b": 0x03, "c": 0x09, "d": 0x19, "e": 0x11,
    "f": 0x0B, "g": 0x1B, "h": 0x13, "i": 0x0A, "j": 0x1A,
    "k": 0x05, "l": 0x07, "m": 0x0D, "n": 0x1D, "o": 0x15,
    "p": 0x0F, "q": 0x1F, "r": 0x17, "s": 0x0E, "t": 0x1E,
    "u": 0x25, "v": 0x27, "w": 0x3A, "x": 0x2D, "y": 0x3D,
    "z": 0x35,
}
_UAGLBR_ENCODE_MAP = {}
for _uaglbr_letter, _uaglbr_pattern in _UAGLBR_LOWER_PATTERNS.items():
    _UAGLBR_ENCODE_MAP[_uaglbr_letter] = chr(0x2800 + _uaglbr_pattern)
    _UAGLBR_ENCODE_MAP[_uaglbr_letter.upper()] = chr(
        0x2800 + _uaglbr_pattern + 0x40
    )
for _uaglbr_digit, _uaglbr_letter in {
    "1": "a", "2": "b", "3": "c", "4": "d", "5": "e",
    "6": "f", "7": "g", "8": "h", "9": "i", "0": "j",
}.items():
    _UAGLBR_ENCODE_MAP[_uaglbr_digit] = chr(
        0x2800 + _UAGLBR_LOWER_PATTERNS[_uaglbr_letter] + 0x80
    )
_UAGLBR_DECODE_MAP = {
    encoded: source for source, encoded in _UAGLBR_ENCODE_MAP.items()
}


def _uaglbr_canonical_json(document: dict) -> bytes:
    return json.dumps(
        document, ensure_ascii=True, sort_keys=True, separators=(",", ":")
    ).encode("ascii")


def _uaglbr_validate_digest(metadata: dict, key: str) -> None:
    value = metadata.get(key)
    if not isinstance(value, str) or len(value) != 64:
        raise ValueError(f"invalid UAGL Braille {key}")
    try:
        int(value, 16)
    except ValueError as exc:
        raise ValueError(f"invalid UAGL Braille {key}") from exc
    if value != value.lower():
        raise ValueError(f"non-canonical UAGL Braille {key}")


def _uaglbr_unpack_bitmap(bitmap: bytes, char_count: int) -> list[bool]:
    expected = (char_count + 7) // 8
    if len(bitmap) != expected:
        raise ValueError(
            f"UAGL Braille bitmap length mismatch: expected {expected}, got {len(bitmap)}"
        )
    if char_count and char_count % 8:
        used = (1 << (char_count % 8)) - 1
        if bitmap[-1] & (~used & 0xFF):
            raise ValueError("UAGL Braille bitmap tail bits are non-zero")
    return [
        bool(bitmap[index // 8] & (1 << (index % 8)))
        for index in range(char_count)
    ]


def decode_uaglbr_bytes(container: bytes) -> bytes:
    """Strictly restore canonical UAGL source bytes from one .uaglbr container."""
    if not container.startswith(_UAGLBR_MAGIC):
        raise ValueError("invalid UAGL Braille container magic")
    remainder = container[len(_UAGLBR_MAGIC):]
    try:
        metadata_line, payload = remainder.split(b"\n", 1)
    except ValueError as exc:
        raise ValueError("UAGL Braille metadata line is missing") from exc
    try:
        metadata_object = json.loads(metadata_line.decode("ascii"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid UAGL Braille metadata") from exc
    if not isinstance(metadata_object, dict):
        raise ValueError("UAGL Braille metadata must be an object")
    metadata = metadata_object
    if set(metadata) != _UAGLBR_SCHEMA:
        raise ValueError("UAGL Braille metadata schema mismatch")
    if metadata["format"] != _UAGLBR_FORMAT or metadata["version"] != _UAGLBR_VERSION:
        raise ValueError("unsupported UAGL Braille format or version")
    if metadata["encoding"] != "utf-8":
        raise ValueError("unsupported UAGL Braille source encoding")
    if metadata_line != _uaglbr_canonical_json(metadata):
        raise ValueError("UAGL Braille metadata is not canonical")
    for key in ("char_count", "payload_size", "source_size", "target_count"):
        value = metadata[key]
        if not isinstance(value, int) or isinstance(value, bool) or value < 0:
            raise ValueError(f"invalid UAGL Braille {key}")
    if metadata["target_count"] > metadata["char_count"]:
        raise ValueError("UAGL Braille target count exceeds character count")
    _uaglbr_validate_digest(metadata, "payload_sha256")
    _uaglbr_validate_digest(metadata, "source_sha256")
    if not isinstance(metadata["bitmap_b64"], str):
        raise ValueError("invalid UAGL Braille bitmap base64")
    if len(payload) != metadata["payload_size"]:
        raise ValueError("UAGL Braille payload size mismatch")
    if hashlib.sha256(payload).hexdigest() != metadata["payload_sha256"]:
        raise ValueError("UAGL Braille payload SHA-256 mismatch")
    try:
        payload_text = payload.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError("UAGL Braille payload is not valid UTF-8") from exc
    if len(payload_text) != metadata["char_count"]:
        raise ValueError("UAGL Braille character count mismatch")
    try:
        bitmap = base64.b64decode(metadata["bitmap_b64"], validate=True)
    except (ValueError, TypeError) as exc:
        raise ValueError("invalid UAGL Braille bitmap base64") from exc
    if base64.b64encode(bitmap).decode("ascii") != metadata["bitmap_b64"]:
        raise ValueError("UAGL Braille bitmap base64 is not canonical")
    flags = _uaglbr_unpack_bitmap(bitmap, len(payload_text))
    if sum(flags) != metadata["target_count"]:
        raise ValueError("UAGL Braille target count mismatch")
    restored = []
    for index, (char, marked) in enumerate(zip(payload_text, flags)):
        if not marked:
            restored.append(char)
            continue
        source_char = _UAGLBR_DECODE_MAP.get(char)
        if source_char is None:
            raise ValueError(
                f"invalid UAGL Braille cell at marked position {index}"
            )
        restored.append(source_char)
    source = "".join(restored).encode("utf-8")
    if len(source) != metadata["source_size"]:
        raise ValueError("UAGL Braille restored source size mismatch")
    if hashlib.sha256(source).hexdigest() != metadata["source_sha256"]:
        raise ValueError("UAGL Braille restored source SHA-256 mismatch")
    return source


def _canonical_uagl_source_name(path: Path, was_uaglbr: bool) -> str:
    name = path.name
    if not was_uaglbr:
        return name
    if name.endswith(".uaglbr"):
        name = name[:-len(".uaglbr")]
    return name if name.endswith(".uagl") else name + ".uagl"


def load_uagl_source(src_path: str | Path) -> tuple[str, str, bool]:
    """Load raw .uagl or auto-detect and decode canonical .uaglbr bytes."""
    path = Path(src_path)
    raw = path.read_bytes()
    has_magic = raw.startswith(_UAGLBR_MAGIC)
    if path.name.endswith(".uaglbr") and not has_magic:
        raise ValueError("invalid UAGL Braille container magic")
    was_uaglbr = has_magic
    source_bytes = decode_uaglbr_bytes(raw) if was_uaglbr else raw
    if was_uaglbr:
        source_text = source_bytes.decode("utf-8", errors="strict")
    else:
        # Preserve the historical raw-.uagl behavior exactly.
        source_text = source_bytes.decode("utf-8", errors="replace")
    return source_text, _canonical_uagl_source_name(path, was_uaglbr), was_uaglbr


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

def assemble_uagl(uagl_src: str | bytes, source_name: str = '') -> str:
    """Compile UAGL source text or canonical .uaglbr bytes to AArch64 assembly.

    Public API for downstream consumers. Must be invoked in a SINGLE Python
    process for all .uagl files in a build set (Bug #48 invariant — the
    internal `_STRUCT_TABLE` accumulates struct definitions across files
    in one process; subprocess splits lose the table and silently produce
    8-byte stubs in place of full structs).

    Args:
        uagl_src (str | bytes): Full UAGL source text, raw UTF-8 source bytes,
                    or a canonical `UAGL-BRAILLE-LATIN/1` container. Container
                    bytes are verified and decoded in memory before lexing.
        source_name (str): Path or short name of the source file, used only
                    for diagnostic messages and `// source: ` line emissions
                    in the output. Does not need to exist on disk. Defaults to ''.

    Returns:
        str: AArch64 assembly source text suitable for `aarch64-linux-gnu-as`.
             Includes `// unresolved:` comments where codegen cannot produce
             an instruction; downstream linker will fail on these. Re-check
             with `python3 -m ufa_baremetal <output.s>` for K01..K06 invariants.

    Raises:
        SyntaxError: if the UAGL source cannot be parsed.
        ValueError:  if a type-width or symbol-resolution check fails at
                     codegen time.

    Example:
        >>> from pathlib import Path
        >>> from compiler.core.aarch64_assembler import assemble_uagl
        >>> src = Path("src/crypto/chacha20.uagl").read_text()
        >>> asm = assemble_uagl(src, "src/crypto/chacha20.uagl")
        >>> Path("build/canonical/asm/chacha20.s").write_text(asm)

    See also:
        - `docs/UAGL_LANG.md` — source language reference.
        - `docs/CANONICAL_BUILD.md` — the canonical build invocation pattern.
        - `verify/build_all_primitives.sh` — the production caller.
    """
    if isinstance(uagl_src, (bytes, bytearray, memoryview)):
        raw = bytes(uagl_src)
        has_magic = raw.startswith(_UAGLBR_MAGIC)
        if source_name.endswith(".uaglbr") and not has_magic:
            raise ValueError("invalid UAGL Braille container magic")
        if has_magic:
            raw = decode_uaglbr_bytes(raw)
            if source_name.endswith(".uaglbr"):
                source_name = source_name[:-len(".uaglbr")]
                if not source_name.endswith(".uagl"):
                    source_name += ".uagl"
            uagl_src = raw.decode("utf-8", errors="strict")
        else:
            uagl_src = raw.decode("utf-8", errors="replace")
    elif not isinstance(uagl_src, str):
        raise TypeError("uagl_src must be str or bytes-like")

    tokens = lex_uagl(uagl_src)
    gen    = AArch64Generator(source_name)
    return gen.gen(tokens)


def assemble_file(src_path: str, out_path: str) -> dict:
    src, source_name, was_uaglbr = load_uagl_source(src_path)
    asm = assemble_uagl(src, source_name)
    Path(out_path).parent.mkdir(parents=True, exist_ok=True)
    Path(out_path).write_text(asm, encoding='utf-8')
    return {
        'src': src_path, 'out': out_path,
        'source_name': source_name, 'uaglbr_decoded': was_uaglbr,
        'lines_in': src.count('\n'), 'lines_out': asm.count('\n'),
    }


def assemble_batch(uagl_dir: str, out_dir: str, workers: int = 6) -> dict:
    """Compile every .uagl/.uaglbr file under `uagl_dir` to AArch64 assembly,
    in one Python process.

    Two known hazards, both fixed here (see UAGL_C_PORT_AUDIT_FINAL.md):

    1. Directory order is not dependency order. `_compute_struct_layout()`
       memoizes a struct's byte layout the first time anything asks for it
       (`_STRUCT_LAYOUTS`), including an "unknown struct, treat as pointer-
       sized" fallback for a struct that hasn't been *defined* yet in
       `_STRUCT_TABLE` when a file that merely *uses* it (as a field, a
       local, or a global element type) happens to sort/compile first. That
       wrong layout then never gets recomputed, even after the real
       definition shows up later in the same run -- silently undersizing
       every buffer of that struct type for the rest of the batch (observed:
       a 30,720-byte `Poly[30]` global coming out as a 0-byte allocation).
       Fixed by running a throwaway discovery pass over every file first
       (which only needs to populate `_STRUCT_TABLE`, not produce correct
       output) and clearing `_STRUCT_LAYOUTS` before the real pass, so every
       struct in the whole batch is known before any layout is computed.

    2. The previous `ThreadPoolExecutor`-based implementation ran files
       concurrently against the same module-level `_STRUCT_TABLE` /
       `_GLOBAL_TABLE` dicts with no locking -- a genuine data race on top
       of (1). Fixed by compiling sequentially.

    `workers` is accepted but ignored -- kept as a parameter so existing
    callers that pass it don't need to change.
    """
    files = sorted(set(Path(uagl_dir).rglob('*.uagl')) | set(Path(uagl_dir).rglob('*.uaglbr')))
    total = len(files)
    print(f"Assembling {total} UAGL files → AArch64...")

    # --- Pass 1 (discovery): populate _STRUCT_TABLE from every file in the
    # batch. Output is discarded; errors are expected and ignored here.
    for f in files:
        try:
            src, source_name, _ = load_uagl_source(str(f))
            assemble_uagl(src, source_name)
        except Exception:
            pass

    # Discard any layout computed during discovery -- some of it was
    # necessarily wrong (computed before every struct was known). Struct
    # *definitions* in _STRUCT_TABLE and any resolved _GLOBAL_TABLE entries
    # are unaffected and stay populated.
    _STRUCT_LAYOUTS.clear()

    # --- Pass 2 (real compile): every struct in the batch is now known, so
    # layout computation is order-independent. Sequential, real output.
    results = []
    errors = 0
    for f in files:
        rel = f.relative_to(uagl_dir)
        out = Path(out_dir) / rel.with_suffix('.s')
        try:
            r = assemble_file(str(f), str(out))
            results.append(r)
        except Exception as e:
            errors += 1
            results.append({'error': str(e)})

    ok = len(results) - errors
    total_asm_lines = sum(r.get('lines_out', 0) for r in results)
    print(f"  OK: {ok}/{total} | Errors: {errors}")
    print(f"  Total ASM lines: {total_asm_lines:,}")
    return {'ok': ok, 'errors': errors, 'total_asm_lines': total_asm_lines}


if __name__ == '__main__':
    import sys
    if len(sys.argv) > 1:
        r = assemble_file(sys.argv[1], str(Path(sys.argv[1]).with_suffix('.s')))
        print(f"Output: {r['out']} ({r['lines_out']} lines)")
    else:
        print('usage: python3 aarch64_assembler.py FILE.uagl', file=sys.stderr)
        sys.exit(2)

# ╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
# ║  dosya ─ aarch64_assembler.py ◇
# ║  kapsam ─ 119925 bayt ◇
# ║  tarih ─ 2026-12-28 ◇
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  e65c1595d4bf59b7e5254dacb22e9a2657cda55cfbe29339a156887881184d51fe3ae8cd2a9d7b5b8cd6232816b6a8401bc07a376e047ba96d5360ea199fb20e
# ║
# ║  25bf3ca759f89adc9daef69ba16319d008e2f828596a7fbaff5bb4b3d5afce75a97d712a10e4487d39fe12f4d38f6b8e75eb3fe56374f9ce8c0b1a0d398b6011
# ║  931c708174dbe20db8782df1e744d0dd30cfc58d071ee8e47f71b4e085e5379621a9c44aafcefb8b0892fa2069788cfb41d2933008d38e633b3c237d538a88cb
# ║  7199516b5ece0dda33ccc2f1a7e8a233d5a0209a4d17c6a1e0e3fe1a3ffd44bf1282793f4862b39b13fc5b39a46f27e7d4b2ee1de6573952b010ad68427cbac6
# ║  c4a28538bc526da5014e2dfbf693380aadd5a813b16138c22f768d5101c1ac56b4d48d84bab7202903697c13c160bb7f1da2edb9a6238664ece1be162da803d7
# ║  4910855483950713e00d0ca3190ec86212ed046bf4cbc3a6349f88466a8d29dc036a6a58c9b2aae50815d59fafc64abccb9109892f1dc5aa5978191a69a28e52
# ║  65f827386f9bd54e76a5eed43cd99681a251aee01cc9d6f3fe64c6cadacea35c71ee908f2ced52b1cacdab31ac5917c71e316f6965725e3449863fde81789ae4
# ║  2673103c980fc0799ecf178137588260dbb5e18d6707c1fac8e69a727e9cf51a856ad479b3e6890e0301abdb852eb1370598ca22f118272e5732c4aec8e2eeba
# ║  488672781faf335587f0064df7cd4cd4e4808910eba0a62d674ae98b34587acbd7d4c5065a9a8dac116b2382a156ad343af0a5928a3bc479578cf3a851051db3
# ║  eec4571ea5e77ae35d73fd997da51940b369868dd784973b179222c795eb58ece80dcedca98b20185c4672b539a035530895068a2108febf88e7cf89c3ee676f
# ║  922c083cdadfb811bf267bb9d294f9591ced080c2765472683192a629b8ab652fb5585f973c1af30cb593db0385400c05098b689f86e61993831ba0faff50f7e
# ║  c419b9c9bd2ee032252cbf6f9ce460aa6510c5bbafae86c2a69a3bcd09eb30b63bc2fd9aa61e23373c2ddea156c4889f076c1ed87df7e759f6421eee57931f73
# ║  36c9c1b496e68b645b194913555bf7bee9003fda3c69be441038924204dcc8a02a5fd659087dd34b03b508709be93604a720382d320110c038a8676fada750fb
# ║  2413fa0bd4eb3e209666259d7589aafe7b8acf87efaa1acadeedd4863038e9599e571798546a0e140f488eb56478647ac25a82d7236b9daa70ed6996a3e88a60
# ║  1a52eea3e39b6116d3625b0cd5a835cb8dd7ca15a32501641d6730992ca109955cda10aadc88c2449188c52fd4ff5c800445dd91dc2203c1cf002f5f660dfae6
# ║  974a1ad4ebe02bab2fb496a0441006497fb9e05b933055792afd015606ab253711158c1247be95d36174df1dcc45c3569eda0a0adf328d441d9169899825d94d
# ║  31528c81a881814fda0333825ce92d925c033828ea554a843848146b8f1c7561672d5178b6d29bd2547bf06fcd59fb5df9a65e98a653c057bb9d31ca5f080912
# ║  b4cd3128a6797746189cc7385b2a32a80e6c15294ee0b3db6c754225335ed924716714296ec61da06e2dd49c83ce4f2afbb0d2dbdb211155e2dbf9183a3e38ec
# ║  9feb0ecba71b3ca283ef3450e3394ade87d33b2b61b94c18966c0d6159f52a231512bc8a2dae324c3829ef7a3759f073cfec1e368e7ed69cadb0180e4d011f9f
# ║  c358a002a639847376c0cbe0473dda5c451b2e84cc9e324f420c05828744535c83b5b491f5f37fc6e9e6ea537dde8983dd0c3ecac4a258f5d897caba0fc33874
# ║  ce910d47cc3e9d2d4a91e2f9e51caf648690538f67b9cc7d85c6ad84b10415dc5204831adec7f2da59b58a332fcc2246abd22b146f82536691f15d695c877b01
# ║  2d987ccff0c1231cd4567e98692b38c576c83dd26e3d7ef0da2f819a63c01ca73a21eb56f948b91fba203eec45e99baf850f808f99bd2ce1ea943f33c031e28a
# ║  09546b1fe9926d9af6627117f412bbcd65d698cc71f20686bffebf3bdf207dc302039a1f7c792314b4925719d7ec83877b51e1438fab3b82b670d738d371561c
# ║  f0a08d767d93c59531949e163a7d1d8296849d843d16168fd6c2bfd0bb71856aa54118066a2e3306a76f24871f3f3d8a30f578f4c7d235e5cf3c6cdb4b6ca0d9
# ║  82b8e825524dc9c2e9e452cf04e6e0f80da427cdf9f3e325c5dc967ffe5fa51a8f8b2b37ac0d2f2e4ac7abbb4e5ef16426b86c69d2844304fd94a86e478c389d
# ║  fbbf8472262e6495793be67940c5d4a7fdc143ea0a7ace37d967e0de83303dc5a1a8218e4e42089bd2911396a5b17dca340a20e38e1e7b17b66c1361e2cec5d5
# ║  847c346b02449d2083214c175dd744e3bfadfb6c3e644acd0519eabec883139e628acc1dae660e019942e23b1c072a0dd01700dd05d8c1055c72e13cb7d0ace4
# ║  b2386d5bf0f1f2a9f6c84aa800f2cc78cfdaac356b22cdcb7760c6c6c374e3c63c9434ec5709395f3ba34aa885a726990d7362309a69afbca6b0d69591aef8c1
# ║  ad00f83fa4f074cf703eb92cbc80269064638f5d61231dcfa2e72f9353265da2e58d494c4b732552617c5d05ab1d2bfcf7309782dafa92d329e3e090693867a5
# ║  7034f83adb0780fd70a12fa1fed36f648541d1f7c5b8ef2b1b30c58ae25a9dea6ab773f63ad5fa5123247787c6f53fd8f2a7c10f2fc7981ae3b1ca5636266e0c
# ║  638afdd3a8cef06cf64534c07674483215012d8baa9c180ed0a960d65ba57bb658e1632b8a881944e0048b3693466209d437361d5d029ef59f73513ffdcda1af
# ║  20066073c1402f9de2b38bd0529cbaa5f134a3e855d666d7ee2cbafb356e83a149967577074012ff3bc5eb642f5b54a18a245c66fdfb4fc5526389b5fd4e7b5b
# ║  4f9d56dd0af3a4930fd3ae7138d431cce6d463b319e8c192e1a1eba3d073c349b0682da1be623113100ac0e59981e00c86b0d6007405c20c504f5ded907a4cd7
# ║  d6eb27b9e3d7c6a15824fcd4214b899c421c54ab23a4ee89e05af72cd83e6c397f60c5267800acf2606db92e146620f40262c02b9be221ba559b998b01ba2b80
# ║  41c69b5f7bb3971fe350a3f96720d749875c59ed6621f1362056234c0b7d3102df6c052d78180a6a32acd2c53e095a8ea721e95e4f36b1951f2f9fa0c80905ea
# ║  5859829a01ca8edd664cbd0093a718be6798340f4a316e1348c76ff64d77d8d35f69064ae168e72304ae073f8c976fac614341e92dbadda77689ea4936ea8c34
# ║  9693d804347c501933851051b504bb26eb93078817ee97f87c83b4f3f1f6aefc46d6a390ebd4f5a137c7798fb06ff57df9b94fb950c593f6ab7939f57af4d817
# ║  2b4aa7c8b029360fdcf9e9197717334945ac0ec24fd2cd7e8a5f9061c9d57125baab9f721e1aa87de1c701dcebca9978cfe3734066c9ccfbcfb52bb722c3e831
# ║  af1200bd5afa1870db43443287d7ea3878441ed9d0f7edf71faea8fdd1065e37fc4447cf2cbcc4860526a65d40ef228261b8804b8628928f5df538976a6082f6
# ║  8a8c97c02b6464aa0cb773db8af3afc8f19d3ec41e6da2504c1292c326c7e04451f04f6aa30baf68ceeca0d66850b7179bb92fa6a00ab42d10f61211695316da
# ║  46f67fc65e168397bae967c154c3b540e170f006b2d7fe762907f4b483ebb74d41325f71f4bb98be11096b4a5f5505421345a6e2524c42328cf1c6a60bd97428
# ║  cdfd4781f4f463c8d7c7faeb4859a1a8a9df41581f107be56d7162d616c426007c2ba579f2929c9d834180ff006e1065f8324602f8112e42357358f48179bf11
# ║  e12d947114fc092ebf67d7605713b72ec6783ff4cd2555b90f97d787805d62b8b8001d03925dca913f3a43871fd90488b9f1015fafb9931e82e28694c59ad80e
# ║  1185aa6c968ecc69333073c1fe0379b9e485e2495f0aac52c5ef0f93bc6294296dd7d95ef3a5bb12977da904485559f28ae23eead88bf8bd849d9c761bb293af
# ║  e27751381b31e185a56ff57dab0196f0596bbd343fb77236927bfc8aaa66c5507a0f5810da804d673cb736fcc1ed82e3ab962408c88e96c0b94a8b30994f07d0
# ║  42434d3f2e2317ee873f78964c2b1e6502c57b0a3cacebd6b6a382bf6f170dd4eab423c81c723a65d1570414a83018755a8511424445731aa8f9d0628a54a9ca
# ║  94b0ceae499cf2e35e18f0f55599f7bff4d910eee4b5de122bd2bd1f7af52d4093a0739a194f0f17f350ec013d45473c95f53fc647590def509e91fca9fd5e82
# ║  1139e722ba4bc99b24ed1ea2ac34828878fd63beea1f311e9263be91f608a4b428459ccd728b55184a5f07619de5c15453248cc7f1d6483a6c766aafb801e469
# ║  36a4966a0bbfdc3c6c7829a12dfae458d9dc65debba6bbda57126744dfe6e0a9a2c82d4ea767319504bf5565db329e8be2c9644845d725a475b32fb6dc56ef71
# ║  ce017786f8d5bf8c111b60bb364af78abdcb6571e17b450d7ff8125aac5238fe2000437ed48a98387f3edb9e98f457f58be1863bb5e4b1fcb3961a3f6e0263c2
# ║  193f0e7e40c1e9695404152b88794dacfc8959254c68065920c90f51968232f68c7f053adfb646fc3b32170cbda2a4f0c4c9ee05da604854cee7cd012ba6770d
# ║  0678dad70a215ece4317caa520f8f0a3a6911e696435715c06019eaac18b2ddffd0f3ba4ac23fae51ce898320632dca04bddff13a12f48750d67a4bbf6405ef7
# ║  b9efbd494374c9b9aec85120131416a233de396aaa3d8a49a24cb8a90fd8e9860bb083d121595f6d7cd4166422c1f89d0e73ca54b1fa1134b3a98eda358b9b7f
# ║  f94cc987cbd544a2858c0fc9524b3aa5854ce31dcc2b58fcd9b143b3e430f3e70e67670240fc6429c70273a2783d2bd1977fa81b4f08f28a71bd1d0ac8d63356
# ║  f108f3d5d3b95cec7ce50b27d7eddad735231c24a3fedc5b9e731b28eaad38000613a80d001f7bc03730e434453014029fb32d4ffbd23be04bcbef2f5124c0f3
# ║  c39f982b6ce6d45d123183944972aeabbaaf5b5d13a640c2b84f8d81f046dc0b37dc587888835b4e7dc9fe31facc04522a50819f441f58348d30eccc3c5a0cc1
# ║  48a72b72a1f036614c36b4939c97c7364b22927218793afe89b3992dd85c862b8e47210cda42cc49163f498997cbad307773a1f2135b92e64e0108f39ac7ab41
# ║  679be1df9d1f8da3c29156f892fd319394de347f2ad80c6a6fe266f99ea6d6d3b9d264513cd8f3bc50f13831fb1dcf46622004fe2cb8959544acefeaaaf32700
# ║  c3c06aa8aa9069c0dabad1d28284b25d29017bc73e682055d5d834cb870f67819b9d52811ef8d3c9d29523b67b8e90d3e295be7712c1e5e48067fe8f583466e1
# ║  162c894ed1faa9d152808f1f1423f9ddab22648ff97fdef5b7d60cb33a1207164612842c275f9ec3a7b2f985299f785517e17090b7e4c515af4a02453c477103
# ║  365cb707b6b665800185f23bbf329f4cff439e3ae9383035f8358b15764d85e60c59584c2015f0fe703e2e0da691a7ad8383b94012a0226634ac13a809895837
# ║  9cecfc649feb96c2fa7e34eb85d8b6bac024ba100468b4ce054479e8358329cb16bf795e40cefd1d2c2f79f3f90622b3af689ee9029e0347b4dbc31aede65ed5
# ║  15c8da72a49a3a8228c7c6a24fbdaf2f06bf2b7a39b3b11fcf14000beb64381bea7a7667c195f3722f2072d4e0a335fc64049b9a9d4fa17b9d10d2095d186a65
# ║  765a398ef109aed1d59dc9fcdc764b62c6faa89281b4c3edd7e8742684ea4643a04edef3f49627a45c9a38552b8812f89d4f777ef47d02ade90f16c3b0a5fd6e
# ║  371bd3de7f2279e98fa03100dc4b38db3f681cad1cafda87e4aeee3aefc4ca0af1a28e5eba3f9257e9152a59caf6a5b4c14007a47238703f9525f77a22f542c7
# ║  cbda6186995ce1a4b2820961b92514036504b2fc8943fe31ab15e9e0dcd0bff10149228138673540385de41c7778be01f3a5fef6b7fa74856226a72b2b7499c3
# ║  f5a268f866a80a594b5a9a0073dd654b55b600c27b53b13cc55e84f4ab1a56e9d21871500c2db39676b85886aec0abceeb27deceee1babbcbfb040984df0cad0
# ║  061292af0989d3761a7af69ae62fb182d9dd2bcb8bd45be880d740f74caf22f82356d4c9ed765b76ef420406baf9b656fc31b56fd027934f78a155a4c376d48d
# ║  a9776a248ee244a9e3f98b7e9d8d5d343decaeaa9409c11b3b28de01800046b573bb2e22b1b79fe91a381359ae6942f625e3519c0adbca314ce2804fd975f82b
# ║  dc0145304703d629da8c6c39a060eca7f50aba3fad3e13224efa134406170bdd87662519dc7eb5d18371ac92fdbe0edf68ea2667d3e818a6b1b1d57944f5932b
# ║  fc5ce7e4774ea703e60b5e9edb6746498f6449956d89c0c78edc7c6eaacacca4be2cc13e06dbda118a1e31c13a3fa4905bfbc85679fe956d15843a8aabe36cec
# ║  16826621767f1a4474914776d20a25da6a75f5ec586f4e9d34afe4269b1ee0cdc4532995fb9aa60c66e03fcdfccd6a4c53068350d6725039ac57fd1ae1717e12
# ║  6292a3072c383e414d64697e959db3d5091040a1ddf53e69838bacd1dbe621494d5960cafd3e42447a919dc0e5e8fd082a54647b86a4aec7d8e338b200000000
# ║  00000000000000000000000310161e252f3a3c
# ╚═══ 1 ═══╝
