# UAGL Language Reference

> **EXECUTION-ENVIRONMENT POLICY (2026-12-02).** Evidence comes only from bare-metal ARM silicon. Emulated or virtualized
> execution is rejected and is not part of this project's evidence or audit. Rows marked DEV were run on a non-silicon
> development host and are pending silicon re-execution. References to emulated environments were removed from this
> file under this policy; the recorded facts are unchanged.


UAGL (Universal Agent Grammar Language) v3 — symbolic systems-programming
language compiled to AArch64. Designed for bare-metal cryptographic and
kernel work where C macros + linker scripts get unwieldy.

This document covers the syntax actually accepted by `compiler/core/aarch64_assembler.py`.
Syntax shown here is verified against the working Dilithium ML-DSA-65 implementation.

> **TAMGARUN merge note (2026-12-01).** Sections 1–9 are the owner's reference, unchanged. Section 10 lists the places
> where this text contradicts what TAMGARUN's assembler (`tools/asm/aarch64_assembler.py`) actually emits. Each
> contradiction there was reproduced in this session. Where §10 and §1–9 disagree, §10 is what was observed.

---

## 1. Lexical structure

### Comment forms

```
/* block comment */                    inline or multi-line
/* trailing block on a decl line */   stripped after the matching ◇
```

There is no line comment. Use `/* */`.

### Whitespace + structure markers

UAGL uses Unicode geometric markers as syntactic delimiters:

| Marker | Meaning |
|---|---|
| `╔═ MODULE_NAME ═╗` | module open (file scope) |
| `╚═══ N ═══╝` | module/block close (N = current depth) |
| `║` | block-level prefix (function body, loop body, if body) |
| `◇` | end of statement |
| `═╗` ... `╚═══ N ═══╝` | block open/close pair |
| `←` | tuple destructure prefix (Bug #59) |
| `‖` | tuple-return separator (Bug #59) |

The parser tracks block depth via the `║` count and the `╚═══ N ═══╝` numeric.

---

## 2. Types

### Primitive types

| UAGL | C equivalent | Bytes | Signed | Notes |
|---|---|---|---|---|
| `BOOL` | `bool` | 1 | n/a | |
| `U8` / `UINT8` / `CHAR` | `uint8_t` | 1 | unsigned | string init supported |
| `I8` / `INT8` / `S8` | `int8_t` | 1 | signed | |
| `U16` / `UINT16` | `uint16_t` | 2 | unsigned | |
| `I16` / `INT16` / `S16` | `int16_t` | 2 | signed | |
| `U32` / `UINT32` | `uint32_t` | 4 | unsigned | |
| `I32` / `INT32` / `S32` | `int32_t` | 4 | signed | LDRSW on load (Bug #49) |
| `U64` / `UINT64` | `uint64_t` | 8 | unsigned | default for unknown types |
| `I64` / `INT64` / `S64` | `int64_t` | 8 | signed | |
| `FLOAT` / `F64` / `DOUBLE` | n/a | 4 / 8 | n/a | not implemented (Bug #6 deferred) |
| `VOID` | `void` | 0 | — | only as return type |

### Pointer + array types

```
@T              // pointer to T (any type)
T[N]            // inline array of N elements of T
@T[N]           // pointer to array of N elements of T (rare; usually just @T)
```

### User struct types

```
□ MyStruct ═╗
║  field_name ─ field_type
║  another_field ─ another_type
╚═══ 1 ═══╝
```

Nested struct types and inline struct arrays (e.g. `Poly[5]`) are supported
via `_compute_struct_layout` (computes natural-alignment field offsets +
total size). Used by Dilithium for `Polyveck.vec ─ Poly[6]` and similar.

---

## 3. Declarations

### Local variable

```
║  · name ─ TYPE ─ initial_value ◇
```

Examples:
```
║  · i ─ U32 ─ 0 ◇                      // scalar
║  · buf ─ U8[64] ─ 0 ◇                 // zero-init array
║  · greeting ─ U8[16] ─ "Hello\n" ◇    // string literal init (Bug #51)
║  · state ─ Shake256State ─ 0 ◇        // struct, zero-init
║  · fn ─ U64 ─ &my_function ◇          // function pointer (Bug #58)
```

### Global

```
· name ─ TYPE ─ initial_value ◇        // top-level (no leading ║)
```

Examples:
```
· DILITHIUM_Q ─ INT32 ─ 8380417 ◇                          // scalar constant
· DILITHIUM_ZETAS ─ INT32[256] ─ {0, 25847, ...} ◇        // const array → .rodata (Bug #55)
· _sign_A ─ Poly[30] ─ 0 ◇                                // zero-init buffer → .bss
· hash_fn ─ U64 ─ &shake256 ◇                             // global function pointer
```

Globals with concrete initializer (`{...}` array or `"..."` string) → `.rodata` (R-X).
Globals with `0` init → `.data` / `.bss` (RW-).

### Function

```
△ name ○ p1 ─ T1 ─ p2 ─ T2 ─ ... ─ ReturnType ═╗
║  body
╚═══ 1 ═══╝
```

Examples:
```
△ poly_zero ○ a ─ @Poly ─ VOID ═╗
║  · i ─ U32 ─ 0 ◇
║  ⁿ i < 256 ═╗
║  ║  a ─ △ coeffs[i] ─ 0 ◇
║  ║  i ─ i + 1 ◇
║  ╚═══ 2 ═══╝
╚═══ 1 ═══╝
```

Up to 8 parameters (X0..X7 ABI). Single return value in X0.
Multi-return tuples: deferred (use output pointer args for now).

---

## 4. Statements

### Assignment

```
target ─ value ◇
```

| Pattern | Compiles to |
|---|---|
| `name ─ value ◇` | local/global store |
| `arr[idx] ─ value ◇` | array element store |
| `a ─ △ field ─ value ◇` | struct field store via pointer |
| `a ─ △ field[idx] ─ value ◇` | struct field array element store |
| `name ─ ─ ◇` | shorthand for `name ─ name + 1 ◇` (Bug #4) |

### Function call

```
fn_name ○ arg1 ─ arg2 ─ ... ◇
```

Up to 8 args (X0..X7). Direct call → `BL fn_name`. If `fn_name` is a
local/global variable holding a function address, indirect call → `BLR X9`
(Bug #58).

### Return

```
→ value ◇                     // return with value
→ ◇                           // return VOID (or break out of loop)
→ v1 ‖ v2 ◇                   // tuple-return: v1 → X0, v2 → X1 (Bug #59)
```

The `‖` (U+2016 DOUBLE VERTICAL LINE — "and also") separates the two return
values. Only 2-tuples are supported; 3+ would need more registers than the
ABI dedicates to return. v1 lands in X0, v2 in X1. Caller destructures with
`← a ─ b ─ fn ○ ... ◇`.

### Tuple destructure (Bug #59)

```
← var1 ─ var2 ─ fn ○ arg1 ─ arg2 ◇
```

Calls `fn(arg1, arg2)`, then stores `X0 → var1`, `X1 → var2`. Both `var1`
and `var2` must be already-declared locals (or globals as a fallback). Use
this together with `→ v1 ‖ v2 ◇` returns to avoid the output-pointer pattern
for two-value functions like `decompose` or `power2round`.

Example:
```
△ divmod ○ a ─ U64 ─ b ─ U64 ─ U64 ═╗
║  → a / b ‖ a % b ◇
╚═══ 1 ═══╝

△ caller ○ ─ VOID ═╗
║  · q ─ U64 ─ 0 ◇
║  · r ─ U64 ─ 0 ◇
║  ← q ─ r ─ divmod ○ 100 ─ 7 ◇   /* q=14, r=2 after this */
╚═══ 1 ═══╝
```

### Conditional

```
Φ condition ═╗
║  body
╚═══ N ═══╝

Φ condition ═╗
║  if-body
╚═══ N ═══╝
▽ ═╗
║  else-body
╚═══ N ═══╝
```

Conditions: `==` `!=` `<` `>` `<=` `>=` `╱` (≠) `△` (==).
LHS and RHS can be any expression. Signed comparison for INT32/S32 locals
(LDRSW load — Bug #49); unsigned for U32/U64.

### Loop

```
ⁿ condition ═╗
║  body
╚═══ N ═══╝
```

While-loop. `→ ◇` inside breaks out (returns from function).

### Barrier

```
□ ◇                           // emits DSB SY + ISB
```

### Module / scope close

```
╚═══ 1 ═══╝                  // file end (after top-level)
```

---

## 5. Expressions

### Literals

| Form | Type |
|---|---|
| `0` `42` `-100` | INT32 (default) |
| `0xFF` `0o755` `0b1010` | integer per prefix |
| `0xFFFFFFFF` | UINT32 |
| `"text\n"` | string literal (only in array init) |

Escape sequences: `\n \r \t \\ \" \' \0 \xHH`.

### Arithmetic

```
a + b    a - b    a * b    a / b    a % b
a << b   a >> b   (ASR for signed locals — Bug #11)
a & b    a | b    a ^ b    ~a
-a       (unary minus)
```

`*` of two INT32 produces INT64 via `SMULL` (Bug #3, #44 fixes); UMULL for unsigned.

### Address-of

```
&name              // address of local/global var
&arr[idx]          // address of array element
&struct.field      // (not implemented — use & on the struct then △ field)
&fn_name           // address of function (for fn pointers — Bug #58)
```

### Array subscript

```
arr[idx]
```

Element type inferred from `arr`'s declared type. INT32 element → `LDRSW`.
U32 → `LDR W` (zero-extend). U64 → `LDR X`. U8 → `LDRB`.

### Struct field access

```
ptr ─ △ field                     // ptr->field
ptr ─ △ field[idx]                // ptr->field[idx]
ptr ─ △ field ─ value ◇           // ptr->field = value (assignment)
ptr ─ △ field[idx] ─ value ◇      // ptr->field[idx] = value
```

### MMIO (special)

```
mem[addr]                         // raw byte-addressed read (32-bit) — Bug #52
mem[addr] ─ value ◇               // raw byte-addressed write (32-bit) — Bug #52
```

NO element scaling. `addr` is a byte address. For peripheral registers.

---

## 6. Built-in intrinsics (start with `__`)

| Intrinsic | Purpose | Bug ref |
|---|---|---|
| `__memcpy ○ dst ─ src ─ n ◇` | byte copy, inline loop | #56 |
| `__memset ○ dst ─ byte ─ n ◇` | byte set, inline loop | #56b |
| `__asm__ ○ "raw asm text" ◇` | inline AArch64 asm, multi-line via `\n` | #57 |

---

## 7. ABI (AArch64 calling convention)

- **Args:** X0..X7 (first 8). Excess: TODO (currently truncated).
- **Return:** X0. Multi-return: not implemented (use output pointer args).
- **Caller-save:** X0..X18. **Callee-save:** X19..X28.
- **Stack:** SP grows down; 16-byte alignment at function call.
- **Frame pointer:** X29 (FP). Set up in function prologue.
- **Link register:** X30 (LR).
- **Function prologue:** `STP X29, X30, [SP, #-16]!; SUB SP, SP, #N; MOV X29, SP`
- **Function epilogue:** `ADD SP, SP, #N; LDP X29, X30, [SP], #16; RET`

Locals stored at `[X29, #off]`. Offsets allocated via `FuncState.alloc_local`
in declaration order, 8-byte aligned.

---

## 8. Common patterns

### Bare-metal boot stub (raw asm trampoline → UAGL primary)

```asm
; verify/exynos_smoke_boot.s — calls into UAGL primary_entry
.section .text.boot, "ax"
.global _start
_start:
    LDR X0, =STACK_TOP    ; defined by linker
    MOV SP, X0
    BL  primary_entry     ; UAGL function
1:  WFI
    B   1b
```

### MMIO read/write in UAGL

```
△ mmio_write32 ○ addr ─ U64 ─ value ─ U32 ─ VOID ═╗
║  mem[addr] ─ value ◇                            /* raw deref */
╚═══ 1 ═══╝
```

### Inline assembly for system register

```
△ get_mpidr ○ ─ U64 ═╗
║  __asm__ ○ "MRS X0, MPIDR_EL1" ◇
║  /* X0 already has MPIDR — return implicit via X0 */
╚═══ 1 ═══╝
```

### Function pointer dispatch table

```
· ops_table ─ U64[4] ─ {&op_add, &op_sub, &op_mul, &op_div} ◇   /* untested with init list of fn ptrs — use individual scalars for now */

· hash_fn ─ U64 ─ &shake256 ◇
△ derive ○ seed ─ @U8 ─ out ─ @U8 ─ VOID ═╗
║  hash_fn ○ out ─ 32 ─ seed ─ 32 ◇        /* indirect call */
╚═══ 1 ═══╝
```

### String banner via U8[N] init

```
△ greet ○ ─ VOID ═╗
║  · banner ─ U8[40] ─ "UAGL READY\n" ◇    /* auto-NUL appended */
║  uart_puts ○ &banner[0] ◇
╚═══ 1 ═══╝
```

---

## 9. Closed bugs / extensions log

See [`COMPILER_BUGS.md`](COMPILER_BUGS.md) — 58 entries spanning the full
project history (compile bugs, codegen bugs, source bugs, new features).

---

## 10. Verified hazards and contradictions (TAMGARUN, 2026-12-01)

Sections 1–9 above are the owner's reference, unchanged. This section lists the places where that text disagrees
with what `tools/asm/aarch64_assembler.py` (the assembler TAMGARUN builds with) actually emits. Each row was checked
the same way: compile a tiny `.uagl`, read the `.s`, assemble with `aarch64-linux-gnu-as`, link a C driver, run on the
development host (DEV; silicon re-run pending). All repros are in `tests/asm_hazards/` (`./tests/asm_hazards/run.sh`). Bug numbers refer to
`docs/COMPILER_BUGS.md`.

**Learn syntax from code that compiles** (`src/*.uagl`), not from this document's examples.

| § | The document says | Observed | Verdict | Ref |
|---|---|---|---|---|
| 2 | `U16`/`UINT16` and `I16`/`INT16`/`S16` are 2-byte types | Arrays: `U16[4]`, `INT16[4]`, `S16[4]` get 8 bytes of storage (2 B/elem), `I16[4]` gets 32 bytes; every element access is `STR X`/`LDR X` with `LSL #3` (8-byte stride). `hz_b16[1]` store overwrote the next global; `l2_i16[1] ─ 0x7FFF` changed the following U64 global from `0x1111111111111111` to `0x7fff`. Locals: a U16 local holding 0x12345 reads back 74565; an INT16 local holding 40000 reads back 40000 | **Contradicted** (silent memory corruption) | #74, #79 |
| 2 | `U32` ≙ `uint32_t` | Held in 64-bit slots; `+` and `*` do not wrap: 0xFFFFFFFF+1 → 0x100000000; two U32 locals 0xFFFFFFFF×2 → 0x1fffffffe. Global `U32[N]` arrays *are* 4-byte (`STR W9`/`LDR W0`, store truncates) | **Contradicted** for scalars; arrays OK | #79 |
| 2 | `U64` "unsigned" | `<` `>` `<=` `>=` on U64 emit signed conditions (`B.GE`): `1 < 2^63` evaluates false | **Contradicted** | #78 |
| 3 vs 4, 7 | §3: "Multi-return tuples: deferred (use output pointer args for now)". §7: "Multi-return: not implemented". §4 documents `→ v1 ‖ v2 ◇` and `← a ─ b ─ fn ○ … ◇` | Tuples work: `← q ─ r ─ lg_divmod ○ 100 ─ 7` gives q=14, r=2 | **Internal contradiction**: §3 and §7 are stale; §4 is correct | #59 |
| 3 | "Globals with `0` init → `.data` / `.bss`" | Always `.section .data` with `.zero N` or `.quad 0`; no `.bss` is ever emitted | **Contradicted** (size only) | #82 |
| 3 | String-literal local `· greeting ─ U8[16] ─ "Hello\n"` | Works when the slot is exactly len+1. Larger slots: the zero tail is written with `STR WZR` at a non-4-aligned offset, which gas rejects above offset 255 (`immediate offset out of range`) and which is an unaligned store below it | **Partly contradicted**: the doc's own example (`U8[16]` for 7 bytes) uses the risky form | #80 |
| 3, 4 | Up to 8 parameters (X0..X7) | Correct for ≤ 8. A 9th parameter is not read from the stack: its name is resolved as a global symbol (`ADRP X9, k`). With no such global, the link fails; with one, the function silently reads it (`p9(…, 9)` returned 0) | §7 "Excess: TODO (currently truncated)" is **wrong** | #84 |
| 4 | "The parser tracks block depth via the `║` count and the `╚═══ N ═══╝` numeric" | N is not checked: `╚═══ 9 ═══╝` at depth 2 and `╚═══ 5 ═══╝` at depth 1 are accepted and change nothing | **Contradicted** (N is decoration; `stack.sh` lints it) | #81 |
| 4 | Conditions: "LHS and RHS can be any expression" | 2-clause `Φ a ∧ b` is correct. 3 clauses: with comparisons → `// unresolved`; with bare operands → silently compiled as `a ≠ 0 ∧ b ≠ c` | **Contradicted** for chains | #73, #83 |
| 4 | "unsigned for U32/U64" comparisons | Signed for U64 (see §2 row); signed for INT32 is correct (`LDRSW`, `-5 > 0` false) | **Contradicted** for U64 | #78, #49 |
| 4 | `Φ` lists `╱` (≠) | `Φ a ╱ b` → `CMP; B.EQ else`; correct (3≠4 → 1, 3≠3 → 0) | Confirmed | — |
| 5 | Literals: `-100` is an INT32 literal | As a `*` operand, a negative literal produces `// unresolved: a *` and a stale register: `a * -3` with a=5 returned -3. `a * (0 - 3)` is correct | **Contradicted** for `*` | #75 |
| 5 | "`*` of two INT32 produces INT64 via `SMULL`" | Depends on the destination type. INT32×INT32 into an **INT64** local → `SMULL X9, W9, W10` (100000² = 10000000000 ✓). Into an **INT32** local → `LDRSW` + `MUL X9, X9, X10`, stored and re-read with `LDRSW`, i.e. 32-bit wrap (100000² → 1410065408, same as C). U32 *params* → `UMULL` (widening, not truncated); U32 *locals* initialised from U64 → `MUL X`; U16×U16 → `MUL X` | **Partly confirmed**: true only when the result is INT64 | #67, #79 |
| 5 | (casts not documented) | `(INT64)x` → `// unresolved: (INT64)x` + stale register; returned 0 for x=-5 | Not a feature; do not use | #76 |
| 5 | Array subscript: "INT32 element → `LDRSW`. U32 → `LDR W`. U64 → `LDR X`. U8 → `LDRB`" | U32 and U8 confirmed. U16/INT16/I16 elements → `LDR X`/`STR X` with 8-byte stride (not in the doc's list) | Confirmed for listed types; U16/INT16 missing and broken | #74 |
| 7 | ABI: callee receives args in X0..X7 | The callee spills X0..X7 as 64-bit and never zero/sign-extends narrow types. AAPCS64 leaves bits above the declared width unspecified, so a C caller can pass garbage there: U8 param with x0=0x1FF read as 0x1ff; U32 param with x0=0xDEAD00000005 read as 0xdead00000005 | **Hazard not documented** | #77 |
| 7 | "Locals … 8-byte aligned" | String-literal tails are written at non-4-aligned offsets (see §3 row) | Mostly true; exception above | #80 |
| 9 | "58 entries" in COMPILER_BUGS.md | The owner's table holds rows #1–#73 with gaps (#3, #13, #14, #66 only in prose, #68, #69 absent); this session added #74–#84 | Count is stale | — |
| header | "accepted by `compiler/core/aarch64_assembler.py`", "verified against … ML-DSA-65" | TAMGARUN uses `tools/asm/aarch64_assembler.py` and ML-DSA-87; only this assembler was checked | Paths differ | — |

### Safe subset (what `src/*.uagl` uses)

- Arrays: `U8`, `U32`, `INT32`, `U64`, structs. No 16-bit arrays.
- Every C-facing length and count is `U64` (or masked to 32 bits inside the function).
- Unsigned bounds: shifts, e.g. `((x >> k) ╱ 0)`, not `<`/`>` on U64.
- Negative constants: `a * (0 - N)`; no casts; explicit `& 0xFFFFFFFF` where 32-bit wrap matters.
- At most 8 parameters; no `else-if`; nest 2-clause `Φ` instead of 3-clause `∧`.
- String-literal locals sized exactly len+1.
- The pipeline (`stack.sh asm`) rejects any `// unresolved` line, which catches #66, #73, #75 and #76 but none of the
  silent ones.
