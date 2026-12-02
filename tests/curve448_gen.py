"""Generator for src/curve448.uagl (X448 / Ed448 in UAGL).

Usage: python3 -I tests/curve448_gen.py [OUT]   (default: <repo>/src/curve448.uagl)

The hot field routines (mul, sqr, add, sub, carry, mulk, frombytes, tobytes) are emitted as
straight-line code over U64 locals because the UAGL assembler spills every binop through the
stack: a fully unrolled 16x16 schoolbook product costs ~7 instructions per partial product,
the loop form ~40.  Everything else is written below in an indentation DSL that `blocks()`
turns into UAGL `║` prefixes and `╚═══ N ═══╝` closers (N = nesting depth).
Constants (p, d, base point, L, 4c) are computed here from their definitions.
"""
import os, sys

M28 = (1 << 28) - 1
P = 2**448 - 2**224 - 1
L = 2**446 - 13818066809895115352007386748515426880336692474882178609894547503885
GX = 224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710
GY = 298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660
D = (-39081) % P
assert (GY * GY + GX * GX - 1 - D * GX * GX * GY * GY) % P == 0, "base point not on curve"
C4 = 2**448 - 4 * L          # 2^448 == 4c (mod L), c = 2^446 - L
assert 0 < C4 < 2**226


def limbs(v, n):
    assert 0 <= v < 1 << (28 * n)
    return [(v >> (28 * i)) & M28 for i in range(n)]


def arr_global(name, vals):
    out = [f"· {name} ─ U64[{len(vals)}] ─ {{"]
    for i in range(0, len(vals), 4):
        out.append("║  " + ", ".join(f"0x{v:07x}" for v in vals[i:i + 4]) + ("," if i + 4 < len(vals) else ""))
    out.append("║  } ◇")
    return out


def blocks(text):
    """Indentation DSL -> UAGL. 4 spaces = one level. A line ending in '═╗' opens a block;
    dedent closes it with '╚═══ N ═══╝' where N = its depth (function body = 1)."""
    out, stack = [], []
    for raw in text.strip('\n').split('\n'):
        if not raw.strip():
            continue
        ind = (len(raw) - len(raw.lstrip(' '))) // 4
        s = raw.strip()
        while stack and ind <= stack[-1]:
            lv = stack.pop()
            out.append("║  " * lv + f"╚═══ {lv + 1} ═══╝")
        out.append("║  " * ind + s)
        if s.endswith('═╗'):
            stack.append(ind)
    while stack:
        lv = stack.pop()
        out.append("║  " * lv + f"╚═══ {lv + 1} ═══╝")
    return out


# ───────────────────────── straight-line field code ─────────────────────────
def B(s):  # body line
    return "║  " + s


def carry_wrap(v, n=16):
    """one carry pass over v0..v15 with the top carry folded as 2^448 = 2^224 + 1"""
    o = []
    for i in range(n - 1):
        o.append(B(f"{v}{i + 1} ─ {v}{i + 1} + ({v}{i} >> 28) ◇"))
        o.append(B(f"{v}{i} ─ {v}{i} & 0xFFFFFFF ◇"))
    o.append(B(f"tc ─ {v}15 >> 28 ◇"))
    o.append(B(f"{v}15 ─ {v}15 & 0xFFFFFFF ◇"))
    o.append(B(f"{v}0 ─ {v}0 + tc ◇"))
    o.append(B(f"{v}8 ─ {v}8 + tc ◇"))
    return o


def carry_nowrap(v):
    o = []
    for i in range(15):
        o.append(B(f"{v}{i + 1} ─ {v}{i + 1} + ({v}{i} >> 28) ◇"))
        o.append(B(f"{v}{i} ─ {v}{i} & 0xFFFFFFF ◇"))
    return o


def decl(names):
    return [B(f"· {n} ─ U64 ─ 0 ◇") for n in names]


def store(dst, v):
    return [B(f"{dst}[{i}] ─ {v}{i} ◇") for i in range(16)]


def gen_mul():
    o = ["/* h = f * g mod p.  Inputs: limbs < 2^28 + 4 (every c448_fe_* output satisfies this).",
         "   Column sums: <= 16 products < 2^56.0001 each -> c_k < 2^60.01.  Fold of c16..c30",
         "   (2^448 = 2^224 + 1, done top-down so c16..c22 absorb c24..c30 first): c16..c22 < 2^61.01,",
         "   c0..c15 < 2^60.01 + 2 * 2^61.01 < 2^62.4 < 2^64.  No 128-bit type needed.  (Interval",
         "   evaluation of this exact code with all input limbs = 2^28 + 4 gives max 2^61.25.)",
         "   Two wrapping carry passes -> limbs < 2^28 except c0, c8 <= 2^28.  h may alias f or g. */",
         "△ c448_fe_mul ○ h ─ @U64 ─ f ─ @U64 ─ g ─ @U64 ─ VOID ═╗"]
    for i in range(16):
        o.append(B(f"· f{i} ─ U64 ─ f[{i}] ◇"))
    for i in range(16):
        o.append(B(f"· g{i} ─ U64 ─ g[{i}] ◇"))
    o.append(B("· tc ─ U64 ─ 0 ◇"))
    for k in range(31):
        terms = [f"f{i} * g{k - i}" for i in range(16) if 0 <= k - i < 16]
        o.append(B(f"· c{k} ─ U64 ─ {' + '.join(terms)} ◇"))
    o += fold()
    o += carry_wrap('c') + carry_wrap('c') + store('h', 'c')
    o.append("╚═══ 1 ═══╝")
    return o


def fold():
    o = []
    for k in range(30, 15, -1):
        o.append(B(f"c{k - 16} ─ c{k - 16} + c{k} ◇"))
        o.append(B(f"c{k - 8} ─ c{k - 8} + c{k} ◇"))
    return o


def gen_sqr():
    o = ["/* h = f^2 mod p; same bounds as c448_fe_mul (d_i = 2 f_i, so each column is still a",
         "   sum of at most 16 terms below 2^56.0001 when counted as in the product). */",
         "△ c448_fe_sqr ○ h ─ @U64 ─ f ─ @U64 ─ VOID ═╗"]
    for i in range(16):
        o.append(B(f"· f{i} ─ U64 ─ f[{i}] ◇"))
    for i in range(16):
        o.append(B(f"· d{i} ─ U64 ─ f{i} + f{i} ◇"))
    o.append(B("· tc ─ U64 ─ 0 ◇"))
    for k in range(31):
        terms = [f"d{i} * f{k - i}" for i in range(16) if i < k - i < 16]
        if k % 2 == 0 and k // 2 < 16:
            terms.append(f"f{k // 2} * f{k // 2}")
        o.append(B(f"· c{k} ─ U64 ─ {' + '.join(terms)} ◇"))
    o += fold()
    o += carry_wrap('c') + carry_wrap('c') + store('h', 'c')
    o.append("╚═══ 1 ═══╝")
    return o


P2 = [2 * M28] * 16
P2[8] = 2 * (M28 - 1)        # 2p as non-normalised limbs (2p does not fit 16 x 28 bits)
assert sum(v << (28 * i) for i, v in enumerate(P2)) == 2 * P


def gen_addsub():
    o = ["/* h = f + g, carried (inputs < 2^28 + 4 -> sum < 2^29 + 8; 2 passes -> < 2^28 + 4) */",
         "△ c448_fe_add ○ h ─ @U64 ─ f ─ @U64 ─ g ─ @U64 ─ VOID ═╗", B("· tc ─ U64 ─ 0 ◇")]
    for i in range(16):
        o.append(B(f"· c{i} ─ U64 ─ f[{i}] + g[{i}] ◇"))
    o += carry_wrap('c') + carry_wrap('c') + store('h', 'c') + ["╚═══ 1 ═══╝", ""]
    o += ["/* h = f - g = f + 2p - g, carried.  Needs g limbs <= 2^29 - 4 (true for all outputs",
          "   here: < 2^28 + 4), so every per-limb value stays non-negative. */",
          "△ c448_fe_sub ○ h ─ @U64 ─ f ─ @U64 ─ g ─ @U64 ─ VOID ═╗", B("· tc ─ U64 ─ 0 ◇")]
    for i in range(16):
        o.append(B(f"· c{i} ─ U64 ─ f[{i}] + 0x{P2[i]:x} - g[{i}] ◇"))
    o += carry_wrap('c') + carry_wrap('c') + store('h', 'c') + ["╚═══ 1 ═══╝", ""]
    o += ["/* h = f * k for a small public constant k < 2^20 (39081 here): f_i k < 2^48.1, 2 passes */",
          "△ c448_fe_mulk ○ h ─ @U64 ─ f ─ @U64 ─ k ─ U64 ─ VOID ═╗", B("· tc ─ U64 ─ 0 ◇")]
    for i in range(16):
        o.append(B(f"· c{i} ─ U64 ─ f[{i}] * k ◇"))
    o += carry_wrap('c') + carry_wrap('c') + store('h', 'c') + ["╚═══ 1 ═══╝"]
    return o


def gen_bytes():
    o = ["/* 56 little-endian bytes -> 16 x 28-bit limbs (value < 2^448, may be >= p: fine mod p) */",
         "△ c448_fe_frombytes ○ h ─ @U64 ─ s ─ @U8 ─ VOID ═╗", B("· w ─ U64 ─ 0 ◇")]
    for k in range(8):
        parts = [f"s[{7 * k}]"] + [f"(s[{7 * k + j}] << {8 * j})" for j in range(1, 7)]
        o.append(B(f"w ─ {' | '.join(parts)} ◇"))
        o.append(B(f"h[{2 * k}] ─ w & 0xFFFFFFF ◇"))
        o.append(B(f"h[{2 * k + 1}] ─ w >> 28 ◇"))
    o.append("╚═══ 1 ═══╝")
    o += ["",
          "/* s[0..55] = canonical encoding of h (h is read, not modified).",
          "   3 wrapping passes + 1 plain pass give V < 2^448 with limbs < 2^28 (if the 3rd pass",
          "   wraps, V < 2^227 afterwards, so the 4th pass cannot carry out).  Then u = V + 2^224 + 1",
          "   = V - p + 2^448: its carry out of bit 448 is 1 iff V >= p; select u or V by mask. */",
          "△ c448_fe_tobytes ○ s ─ @U8 ─ h ─ @U64 ─ VOID ═╗"]
    o += decl(["tc", "w", "msk", "nmsk"])
    for i in range(16):
        o.append(B(f"· c{i} ─ U64 ─ h[{i}] ◇"))
    o += carry_wrap('c') + carry_wrap('c') + carry_wrap('c') + carry_nowrap('c')
    o.append(B("c15 ─ c15 & 0xFFFFFFF ◇"))
    for i in range(16):
        e = f"c{i} + 1" if i in (0, 8) else f"c{i}"
        o.append(B(f"· u{i} ─ U64 ─ {e} ◇"))
    o += carry_nowrap('u')
    o.append(B("msk ─ 0 - (u15 >> 28) ◇"))
    o.append(B("u15 ─ u15 & 0xFFFFFFF ◇"))
    o.append(B("nmsk ─ ~msk ◇"))
    for i in range(16):
        o.append(B(f"c{i} ─ (u{i} & msk) | (c{i} & nmsk) ◇"))
    for k in range(8):
        o.append(B(f"w ─ c{2 * k} | (c{2 * k + 1} << 28) ◇"))
        for j in range(7):
            o.append(B(f"s[{7 * k + j}] ─ (w >> {8 * j}) & 255 ◇" if j else f"s[{7 * k}] ─ w & 255 ◇"))
    o.append("╚═══ 1 ═══╝")
    return o


# ─────────────────────────────── DSL sections ───────────────────────────────
FIELD_MISC = r'''
/* ---- small field helpers ---- */
△ c448_fe_copy ○ h ─ @U64 ─ f ─ @U64 ─ VOID ═╗
    · i ─ U64 ─ 0 ◇
    ⁿ i < 16 ═╗
        h[i] ─ f[i] ◇
        i ─ i + 1 ◇

△ c448_fe_zero ○ h ─ @U64 ─ VOID ═╗
    · i ─ U64 ─ 0 ◇
    ⁿ i < 16 ═╗
        h[i] ─ 0 ◇
        i ─ i + 1 ◇

△ c448_fe_one ○ h ─ @U64 ─ VOID ═╗
    c448_fe_zero ○ h ◇
    h[0] ─ 1 ◇

/* constant-time conditional swap, swap in {0,1} */
△ c448_fe_cswap ○ swap ─ U64 ─ f ─ @U64 ─ g ─ @U64 ─ VOID ═╗
    · i ─ U64 ─ 0 ◇
    · msk ─ U64 ─ 0 ◇
    · t ─ U64 ─ 0 ◇
    msk ─ 0 - swap ◇
    ⁿ i < 16 ═╗
        t ─ (f[i] ^ g[i]) & msk ◇
        f[i] ─ f[i] ^ t ◇
        g[i] ─ g[i] ^ t ◇
        i ─ i + 1 ◇

/* h = f^(2^n), n >= 0 (public) */
△ c448_fe_sqrn ○ h ─ @U64 ─ f ─ @U64 ─ n ─ U64 ─ VOID ═╗
    · i ─ U64 ─ 0 ◇
    c448_fe_copy ○ h ─ f ◇
    ⁿ i < n ═╗
        c448_fe_sqr ○ h ─ h ◇
        i ─ i + 1 ◇

/* out = a^((p-3)/4) = a^(2^446 - 2^222 - 1): x_k := a^(2^k - 1),
   result = x223^(2^223) * x222.  out may alias a. */
△ c448_fe_pow_pm3d4 ○ out ─ @U64 ─ a ─ @U64 ─ VOID ═╗
    · x1 ─ U64[16] ─ 0 ◇
    · x3 ─ U64[16] ─ 0 ◇
    · x6 ─ U64[16] ─ 0 ◇
    · x24 ─ U64[16] ─ 0 ◇
    · x30 ─ U64[16] ─ 0 ◇
    · xa ─ U64[16] ─ 0 ◇
    · xb ─ U64[16] ─ 0 ◇
    c448_fe_copy ○ &x1[0] ─ a ◇
    c448_fe_sqr ○ &xa[0] ─ &x1[0] ◇
    c448_fe_mul ○ &xa[0] ─ &xa[0] ─ &x1[0] ◇
    c448_fe_sqr ○ &x3[0] ─ &xa[0] ◇
    c448_fe_mul ○ &x3[0] ─ &x3[0] ─ &x1[0] ◇
    c448_fe_sqrn ○ &x6[0] ─ &x3[0] ─ 3 ◇
    c448_fe_mul ○ &x6[0] ─ &x6[0] ─ &x3[0] ◇
    c448_fe_sqrn ○ &xa[0] ─ &x6[0] ─ 6 ◇
    c448_fe_mul ○ &xa[0] ─ &xa[0] ─ &x6[0] ◇
    c448_fe_sqrn ○ &x24[0] ─ &xa[0] ─ 12 ◇
    c448_fe_mul ○ &x24[0] ─ &x24[0] ─ &xa[0] ◇
    c448_fe_sqrn ○ &x30[0] ─ &x24[0] ─ 6 ◇
    c448_fe_mul ○ &x30[0] ─ &x30[0] ─ &x6[0] ◇
    c448_fe_sqrn ○ &xa[0] ─ &x24[0] ─ 24 ◇
    c448_fe_mul ○ &xa[0] ─ &xa[0] ─ &x24[0] ◇
    c448_fe_sqrn ○ &xb[0] ─ &xa[0] ─ 48 ◇
    c448_fe_mul ○ &xb[0] ─ &xb[0] ─ &xa[0] ◇
    c448_fe_sqrn ○ &xa[0] ─ &xb[0] ─ 96 ◇
    c448_fe_mul ○ &xa[0] ─ &xa[0] ─ &xb[0] ◇
    c448_fe_sqrn ○ &xb[0] ─ &xa[0] ─ 30 ◇
    c448_fe_mul ○ &xb[0] ─ &xb[0] ─ &x30[0] ◇
    c448_fe_sqr ○ &xa[0] ─ &xb[0] ◇
    c448_fe_mul ○ &xa[0] ─ &xa[0] ─ &x1[0] ◇
    c448_fe_sqrn ○ &xa[0] ─ &xa[0] ─ 223 ◇
    c448_fe_mul ○ out ─ &xa[0] ─ &xb[0] ◇
    c448_wipe ○ &x1[0] ─ 128 ◇
    c448_wipe ○ &x3[0] ─ 128 ◇
    c448_wipe ○ &x6[0] ─ 128 ◇
    c448_wipe ○ &x24[0] ─ 128 ◇
    c448_wipe ○ &x30[0] ─ 128 ◇
    c448_wipe ○ &xa[0] ─ 128 ◇
    c448_wipe ○ &xb[0] ─ 128 ◇

/* out = a^(p-2) = (a^((p-3)/4))^4 * a   (0 -> 0) */
△ c448_fe_invert ○ out ─ @U64 ─ a ─ @U64 ─ VOID ═╗
    · t ─ U64[16] ─ 0 ◇
    c448_fe_pow_pm3d4 ○ &t[0] ─ a ◇
    c448_fe_sqr ○ &t[0] ─ &t[0] ◇
    c448_fe_sqr ○ &t[0] ─ &t[0] ◇
    c448_fe_mul ○ out ─ &t[0] ─ a ◇
    c448_wipe ○ &t[0] ─ 128 ◇

/* 1 if a == b mod p, else 0 (constant time) */
△ c448_fe_eq ○ a ─ @U64 ─ b ─ @U64 ─ U64 ═╗
    · ba ─ U8[56] ─ 0 ◇
    · bb ─ U8[56] ─ 0 ◇
    · i ─ U64 ─ 0 ◇
    · acc ─ U64 ─ 0 ◇
    c448_fe_tobytes ○ &ba[0] ─ a ◇
    c448_fe_tobytes ○ &bb[0] ─ b ◇
    ⁿ i < 56 ═╗
        acc ─ acc | (ba[i] ^ bb[i]) ◇
        i ─ i + 1 ◇
    → ((acc - 1) >> 63) & 1 ◇

/* 1 if a == 0 mod p */
△ c448_fe_iszero ○ a ─ @U64 ─ U64 ═╗
    · z ─ U64[16] ─ 0 ◇
    · r ─ U64 ─ 0 ◇
    r ─ c448_fe_eq ○ a ─ &z[0] ◇
    → r ◇

/* low bit of the canonical value */
△ c448_fe_parity ○ a ─ @U64 ─ U64 ═╗
    · ba ─ U8[56] ─ 0 ◇
    · r ─ U64 ─ 0 ◇
    c448_fe_tobytes ○ &ba[0] ─ a ◇
    r ─ ba[0] & 1 ◇
    c448_wipe ○ &ba[0] ─ 56 ◇
    → r ◇

/* h = -f */
△ c448_fe_neg ○ h ─ @U64 ─ f ─ @U64 ─ VOID ═╗
    · z ─ U64[16] ─ 0 ◇
    c448_fe_sub ○ h ─ &z[0] ─ f ◇

/* zero the 12 KiB of stack just below the caller's frame: callee frames of the ladder,
   field arithmetic and Keccak (fe_mul/pt_add/keccak_f1600 locals) are not wiped individually */
△ c448_scrub_stack ○ VOID ═╗
    · zz ─ U8[12288] ─ 0 ◇
    zz[0] ─ 0 ◇

/* zero n bytes */
△ c448_wipe ○ buf ─ @U8 ─ n ─ U64 ─ VOID ═╗
    · i ─ U64 ─ 0 ◇
    ⁿ i < n ═╗
        buf[i] ─ 0 ◇
        i ─ i + 1 ◇
'''

X448 = r'''
/* ---- X448 (RFC 7748 §5): Montgomery ladder, fixed 448 iterations, cswap masks ---- */
△ x448 ○ out ─ @U8 ─ scalar ─ @U8 ─ u ─ @U8 ─ VOID ═╗
    · k ─ U8[56] ─ 0 ◇
    · x1 ─ U64[16] ─ 0 ◇
    · x2 ─ U64[16] ─ 0 ◇
    · z2 ─ U64[16] ─ 0 ◇
    · x3 ─ U64[16] ─ 0 ◇
    · z3 ─ U64[16] ─ 0 ◇
    · ta ─ U64[16] ─ 0 ◇
    · tb ─ U64[16] ─ 0 ◇
    · aa ─ U64[16] ─ 0 ◇
    · bb ─ U64[16] ─ 0 ◇
    · te ─ U64[16] ─ 0 ◇
    · tc ─ U64[16] ─ 0 ◇
    · td ─ U64[16] ─ 0 ◇
    · da ─ U64[16] ─ 0 ◇
    · cb ─ U64[16] ─ 0 ◇
    · i ─ U64 ─ 0 ◇
    · n ─ U64 ─ 0 ◇
    · bi ─ U64 ─ 0 ◇
    · bt ─ U64 ─ 0 ◇
    · kt ─ U64 ─ 0 ◇
    · swap ─ U64 ─ 0 ◇
    ⁿ i < 56 ═╗
        k[i] ─ scalar[i] ◇
        i ─ i + 1 ◇
    k[0] ─ k[0] & 252 ◇
    k[55] ─ k[55] | 128 ◇
    c448_fe_frombytes ○ &x1[0] ─ u ◇
    c448_fe_one ○ &x2[0] ◇
    c448_fe_zero ○ &z2[0] ◇
    c448_fe_copy ○ &x3[0] ─ &x1[0] ◇
    c448_fe_one ○ &z3[0] ◇
    ⁿ n < 448 ═╗
        i ─ 447 - n ◇
        bi ─ i >> 3 ◇
        bt ─ i & 7 ◇
        kt ─ (k[bi] >> bt) & 1 ◇
        swap ─ swap ^ kt ◇
        c448_fe_cswap ○ swap ─ &x2[0] ─ &x3[0] ◇
        c448_fe_cswap ○ swap ─ &z2[0] ─ &z3[0] ◇
        swap ─ kt ◇
        c448_fe_add ○ &ta[0] ─ &x2[0] ─ &z2[0] ◇
        c448_fe_sqr ○ &aa[0] ─ &ta[0] ◇
        c448_fe_sub ○ &tb[0] ─ &x2[0] ─ &z2[0] ◇
        c448_fe_sqr ○ &bb[0] ─ &tb[0] ◇
        c448_fe_sub ○ &te[0] ─ &aa[0] ─ &bb[0] ◇
        c448_fe_add ○ &tc[0] ─ &x3[0] ─ &z3[0] ◇
        c448_fe_sub ○ &td[0] ─ &x3[0] ─ &z3[0] ◇
        c448_fe_mul ○ &da[0] ─ &td[0] ─ &ta[0] ◇
        c448_fe_mul ○ &cb[0] ─ &tc[0] ─ &tb[0] ◇
        c448_fe_add ○ &x3[0] ─ &da[0] ─ &cb[0] ◇
        c448_fe_sqr ○ &x3[0] ─ &x3[0] ◇
        c448_fe_sub ○ &z3[0] ─ &da[0] ─ &cb[0] ◇
        c448_fe_sqr ○ &z3[0] ─ &z3[0] ◇
        c448_fe_mul ○ &z3[0] ─ &z3[0] ─ &x1[0] ◇
        c448_fe_mul ○ &x2[0] ─ &aa[0] ─ &bb[0] ◇
        c448_fe_mulk ○ &z2[0] ─ &te[0] ─ 39081 ◇
        c448_fe_add ○ &z2[0] ─ &z2[0] ─ &aa[0] ◇
        c448_fe_mul ○ &z2[0] ─ &z2[0] ─ &te[0] ◇
        n ─ n + 1 ◇
    c448_fe_cswap ○ swap ─ &x2[0] ─ &x3[0] ◇
    c448_fe_cswap ○ swap ─ &z2[0] ─ &z3[0] ◇
    c448_fe_invert ○ &z2[0] ─ &z2[0] ◇
    c448_fe_mul ○ &x2[0] ─ &x2[0] ─ &z2[0] ◇
    c448_fe_tobytes ○ out ─ &x2[0] ◇
    c448_wipe ○ &k[0] ─ 56 ◇
    c448_wipe ○ &x2[0] ─ 128 ◇
    c448_wipe ○ &z2[0] ─ 128 ◇
    c448_wipe ○ &x3[0] ─ 128 ◇
    c448_wipe ○ &z3[0] ─ 128 ◇
    c448_wipe ○ &ta[0] ─ 128 ◇
    c448_wipe ○ &tb[0] ─ 128 ◇
    c448_wipe ○ &aa[0] ─ 128 ◇
    c448_wipe ○ &bb[0] ─ 128 ◇
    c448_wipe ○ &te[0] ─ 128 ◇
    c448_wipe ○ &tc[0] ─ 128 ◇
    c448_wipe ○ &td[0] ─ 128 ◇
    c448_wipe ○ &da[0] ─ 128 ◇
    c448_wipe ○ &cb[0] ─ 128 ◇
    swap ─ 0 ◇
    kt ─ 0 ◇
    c448_scrub_stack ○ ◇

/* out = X448(scalar, 5) */
△ x448_base ○ out ─ @U8 ─ scalar ─ @U8 ─ VOID ═╗
    · ub ─ U8[56] ─ 0 ◇
    ub[0] ─ 5 ◇
    x448 ○ out ─ scalar ─ &ub[0] ◇
'''

SCALAR = r'''
/* ---- scalars mod L (28-bit limbs) ---- */
/* x[0..nl) = little-endian bytes b[0..nb) split into 28-bit limbs (nb, nl public) */
△ c448_sc_load ○ x ─ @U64 ─ b ─ @U8 ─ nb ─ U64 ─ nl ─ U64 ─ VOID ═╗
    · i ─ U64 ─ 0 ◇
    · li ─ U64 ─ 0 ◇
    · acc ─ U64 ─ 0 ◇
    · nbits ─ U64 ─ 0 ◇
    · v ─ U64 ─ 0 ◇
    ⁿ li < nl ═╗
        x[li] ─ 0 ◇
        li ─ li + 1 ◇
    li ─ 0 ◇
    ⁿ i < nb ═╗
        v ─ b[i] ◇
        acc ─ acc | (v << nbits) ◇
        nbits ─ nbits + 8 ◇
        Φ nbits >= 28 ═╗
            x[li] ─ acc & 0xFFFFFFF ◇
            acc ─ acc >> 28 ◇
            nbits ─ nbits - 28 ◇
            li ─ li + 1 ◇
        i ─ i + 1 ◇
    Φ nbits > 0 ═╗
        x[li] ─ acc ◇
    acc ─ 0 ◇
    v ─ 0 ◇

/* b[0..56] = 16 normalised limbs x (value < 2^448), b[56] = 0 */
△ c448_sc_store ○ b ─ @U8 ─ x ─ @U64 ─ VOID ═╗
    · k ─ U64 ─ 0 ◇
    · j ─ U64 ─ 0 ◇
    · w ─ U64 ─ 0 ◇
    ⁿ k < 8 ═╗
        w ─ x[2 * k] | (x[2 * k + 1] << 28) ◇
        j ─ 0 ◇
        ⁿ j < 7 ═╗
            b[7 * k + j] ─ (w >> (8 * j)) & 255 ◇
            j ─ j + 1 ◇
        k ─ k + 1 ◇
    b[56] ─ 0 ◇
    w ─ 0 ◇

/* x (33 limbs, normalised, n significant): x = x_lo + x_hi * 2^448 == x_lo + x_hi * 4c (mod L).
   Columns: <= 9 products < 2^56 plus a limb -> < 2^60.  Result normalised in x[0..33). */
△ c448_sc_fold ○ x ─ @U64 ─ n ─ U64 ─ VOID ═╗
    · t ─ U64[34] ─ 0 ◇
    · i ─ U64 ─ 0 ◇
    · j ─ U64 ─ 0 ◇
    · m ─ U64 ─ 0 ◇
    · hv ─ U64 ─ 0 ◇
    m ─ n - 16 ◇
    ⁿ i < m ═╗
        hv ─ x[16 + i] ◇
        j ─ 0 ◇
        ⁿ j < 9 ═╗
            t[i + j] ─ t[i + j] + (hv * C448_C4[j]) ◇
            j ─ j + 1 ◇
        i ─ i + 1 ◇
    i ─ 0 ◇
    ⁿ i < 16 ═╗
        t[i] ─ t[i] + x[i] ◇
        i ─ i + 1 ◇
    i ─ 0 ◇
    ⁿ i < 33 ═╗
        t[i + 1] ─ t[i + 1] + (t[i] >> 28) ◇
        t[i] ─ t[i] & 0xFFFFFFF ◇
        x[i] ─ t[i] ◇
        i ─ i + 1 ◇
    c448_wipe ○ &t[0] ─ 272 ◇
    hv ─ 0 ◇

/* x (17 limbs) = x - mm if x >= mm (constant time) */
△ c448_sc_condsub ○ x ─ @U64 ─ mm ─ @U64 ─ VOID ═╗
    · t ─ U64[17] ─ 0 ◇
    · i ─ U64 ─ 0 ◇
    · dv ─ U64 ─ 0 ◇
    · br ─ U64 ─ 0 ◇
    · msk ─ U64 ─ 0 ◇
    · nmsk ─ U64 ─ 0 ◇
    ⁿ i < 17 ═╗
        dv ─ x[i] - mm[i] - br ◇
        br ─ (dv >> 63) & 1 ◇
        t[i] ─ dv & 0xFFFFFFF ◇
        i ─ i + 1 ◇
    msk ─ br - 1 ◇
    nmsk ─ ~msk ◇
    i ─ 0 ◇
    ⁿ i < 17 ═╗
        x[i] ─ (t[i] & msk) | (x[i] & nmsk) ◇
        i ─ i + 1 ◇
    c448_wipe ○ &t[0] ─ 136 ◇
    dv ─ 0 ◇

/* x: 33 normalised limbs (< 2^924) -> x[0..16) = x mod L, x[16..33) = 0.
   bit sizes: 912 -fold-> 691 -fold-> 470 -fold-> < 2^448 + 2^248 < 5L;
   then conditional subtraction of 4L, 2L, L leaves < L. */
△ c448_sc_reduce ○ x ─ @U64 ─ VOID ═╗
    c448_sc_fold ○ x ─ 33 ◇
    c448_sc_fold ○ x ─ 25 ◇
    c448_sc_fold ○ x ─ 17 ◇
    c448_sc_condsub ○ x ─ &C448_L4[0] ◇
    c448_sc_condsub ○ x ─ &C448_L2[0] ◇
    c448_sc_condsub ○ x ─ &C448_L1[0] ◇

/* out[57] = (64-bit-free) reduction of the 114-byte little-endian value h mod L */
△ c448_sc_from114 ○ out ─ @U8 ─ h ─ @U8 ─ VOID ═╗
    · x ─ U64[33] ─ 0 ◇
    c448_sc_load ○ &x[0] ─ h ─ 114 ─ 33 ◇
    c448_sc_reduce ○ &x[0] ◇
    c448_sc_store ○ out ─ &x[0] ◇
    c448_wipe ○ &x[0] ─ 264 ◇

/* out[57] = (r + k * s) mod L; r, k, s 57-byte little-endian (s < 2^448, r, k < L) */
△ c448_sc_muladd ○ out ─ @U8 ─ r ─ @U8 ─ k ─ @U8 ─ s ─ @U8 ─ VOID ═╗
    · xr ─ U64[17] ─ 0 ◇
    · xk ─ U64[17] ─ 0 ◇
    · xs ─ U64[17] ─ 0 ◇
    · z ─ U64[34] ─ 0 ◇
    · i ─ U64 ─ 0 ◇
    · j ─ U64 ─ 0 ◇
    · kv ─ U64 ─ 0 ◇
    c448_sc_load ○ &xr[0] ─ r ─ 57 ─ 17 ◇
    c448_sc_load ○ &xk[0] ─ k ─ 57 ─ 17 ◇
    c448_sc_load ○ &xs[0] ─ s ─ 57 ─ 17 ◇
    ⁿ i < 16 ═╗
        kv ─ xk[i] ◇
        j ─ 0 ◇
        ⁿ j < 16 ═╗
            z[i + j] ─ z[i + j] + (kv * xs[j]) ◇
            j ─ j + 1 ◇
        i ─ i + 1 ◇
    i ─ 0 ◇
    ⁿ i < 16 ═╗
        z[i] ─ z[i] + xr[i] ◇
        i ─ i + 1 ◇
    i ─ 0 ◇
    ⁿ i < 33 ═╗
        z[i + 1] ─ z[i + 1] + (z[i] >> 28) ◇
        z[i] ─ z[i] & 0xFFFFFFF ◇
        i ─ i + 1 ◇
    c448_sc_reduce ○ &z[0] ◇
    c448_sc_store ○ out ─ &z[0] ◇
    c448_wipe ○ &xr[0] ─ 136 ◇
    c448_wipe ○ &xk[0] ─ 136 ◇
    c448_wipe ○ &xs[0] ─ 136 ◇
    c448_wipe ○ &z[0] ─ 272 ◇
    kv ─ 0 ◇

/* 1 if the 57-byte little-endian value b is < L (public data) */
△ c448_sc_lt_l ○ b ─ @U8 ─ U64 ═╗
    · x ─ U64[17] ─ 0 ◇
    · i ─ U64 ─ 0 ◇
    · dv ─ U64 ─ 0 ◇
    · br ─ U64 ─ 0 ◇
    c448_sc_load ○ &x[0] ─ b ─ 57 ─ 17 ◇
    ⁿ i < 17 ═╗
        dv ─ x[i] - C448_L1[i] - br ◇
        br ─ (dv >> 63) & 1 ◇
        i ─ i + 1 ◇
    → br ◇
'''

POINT = r'''
/* ---- Ed448 points: projective (X:Y:Z) on x^2 + y^2 = 1 + d x^2 y^2, d = -39081 ---- */

□ C448Pt ═╗
║  X ─ U64[16]
║  Y ─ U64[16]
║  Z ─ U64[16]
╚═══ 1 ═══╝

△ c448_pt_ident ○ r ─ @C448Pt ─ VOID ═╗
    c448_fe_zero ○ &r ─ △ X[0] ◇
    c448_fe_one ○ &r ─ △ Y[0] ◇
    c448_fe_one ○ &r ─ △ Z[0] ◇

△ c448_pt_copy ○ r ─ @C448Pt ─ p ─ @C448Pt ─ VOID ═╗
    c448_fe_copy ○ &r ─ △ X[0] ─ &p ─ △ X[0] ◇
    c448_fe_copy ○ &r ─ △ Y[0] ─ &p ─ △ Y[0] ◇
    c448_fe_copy ○ &r ─ △ Z[0] ─ &p ─ △ Z[0] ◇

△ c448_pt_cswap ○ r ─ @C448Pt ─ q ─ @C448Pt ─ b ─ U64 ─ VOID ═╗
    c448_fe_cswap ○ b ─ &r ─ △ X[0] ─ &q ─ △ X[0] ◇
    c448_fe_cswap ○ b ─ &r ─ △ Y[0] ─ &q ─ △ Y[0] ◇
    c448_fe_cswap ○ b ─ &r ─ △ Z[0] ─ &q ─ △ Z[0] ◇

/* r = p + q (RFC 8032 §5.2.4, complete for this curve); r may alias p or q.
   E = d*C*D with d = -39081, so with e = 39081*C*D: F = B + e, G = B - e. */
△ c448_pt_add ○ r ─ @C448Pt ─ p ─ @C448Pt ─ q ─ @C448Pt ─ VOID ═╗
    · ta ─ U64[16] ─ 0 ◇
    · tb ─ U64[16] ─ 0 ◇
    · tc ─ U64[16] ─ 0 ◇
    · td ─ U64[16] ─ 0 ◇
    · te ─ U64[16] ─ 0 ◇
    · tf ─ U64[16] ─ 0 ◇
    · tg ─ U64[16] ─ 0 ◇
    · th ─ U64[16] ─ 0 ◇
    · t1 ─ U64[16] ─ 0 ◇
    · t2 ─ U64[16] ─ 0 ◇
    c448_fe_mul ○ &ta[0] ─ &p ─ △ Z[0] ─ &q ─ △ Z[0] ◇
    c448_fe_sqr ○ &tb[0] ─ &ta[0] ◇
    c448_fe_mul ○ &tc[0] ─ &p ─ △ X[0] ─ &q ─ △ X[0] ◇
    c448_fe_mul ○ &td[0] ─ &p ─ △ Y[0] ─ &q ─ △ Y[0] ◇
    c448_fe_add ○ &t1[0] ─ &p ─ △ X[0] ─ &p ─ △ Y[0] ◇
    c448_fe_add ○ &t2[0] ─ &q ─ △ X[0] ─ &q ─ △ Y[0] ◇
    c448_fe_mul ○ &th[0] ─ &t1[0] ─ &t2[0] ◇
    c448_fe_mul ○ &te[0] ─ &tc[0] ─ &td[0] ◇
    c448_fe_mulk ○ &te[0] ─ &te[0] ─ 39081 ◇
    c448_fe_add ○ &tf[0] ─ &tb[0] ─ &te[0] ◇
    c448_fe_sub ○ &tg[0] ─ &tb[0] ─ &te[0] ◇
    c448_fe_sub ○ &th[0] ─ &th[0] ─ &tc[0] ◇
    c448_fe_sub ○ &th[0] ─ &th[0] ─ &td[0] ◇
    c448_fe_mul ○ &t1[0] ─ &ta[0] ─ &tf[0] ◇
    c448_fe_mul ○ &r ─ △ X[0] ─ &t1[0] ─ &th[0] ◇
    c448_fe_sub ○ &t2[0] ─ &td[0] ─ &tc[0] ◇
    c448_fe_mul ○ &t1[0] ─ &ta[0] ─ &tg[0] ◇
    c448_fe_mul ○ &r ─ △ Y[0] ─ &t1[0] ─ &t2[0] ◇
    c448_fe_mul ○ &r ─ △ Z[0] ─ &tf[0] ─ &tg[0] ◇

/* r = 2p (RFC 8032 §5.2.4 doubling); r may alias p */
△ c448_pt_dbl ○ r ─ @C448Pt ─ p ─ @C448Pt ─ VOID ═╗
    · tb ─ U64[16] ─ 0 ◇
    · tc ─ U64[16] ─ 0 ◇
    · td ─ U64[16] ─ 0 ◇
    · te ─ U64[16] ─ 0 ◇
    · th ─ U64[16] ─ 0 ◇
    · tj ─ U64[16] ─ 0 ◇
    · t1 ─ U64[16] ─ 0 ◇
    c448_fe_add ○ &t1[0] ─ &p ─ △ X[0] ─ &p ─ △ Y[0] ◇
    c448_fe_sqr ○ &tb[0] ─ &t1[0] ◇
    c448_fe_sqr ○ &tc[0] ─ &p ─ △ X[0] ◇
    c448_fe_sqr ○ &td[0] ─ &p ─ △ Y[0] ◇
    c448_fe_sqr ○ &th[0] ─ &p ─ △ Z[0] ◇
    c448_fe_add ○ &te[0] ─ &tc[0] ─ &td[0] ◇
    c448_fe_add ○ &th[0] ─ &th[0] ─ &th[0] ◇
    c448_fe_sub ○ &tj[0] ─ &te[0] ─ &th[0] ◇
    c448_fe_sub ○ &t1[0] ─ &tb[0] ─ &te[0] ◇
    c448_fe_mul ○ &r ─ △ X[0] ─ &t1[0] ─ &tj[0] ◇
    c448_fe_sub ○ &t1[0] ─ &tc[0] ─ &td[0] ◇
    c448_fe_mul ○ &r ─ △ Y[0] ─ &te[0] ─ &t1[0] ◇
    c448_fe_mul ○ &r ─ △ Z[0] ─ &te[0] ─ &tj[0] ◇

/* r = s * p, s = 56 little-endian bytes (bits 0..447).  Montgomery ladder over all
   448 bits with complete formulas and cswap masks: no secret-dependent branch or index. */
△ c448_pt_smul ○ r ─ @C448Pt ─ p ─ @C448Pt ─ s ─ @U8 ─ VOID ═╗
    · q ─ C448Pt ─ 0 ◇
    · n ─ U64 ─ 0 ◇
    · i ─ U64 ─ 0 ◇
    · bi ─ U64 ─ 0 ◇
    · bt ─ U64 ─ 0 ◇
    · kb ─ U64 ─ 0 ◇
    c448_pt_copy ○ &q ─ p ◇
    c448_pt_ident ○ r ◇
    ⁿ n < 448 ═╗
        i ─ 447 - n ◇
        bi ─ i >> 3 ◇
        bt ─ i & 7 ◇
        kb ─ (s[bi] >> bt) & 1 ◇
        c448_pt_cswap ○ r ─ &q ─ kb ◇
        c448_pt_add ○ &q ─ r ─ &q ◇
        c448_pt_dbl ○ r ─ r ◇
        c448_pt_cswap ○ r ─ &q ─ kb ◇
        n ─ n + 1 ◇
    c448_wipe ○ &q ─ 384 ◇
    kb ─ 0 ◇

△ c448_pt_base ○ r ─ @C448Pt ─ VOID ═╗
    c448_fe_copy ○ &r ─ △ X[0] ─ &C448_GX[0] ◇
    c448_fe_copy ○ &r ─ △ Y[0] ─ &C448_GY[0] ◇
    c448_fe_one ○ &r ─ △ Z[0] ◇

/* out[57] = encode(p): y (56 bytes, canonical) || (x mod 2) << 7 */
△ c448_pt_encode ○ out ─ @U8 ─ p ─ @C448Pt ─ VOID ═╗
    · zi ─ U64[16] ─ 0 ◇
    · tx ─ U64[16] ─ 0 ◇
    · ty ─ U64[16] ─ 0 ◇
    · par ─ U64 ─ 0 ◇
    c448_fe_invert ○ &zi[0] ─ &p ─ △ Z[0] ◇
    c448_fe_mul ○ &tx[0] ─ &p ─ △ X[0] ─ &zi[0] ◇
    c448_fe_mul ○ &ty[0] ─ &p ─ △ Y[0] ─ &zi[0] ◇
    c448_fe_tobytes ○ out ─ &ty[0] ◇
    par ─ c448_fe_parity ○ &tx[0] ◇
    out[56] ─ par << 7 ◇
    c448_wipe ○ &zi[0] ─ 128 ◇
    c448_wipe ○ &tx[0] ─ 128 ◇
    c448_wipe ○ &ty[0] ─ 128 ◇

/* r = decode(b[57]) per RFC 8032 §5.2.3 (strict).  0 ok, -1 invalid:
   b[56] & 0x7f != 0, y >= p, no square root, or x = 0 with sign bit 1. (public data) */
△ c448_pt_decode ○ r ─ @C448Pt ─ b ─ @U8 ─ S32 ═╗
    · ty ─ U64[16] ─ 0 ◇
    · tu ─ U64[16] ─ 0 ◇
    · tv ─ U64[16] ─ 0 ◇
    · t1 ─ U64[16] ─ 0 ◇
    · t2 ─ U64[16] ─ 0 ◇
    · tx ─ U64[16] ─ 0 ◇
    · one ─ U64[16] ─ 0 ◇
    · i ─ U64 ─ 0 ◇
    · dv ─ U64 ─ 0 ◇
    · br ─ U64 ─ 0 ◇
    · sgn ─ U64 ─ 0 ◇
    · top ─ U64 ─ 0 ◇
    · ok ─ U64 ─ 0 ◇
    · par ─ U64 ─ 0 ◇
    top ─ b[56] ◇
    sgn ─ top >> 7 ◇
    top ─ top & 127 ◇
    Φ top != 0 ═╗
        → -1 ◇
    c448_fe_frombytes ○ &ty[0] ─ b ◇
    ⁿ i < 16 ═╗
        dv ─ ty[i] - C448_P[i] - br ◇
        br ─ (dv >> 63) & 1 ◇
        i ─ i + 1 ◇
    Φ br == 0 ═╗
        → -1 ◇
    c448_fe_one ○ &one[0] ◇
    c448_fe_sqr ○ &t1[0] ─ &ty[0] ◇
    c448_fe_sub ○ &tu[0] ─ &t1[0] ─ &one[0] ◇
    c448_fe_mulk ○ &t2[0] ─ &t1[0] ─ 39081 ◇
    c448_fe_add ○ &t2[0] ─ &t2[0] ─ &one[0] ◇
    c448_fe_neg ○ &tv[0] ─ &t2[0] ◇
    c448_fe_sqr ○ &t1[0] ─ &tu[0] ◇
    c448_fe_mul ○ &t1[0] ─ &t1[0] ─ &tu[0] ◇
    c448_fe_mul ○ &t1[0] ─ &t1[0] ─ &tv[0] ◇
    c448_fe_sqr ○ &t2[0] ─ &tu[0] ◇
    c448_fe_mul ○ &t2[0] ─ &t2[0] ─ &t1[0] ◇
    c448_fe_sqr ○ &tx[0] ─ &tv[0] ◇
    c448_fe_mul ○ &t2[0] ─ &t2[0] ─ &tx[0] ◇
    c448_fe_pow_pm3d4 ○ &t2[0] ─ &t2[0] ◇
    c448_fe_mul ○ &tx[0] ─ &t1[0] ─ &t2[0] ◇
    c448_fe_sqr ○ &t1[0] ─ &tx[0] ◇
    c448_fe_mul ○ &t1[0] ─ &t1[0] ─ &tv[0] ◇
    ok ─ c448_fe_eq ○ &t1[0] ─ &tu[0] ◇
    Φ ok == 0 ═╗
        → -1 ◇
    ok ─ c448_fe_iszero ○ &tx[0] ◇
    Φ ok == 1 ═╗
        Φ sgn == 1 ═╗
            → -1 ◇
    par ─ c448_fe_parity ○ &tx[0] ◇
    Φ par != sgn ═╗
        c448_fe_neg ○ &tx[0] ─ &tx[0] ◇
    c448_fe_copy ○ &r ─ △ X[0] ─ &tx[0] ◇
    c448_fe_copy ○ &r ─ △ Y[0] ─ &ty[0] ◇
    c448_fe_one ○ &r ─ △ Z[0] ◇
    → 0 ◇
'''

EDDSA = r'''
/* ---- Ed448 (RFC 8032 §5.2), SHAKE256 from primitives.uagl ---- */
/* absorb dom4(0, ctx) = "SigEd448" || 0x00 || len(ctx) || ctx  (caller checks ctxlen <= 255) */
△ c448_dom4 ○ st ─ @Shake256State ─ ctx ─ @U8 ─ ctxlen ─ U64 ─ VOID ═╗
    · dd ─ U8[10] ─ 0 ◇
    dd[0] ─ 83 ◇
    dd[1] ─ 105 ◇
    dd[2] ─ 103 ◇
    dd[3] ─ 69 ◇
    dd[4] ─ 100 ◇
    dd[5] ─ 52 ◇
    dd[6] ─ 52 ◇
    dd[7] ─ 56 ◇
    dd[8] ─ 0 ◇
    dd[9] ─ ctxlen & 255 ◇
    shake256_absorb ○ st ─ &dd[0] ─ 10 ◇
    shake256_absorb ○ st ─ ctx ─ ctxlen ◇

/* h[114] = SHAKE256(sk[57]); h[0..57] := clamped scalar s (h[0] &= 0xfc, h[56] = 0, h[55] |= 0x80) */
△ c448_expand ○ h ─ @U8 ─ sk ─ @U8 ─ VOID ═╗
    · st ─ Shake256State ─ 0 ◇
    shake256_init ○ &st ◇
    shake256_absorb ○ &st ─ sk ─ 57 ◇
    shake256_finalize ○ &st ◇
    shake256_squeeze ○ &st ─ h ─ 114 ◇
    h[0] ─ h[0] & 252 ◇
    h[56] ─ 0 ◇
    h[55] ─ h[55] | 128 ◇
    c448_wipe ○ &st ─ 348 ◇

/* pk[57] = encode([s]B), s = clamp(SHAKE256(sk[57], 114)[0..57]) */
△ ed448_publickey ○ sk ─ @U8 ─ pk ─ @U8 ─ VOID ═╗
    · h ─ U8[114] ─ 0 ◇
    · gb ─ C448Pt ─ 0 ◇
    · pa ─ C448Pt ─ 0 ◇
    c448_expand ○ &h[0] ─ sk ◇
    c448_pt_base ○ &gb ◇
    c448_pt_smul ○ &pa ─ &gb ─ &h[0] ◇
    c448_pt_encode ○ pk ─ &pa ◇
    c448_wipe ○ &h[0] ─ 114 ◇
    c448_wipe ○ &pa ─ 384 ◇
    c448_scrub_stack ○ ◇

/* sig[114] = Ed448 signature of msg[mlen] under ctx[ctxlen] (pk derived from sk).
   0 ok, -1 if ctxlen > 255. */
△ ed448_sign ○ sig ─ @U8 ─ msg ─ @U8 ─ mlen ─ U64 ─ ctx ─ @U8 ─ ctxlen ─ U64 ─ sk ─ @U8 ─ S32 ═╗
    · h ─ U8[114] ─ 0 ◇
    · hr ─ U8[114] ─ 0 ◇
    · rs ─ U8[57] ─ 0 ◇
    · ks ─ U8[57] ─ 0 ◇
    · pk ─ U8[57] ─ 0 ◇
    · gb ─ C448Pt ─ 0 ◇
    · pa ─ C448Pt ─ 0 ◇
    · st ─ Shake256State ─ 0 ◇
    · hi ─ U64 ─ 0 ◇
    hi ─ ctxlen >> 8 ◇
    Φ hi != 0 ═╗
        → -1 ◇
    c448_expand ○ &h[0] ─ sk ◇
    c448_pt_base ○ &gb ◇
    c448_pt_smul ○ &pa ─ &gb ─ &h[0] ◇
    c448_pt_encode ○ &pk[0] ─ &pa ◇
    shake256_init ○ &st ◇
    c448_dom4 ○ &st ─ ctx ─ ctxlen ◇
    shake256_absorb ○ &st ─ &h[57] ─ 57 ◇
    shake256_absorb ○ &st ─ msg ─ mlen ◇
    shake256_finalize ○ &st ◇
    shake256_squeeze ○ &st ─ &hr[0] ─ 114 ◇
    c448_sc_from114 ○ &rs[0] ─ &hr[0] ◇
    c448_pt_smul ○ &pa ─ &gb ─ &rs[0] ◇
    c448_pt_encode ○ sig ─ &pa ◇
    shake256_init ○ &st ◇
    c448_dom4 ○ &st ─ ctx ─ ctxlen ◇
    shake256_absorb ○ &st ─ sig ─ 57 ◇
    shake256_absorb ○ &st ─ &pk[0] ─ 57 ◇
    shake256_absorb ○ &st ─ msg ─ mlen ◇
    shake256_finalize ○ &st ◇
    shake256_squeeze ○ &st ─ &hr[0] ─ 114 ◇
    c448_sc_from114 ○ &ks[0] ─ &hr[0] ◇
    c448_sc_muladd ○ &sig[57] ─ &rs[0] ─ &ks[0] ─ &h[0] ◇
    c448_wipe ○ &h[0] ─ 114 ◇
    c448_wipe ○ &hr[0] ─ 114 ◇
    c448_wipe ○ &rs[0] ─ 57 ◇
    c448_wipe ○ &ks[0] ─ 57 ◇
    c448_wipe ○ &pa ─ 384 ◇
    c448_wipe ○ &st ─ 348 ◇
    c448_scrub_stack ○ ◇
    → 0 ◇

/* 0 = valid, -1 = invalid.  Strict: ctxlen <= 255, S < L, canonical A and R (y < p, no
   x = 0 with sign 1, byte 56 bits 0..6 zero), then encode([S]B + [k](-A)) == R bytes
   (cofactorless check, permitted by RFC 8032 §5.2.7). */
△ ed448_verify ○ sig ─ @U8 ─ msg ─ @U8 ─ mlen ─ U64 ─ ctx ─ @U8 ─ ctxlen ─ U64 ─ pk ─ @U8 ─ S32 ═╗
    · hr ─ U8[114] ─ 0 ◇
    · ks ─ U8[57] ─ 0 ◇
    · rb ─ U8[57] ─ 0 ◇
    · pa ─ C448Pt ─ 0 ◇
    · pr ─ C448Pt ─ 0 ◇
    · gb ─ C448Pt ─ 0 ◇
    · p1 ─ C448Pt ─ 0 ◇
    · st ─ Shake256State ─ 0 ◇
    · hi ─ U64 ─ 0 ◇
    · ok ─ U64 ─ 0 ◇
    · rc ─ S32 ─ 0 ◇
    · i ─ U64 ─ 0 ◇
    · diff ─ U64 ─ 0 ◇
    hi ─ ctxlen >> 8 ◇
    Φ hi != 0 ═╗
        → -1 ◇
    ok ─ c448_sc_lt_l ○ &sig[57] ◇
    Φ ok == 0 ═╗
        → -1 ◇
    rc ─ c448_pt_decode ○ &pa ─ pk ◇
    Φ rc != 0 ═╗
        → -1 ◇
    rc ─ c448_pt_decode ○ &pr ─ sig ◇
    Φ rc != 0 ═╗
        → -1 ◇
    shake256_init ○ &st ◇
    c448_dom4 ○ &st ─ ctx ─ ctxlen ◇
    shake256_absorb ○ &st ─ sig ─ 57 ◇
    shake256_absorb ○ &st ─ pk ─ 57 ◇
    shake256_absorb ○ &st ─ msg ─ mlen ◇
    shake256_finalize ○ &st ◇
    shake256_squeeze ○ &st ─ &hr[0] ─ 114 ◇
    c448_sc_from114 ○ &ks[0] ─ &hr[0] ◇
    c448_fe_neg ○ &pa ─ △ X[0] ─ &pa ─ △ X[0] ◇
    c448_pt_smul ○ &p1 ─ &pa ─ &ks[0] ◇
    c448_pt_base ○ &gb ◇
    c448_pt_smul ○ &pa ─ &gb ─ &sig[57] ◇
    c448_pt_add ○ &p1 ─ &p1 ─ &pa ◇
    c448_pt_encode ○ &rb[0] ─ &p1 ◇
    ⁿ i < 57 ═╗
        diff ─ diff | (rb[i] ^ sig[i]) ◇
        i ─ i + 1 ◇
    Φ diff != 0 ═╗
        → -1 ◇
    → 0 ◇
'''

HEADER = r'''/* ══════════════════════════════════════════════════════════════════════════ */
/* MODULE GROUP: CURVE448 — X448 (RFC 7748) + Ed448 (RFC 8032 §5.2)            */
/* GENERATED by tests/curve448_gen.py — edit the generator, not this file.     */
/* DEPENDS ON primitives.uagl (SHAKE256: shake256_init/absorb/finalize/squeeze, */
/*  struct Shake256State); concatenate primitives.uagl first.                   */
/* Field p = 2^448 - 2^224 - 1 in 16 x 28-bit limbs held in U64 (no 128-bit     */
/*  type exists): 28x28-bit products < 2^56, see c448_fe_mul for the bounds.    */
/* Exports:                                                                    */
/*  x448(out[56], scalar[56], u[56])        x448_base(out[56], scalar[56])     */
/*  ed448_publickey(sk[57], pk[57])                                            */
/*  ed448_sign(sig[114], msg, mlen U64, ctx, ctxlen U64, sk[57]) -> 0 / -1    */
/*  ed448_verify(sig[114], msg, mlen U64, ctx, ctxlen U64, pk[57]) -> 0 / -1  */
/* Internal names are prefixed c448_.  Constant time: ladders over all 448     */
/*  bits with cswap masks, no secret-dependent branches or table indices.     */
/* X448 returns the all-zero string for low-order u; the caller must reject.  */
/* ══════════════════════════════════════════════════════════════════════════ */

╔═ CURVE448 ═╗
'''


def main():
    out_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), '..', 'src', 'curve448.uagl')
    o = HEADER.rstrip('\n').split('\n') + [""]
    o.append("/* p, 2^448 - 4L (= 4c), L, 2L, 4L, base point (x, y) as 28-bit limbs */")
    o += arr_global("C448_P", limbs(P, 16))
    o += arr_global("C448_C4", limbs(C4, 9))
    o += arr_global("C448_L1", limbs(L, 17))
    o += arr_global("C448_L2", limbs(2 * L, 17))
    o += arr_global("C448_L4", limbs(4 * L, 17))
    o += arr_global("C448_GX", limbs(GX, 16))
    o += arr_global("C448_GY", limbs(GY, 16))
    o.append("")
    for part in (gen_mul(), gen_sqr(), gen_addsub(), gen_bytes()):
        o += part + [""]
    for sect in (FIELD_MISC, X448, SCALAR, POINT, EDDSA):
        chunks = sect.strip('\n').split('\n\n')
        for ch in chunks:
            if ch.lstrip().startswith('□'):
                o += ch.strip('\n').split('\n')
            else:
                o += blocks(ch)
            o.append("")
    o.append("╚═══ 1 ═══╝")
    with open(out_path, 'w', encoding='utf-8') as f:
        f.write('\n'.join(o) + '\n')
    print(f"wrote {out_path}: {len(o)} lines")


if __name__ == '__main__':
    main()
