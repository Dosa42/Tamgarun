# Constant-Time Audit — UAGL Crypto Pipeline (TAMGARUN)

> **EXECUTION-ENVIRONMENT POLICY (2026-12-02, normative for this file).**
> Constant-time and side-channel status is established **only** by measurement on bare-metal ARM silicon.
> Emulated, virtualized or binary-translated execution is **rejected**: it is not evidence, it is not cited, and no
> verdict in this audit rests on it. Every earlier result of that kind has been withdrawn from this file.
> Reference silicon: Samsung SM-A530F, Exynos 7885 — 6 × Cortex-A53 (MIDR part 0xd03) + 2 × Cortex-A73 (part 0xd09),
> ARMv8.0-A (no FEAT_DIT), running the owner's own OS; cycle source PMCCNTR_EL0. Measurements are produced by
> **EEC-CT** (separate project, separate repository); this ledger only links its sealed capsules.
>
> **Status:** entries with a linked EEC-CT capsule are SILICON-MEASURED at the stated N (§S2, §S3); every other entry is
> SOURCE-CLASSIFIED, SILICON-UNMEASURED. 2026-12-03: an EEC-CT sweep of the UAGL-only build (build_all.o 828929f7;
> witness mc3 b901b6e3; cpu0 Cortex-A53 and cpu6 Cortex-A73) started 02:48:54 UTC; its capsules are pending and no
> entry changes status until they are linked here. The functional silicon run of the same day makes no timing claim.
> Source classification (reading the UAGL and the emitted AArch64) is necessary but not sufficient:
> data-dependent instruction latency exists on this SoC class (owner's preliminary per-instruction probe,
> 2026-12-01, flags candidate operand-dependent latency for `UDIV`, `MADD X` and `MUL X`), so a source-level "N/A"
> is not a constant-time claim.


**Date:** 2026-05-06 (initial); 2026-05-20 (drift-check refresh — all 38 entries verified against current `src/crypto/`).
**Scope:** Every UAGL crypto function in `src/crypto/` is reviewed for
secret-dependent branches, secret-dependent memory accesses, and
variable-time arithmetic. Each entry is classified FIXED, DEFERRED, or
N/A with the reason.

This is the Bernstein-action ledger called for in
`docs/COUNCIL_REVIEW_BAREMETAL.md` §3. It is updated whenever a
constant-time fix lands or a new function is added.

---

## 0. Threat model

We assume an attacker who can observe one of:
- Wall-clock timing of a single call (network adversary; Web-side attack).
- Wall-clock timing of MANY calls (statistical extraction; Lucky 13-style).
- L1 D-cache timing (co-resident process; Bernstein 2005-style cache-bank
  attack on AES-NI-less software AES).
- Branch predictor pollution (Spectre v1 / Spectre v2 — limited applicability
  on cortex-a53 due to in-order pipeline, but real on later cores).

We do NOT assume:
- Power-side-channel access (the user's threat model is software, not
  physical possession of the device during signing).
- DPA on the AES key (same reason).

---

## 1. Inventory + classification

### `src/crypto/aes256_gcm.uagl`

| # | Function | Concern | Status | Notes |
|---|---|---|---|---|
| 1 | `aes_xtime` | branch on `b & 0x80` | ✅ FIXED — branchless `((b<<1) ^ ((b>>7) * 0x1b))` from day 1. No branch. |
| 2 | `aes256_sub_bytes` | `AES_SBOX[byte]` table lookup, byte from secret state | ✅ **FIXED — Bug #65.** Replaced 16 SBOX lookups per call with `aes_sbox_bs ○ b` (Boyar-Peralta 113-gate circuit, 32 AND + 81 XOR). No table reads at runtime; gate sequence is data-independent. Verified: AES KAT (FIPS 197 §C.3) bit-exact `8ea2b7ca516745bfeafc49904b496089`, all 6 GCM cases (13/15/16 + decrypt + AAD-decrypt + GHASH) bit-exact via `verify/regress_gcm.sh`. Python ref `tests/refs/sbox_bs_ref.py` confirmed 256/256 bytes match `AES_SBOX[]`. |
| 3 | `aes256_shift_rows` | none — fixed byte shuffle | ✅ N/A |
| 4 | `aes256_mix_columns` | calls `aes_xtime` only — branchless | ✅ N/A |
| 5 | `aes256_encrypt_block` | 14-round driver, no secret-dep branches in driver itself | ✅ N/A (S-box concern is in #2) |
| 6 | `aes256_key_schedule` | `AES_SBOX` lookups (8 sites: 4 per RotWord round + 4 per SubWord-only round) | ✅ **FIXED — Bug #65 (same commit as #2).** All 8 SubWord callsites now invoke `aes_sbox_bs`. `AES_RCON` lookups remain (10-entry table indexed by public iteration counter `i/8 - 1` — non-secret, no leak). Verified by re-running AES KAT after key schedule executes — output bit-exact, so the bit-sliced key schedule produces the same expanded round keys as the table version. |
| 7 | `ghash_mul` | `if x_bit == 1` branch on running GHASH state bit; `if v_lsb == 1` branch on shift-out bit | ✅ **FIXED — Bug #64 (commit `0d80a44`, originally numbered #62 pre-merge).** Replaced both branches with `mask = 0 - bit; XOR with (operand & mask)`. Always sweeps full 16 bytes. Verified ghash_mul KAT 3/3 still bit-exact + GCM cases 13-16 + decrypt + AAD-decrypt all pass. |
| 8 | `aes256_gcm_encrypt` | calls AES + GHASH; `Φ b == 0xff` chain in inc32 (constant cipher counter, not secret) | ⚪ N/A — counter is plaintext-public; AES + GHASH concerns inherited from #2 + #7 |
| 9 | `aes256_gcm_encrypt_aad` | same | ⚪ N/A — same |
| 10 | `aes256_gcm_decrypt` | constant-time tag compare via OR-accumulator (no early-out on first mismatch) | ✅ FIXED — `diff |= a[i] ^ b[i]` over all 16 bytes, then ONE `Φ diff ╱ 0` at end. Final compare is on a value that aggregates the entire tag — constant time. |
| 11 | `aes256_gcm_decrypt_aad` | same | ✅ FIXED — same compare pattern |

### `src/crypto/dilithium_*.uagl`

| # | Function | Concern | Status |
|---|---|---|---|
| 12 | `crypto_sign_keypair` | rejection sampling in `poly_uniform`/`poly_uniform_eta` reads from SHAKE-derived bytes — public seed, not secret | ⚪ N/A — sampling is over the public ρ, not the secret key |
| 13 | `crypto_sign` | rejection-sampling LOOP for accept-vs-reject (FIPS 204 §6.2 step 5) | 🟡 INHERENT — the rejection-sampling loop is part of ML-DSA's design. Mean iteration count ≈ 4-5 per sign; the timing distribution leaks SOME information but is bounded. NIST's analysis (FIPS 204 §3.2) accepts this trade-off. Not fixable without protocol change. |
| 14 | `crypto_verify` | linear over public sig + public pk — no secret data | ⚪ N/A |
| 15 | `montgomery_reduce` / `reduce32` / `caddq` / `freeze` | branch-free integer arithmetic | ✅ N/A — all branchless (verified by reading the emitted .s) |
| 16 | `ntt`, `invntt_tomont` | iteration count fixed at 256, no secret-dep loop bound | ✅ N/A |
| 17 | `keccak_f1600` | round constants are public; iteration count fixed at 24 rounds | ✅ N/A |
| 18 | `shake256` / `shake128` | rate-pad, absorb, squeeze — no secret-dep branches | ✅ N/A |

### `src/crypto/chacha20.uagl`

| # | Function | Concern | Status |
|---|---|---|---|
| 19 | `chacha20_qr` (quarter-round) | ADD, XOR, ROL on 32-bit words only. No branch, no S-box, no table lookup. 4-step pattern (`a+=b; d^=a; d<<<=16` × 4 with different rotation amounts) identical regardless of input. | ⚪ N/A — CT by construction (RFC 8439 §2.1) |
| 20 | `chacha20_block` | 10 double-rounds (8 QRs each) over a fixed-size 16-word state. Outer loops have fixed iteration counts (8 key words, 16 state words, 10 rounds × 8 QRs = 80 QR calls). Initial-state build reads key/nonce by `load32_le` — public index into public buffer. | ⚪ N/A — fixed-iteration count, no secret-dep branches |
| 21 | `chacha20_xor` | Variable-length outer loop bound by `len` (public). Inner XOR loop runs ≤ 64 bytes per block, again on the public remainder. `Φ n > 64` clamp is on the public byte counter, not on plaintext/key. Counter is incremented unconditionally. | ⚪ N/A — branches only on public lengths |

### `src/crypto/poly1305.uagl`

| # | Function | Concern | Status |
|---|---|---|---|
| 22 | `poly1305_init` | Clamps `r` via 64-bit AND-mask (no branch). Splits `r` into 5 × 26-bit limbs by fixed bit-shifts. Precomputes `r5[i] = 5*r[i+1]` via fixed multiplies. s-word copy + acc zero-fill are fixed-iteration loops. | ⚪ N/A — branchless |
| 23 | `poly1305_block` | Reads block as 2 × U64 LE (fixed-iter loop), splits into 5 limbs by bit-shifts, schoolbook multiply with 2^130≡5 fold (fixed shape — 25 products + 5 d-sums), carry propagation is unconditional (no branches on limb values). `hibit` parameter controls 2^128 marker bit but is **public** (set by caller based on block kind, not on message bytes). | ⚪ N/A — branchless |
| 24 | `poly1305_finalize` | Final carry pass + reference-style "compute g = h+(-p) and constant-time select" via `mask = 0 - g4_carry_bit; h_i = (g_i & mask) | (h_i & ~mask)`. Repack limbs → 4×U32, add `s`, write LE bytes. Per RFC 8439 §2.5 the conditional subtraction must be CT — verified by reading the source. | ✅ N/A — explicit mask-AND CT |
| 25 | `poly1305_mac` (one-shot) | Outer loop runs `(msglen / 16)` full blocks (public). Trailing partial block uses a 16-byte zero-padded scratch + the `marker` byte, fed through `poly1305_block` with `hibit=0`. All control flow is on public `msglen` / `rem`. | ⚪ N/A — branches only on public lengths |

### `src/crypto/chacha20_poly1305.uagl`

| # | Function | Concern | Status |
|---|---|---|---|
| 26 | `chacha20_poly1305_encrypt` | Three-step composition: (a) `chacha20_block` to derive one-time key, (b) `chacha20_xor` to encrypt, (c) `poly1305` MAC over `aad || pad || ct || pad || lengths`. No secret-dep branches outside the building blocks (which are themselves CT — entries #19–25). | ⚪ N/A — composes CT primitives |
| 27 | `chacha20_poly1305_decrypt` | **Tag compare is constant-time** (lines 178–184): `diff |= expected[i] ^ tag[i]` accumulates over 16 bytes, then ONE `Φ diff ╱ 0` at end → return -1. No early-out on first mismatch. Same OR-accumulator pattern as `aes256_gcm_decrypt` (#10). Plaintext write happens only AFTER the single CT branch decides tag-OK. | ✅ FIXED — OR-accumulator pattern, no early-out leak |

### `src/crypto/x25519.uagl`

| # | Function | Concern | Status |
|---|---|---|---|
| 28 | `fe_cswap` | RFC 7748 §5 CT primitive. `mask = 0 - swap` (0 or 0xFFF…F), then `t = (f[i]^g[i]) & mask; f[i] ^= t; g[i] ^= t` over all 16 limbs. No branch on `swap`. Identical instruction sequence regardless of bit value. | ✅ N/A — explicit mask-AND, the canonical CT swap |
| 29 | `fe_add` | Fixed 16-iter limb-wise add followed by `fe_carry` + `fe_reduce`. No input-dependent branches. | ⚪ N/A — branchless |
| 30 | `fe_sub` | Borrow-chain subtract over fixed 16 limbs; second pass adds `p` conditionally via `mask = 0 - borrow` AND-construct (no branch on the borrow flag). Inner `Φ i == 0` / `Φ i == 15` branches are on **public limb index**, not on secret data (per-iteration p-limb constant select, identical pattern across every call). | ⚪ N/A — only public-index branches; mask-based conditional add |
| 31 | `fe_carry` | Three sequential carry passes over fixed 16 limbs. Carry propagation is unconditional (`h[i] += c; c = h[i] >> 16; h[i] &= 0xffff`). 2^256≡38 wrap-back into limb 0 is a fixed multiply. | ⚪ N/A — branchless |
| 32 | `fe_reduce` | Bug #71 fix: full canonicalization via the `h + 19 overflow` trick. Branches only on `mask = 0 - overflow_bit` (constant-time select). Identical pattern to `fe_tobytes`' final reduction (entry #37). | ✅ N/A — mask-AND CT select |
| 33 | `fe_mul` | 16×16 schoolbook multiply (fixed 256 products) with 2^256≡38 fold-back. Inner `Φ k < 16` branch is on **public** `k = i + j` (loop counter sum), not on secret operand values. Each per-product accumulator add is unconditional. Followed by `fe_carry` + `fe_reduce`. | ⚪ N/A — only public-index branches |
| 34 | `fe_sqr` | Calls `fe_mul(h, f, f)`. Inherits #33's status. | ⚪ N/A |
| 35 | `fe_mul121665` | 16-iter scalar multiply by the fixed constant 121665, then `fe_carry` + `fe_reduce`. | ⚪ N/A — branchless |
| 36 | `fe_invert` | Fixed addition-chain for `z^(p-2)` (z^-1 mod p). The pattern of squarings + multiplies is hard-coded; iteration counts (5, 10, 20, 50, 100, 50, 5) are constant. No data-dependent branches. | ⚪ N/A — fixed addition-chain |
| 37 | `fe_tobytes` | Final canonicalization: two `fe_carry` calls, then the `h + 19 overflow` trick with `mask = 0 - g4_overflow_bit` (constant-time select), then 16-iter LE byte serialization. | ⚪ N/A — branchless / mask-AND select |
| 38 | `x25519` (Montgomery ladder) | **Fixed 255 iterations** (`t_idx` 254→0) regardless of scalar value. Secret bits affect only the cswap mask. `swap ^ k_t` and `fe_cswap` propagate the swap state branchlessly. Body's 18 field-ops run in identical order each iteration. RFC 7748 §5 mandates this CT shape and the source matches it. | ✅ N/A — RFC 7748 §5 CT mandate, fixed-iter ladder, cswap-only secret dependence |

The `x25519_debug_*` and `x25519_dump_state` symbols in the source are
test harnesses for Bug #71 isolation. They are not exported as part of
the public crypto surface and are not subject to CT requirements
(they're called only from `verify/` driver scripts on known test
vectors). They share the underlying `fe_*` primitives, which are
covered above.

---


### 1b. Source-level review (2026-12-01/02) — code facts, not measurements

- **#12 `crypto_sign_keypair` — owner text partly wrong.** Rejection sampling over public ρ is ExpandA only. Keygen
  also runs ExpandS: `poly_uniform_eta(ρ′, nonce)` → `rej_eta`, and ρ′ is **secret**. `rej_eta` branches per nibble
  (`Φ t0 < 15`, `Φ t1 < 15`) and stores at `a[ctr]`: the accept/reject pattern and consumed length depend on ρ′.
  Accepted coefficient values are reduced branch-free (`t − ((205·t) >> 10)·5`, no `UDIV`). This is the structure of
  FIPS 204 RejBoundedPoly; its silicon cost is a measurement target (S2).
- **#13 `crypto_sign` loop — made precise from source.** Secret-dependent control flow / addressing exists in:
  `poly_chknorm` / `polyvecl_chknorm` / `polyveck_chknorm` (early exit at the first out-of-bound coefficient),
  `poly_challenge` / SampleInBall (`c[i] = c[b]`, `c[b] = sign`: addresses depend on c̃ of rejected candidates),
  the per-check rejection branches and the iteration count. Hardening options (not implemented): full-scan chknorm,
  masked-swap SampleInBall.
- **Owner's #38 note:** the `x25519_debug_*` / `x25519_dump_state` helpers are present in `primitives.uagl` and are
  emitted `.global` (linkable).
- **`UDIV` inventory (static, emitted `.s`):** 15 sites, all divisors are constants and all dividends are public
  indices/lengths by source reading. On this SoC `UDIV` latency is operand-dependent, so each site stays a
  silicon measurement target (S3) even with public operands.
- **`MUL X` / `MADD X` on secret limbs:** field multiplication in X25519 (radix 2^16), X448/Ed448 (radix 2^28) and
  ML-DSA Montgomery arithmetic is emitted as 64-bit `MUL`/`MADD` on secret-derived operands. On this SoC these are
  candidate operand-dependent-latency instructions (owner probe). Highest-priority silicon target (S1).

### 1c. Source-level hardening applied (2026-12-01) — correctness/hygiene, not CT verdicts

| # | Function | Change |
|---|---|---|
| H1 | `decompose`, `make_hint` | secret branches removed: `ofs − (((4190208 − ofs) >> 31) & Q)`; `d = (0 − (a1_old ^ a1_new)) >> 63` |
| H2 | ML-DSA signing globals | s1, s2, t0, y, z, w, cs2, ct0, h, c, μ, ρ″, K‖rnd‖μ wiped before return (19 `__memset`) |
| H3 | `_sign_dbg_*` | six debug counters (which check rejected) cleared before return |
| H4 | AES-256-GCM entry points | round keys, H, keystream, E_K(J0), GHASH state wiped at every return |
| H5 | `ed25519_sign` | refuses a caller pk ≠ pk(sk) (key-recovery fix); `h`, `x` wiped |
| H6 | new modules | X448/Ed448: fixed-length Montgomery / cswap ladders, masked conditional subtracts; HKDF/HMAC_DRBG-SHA512 and SHA3-256: fixed-shape loops; seal/open: constant-time commitment compare — all **designed** branch-free, **unmeasured** |
| Open | `crypto_sign_keypair` stack | no wipe of ρ′, K, ξ copies in its frame (source fact) |

### S. Silicon measurement targets for EEC-CT (Exynos 7885; per core type A53 and A73, measured separately)

| ID | Target | Why |
|---|---|---|
| S1 | every 64-bit `MUL`/`MADD` on secret limbs (x25519/x448/ed448 field mul, ML-DSA/ML-KEM Montgomery/Barrett) | operand-dependent latency candidate on this SoC |
| S2 | `rej_eta`, `poly_uniform_eta`, ML-DSA signing loop (#12, #13) | inherent algorithmic variation: quantify per core |
| S3 | the 15 `UDIV` sites | operand-dependent latency even with public operands: confirm public-only |
| S4 | X448, Ed448 sign, HKDF/HMAC_DRBG-SHA512, AES-256-GCM, composite KEM combiner, seal/open | designed CT, unmeasured |
| S5 | ML-KEM-1024 (UAGL port, when it lands) | compare against libjade's verified CT design |
| S6 | cache footprint (flush+reload over the target's lines) for all of the above | secret-dependent addressing |

### S2. Silicon measurements - EEC-CT capsules (SM-A530F, PMCCNTR_EL0 at EL0; generated by tools/ct_audit_from_capsules.py)

Source: 130 sealed EEC-CT capsules, hash chain of 130 links verified, every capsule's sha256 equals its file name.
Verdicts are EEC-CT's: |t| >= 4.5 is LEAK DETECTED; otherwise "NO LEAK DETECTED at this N" (not a constant-time proof); fewer than 1000 samples per class is INSUFFICIENT SAMPLES. Stop decisions are the operator's and are logged with the run.

#### Pass A - one pinned core per core type, 60 s per run (schema 1; superseded)
| target | core type, cpus | samples class0 + class1 | invalid | max \|t\| (test) | median cycles fixed / random | verdict | capsule |
|---|---|---|---|---|---|---|---|
| control: clean xor-rotate | A53 cpu0 | 499,123 + 500,858 | 19 | 1.89 (crop p0.994) | 13,253 / 13,253 | NO LEAK DETECTED at this N | `00000-0f076e693277aa40` |
| control: clean xor-rotate | A73 cpu6 | 500,440 + 499,557 | 3 | 1.47 (crop p0.997) | 6,334 / 6,334 | NO LEAK DETECTED at this N | `00001-26cd99cfc2d310b4` |
| control: early-exit compare | A53 cpu0 | 499,524 + 500,476 | 0 | 26208.40 (crop p0.732) | 238 / 43 | LEAK DETECTED (strong) | `00002-001e02451887eac5` |
| control: early-exit compare | A73 cpu6 | 500,195 + 499,805 | 0 | 13313.59 (crop p0.767) | 171 / 61 | LEAK DETECTED (strong) | `00003-718ad1a3a30faa3b` |
| silicon: UDIV X operand latency | A53 cpu0 | 499,644 + 500,356 | 0 | 290.79 (crop p0.905) | 103 / 103 | LEAK DETECTED (strong) | `00004-75d714418185b599` |
| silicon: UDIV X operand latency | A73 cpu6 | 500,835 + 499,164 | 1 | 662.89 (crop p0.999) | 112 / 112 | LEAK DETECTED (strong) | `00005-b9ea8e6409abfccb` |
| silicon: MADD X operand latency | A53 cpu0 | 499,448 + 500,552 | 0 | 12830.92 (crop p0.956) | 294 / 358 | LEAK DETECTED (strong) | `00006-a53c39cf8208817c` |
| silicon: MADD X operand latency | A73 cpu6 | 500,094 + 499,906 | 0 | 109758.17 (crop p0.998) | 187 / 248 | LEAK DETECTED (strong) | `00007-21e3669b3568cafa` |
| control: secret-indexed table 4KiB | A53 cpu0 | 500,373 + 499,626 | 1 | 158.53 (crop p0.905) | 359 / 359 | LEAK DETECTED (strong) | `00008-6bca87695aaaf6dc` |
| control: secret-indexed table 4KiB | A73 cpu6 | 500,534 + 499,466 | 0 | 141.47 (crop p0.994) | 192 / 192 | LEAK DETECTED (strong) | `00009-46b34e411063415c` |
| port: ML-KEM-1024 dec (UAGL) | A53 cpu0 | 1,401 + 1,503 | 72 | 2.59 (crop p0.782) | 20,406,996 / 20,408,600 | NO LEAK DETECTED at this N | `00010-2bb3a6d44317527a` |
| port: ML-KEM-1024 dec (UAGL) | A73 cpu6 | 2,335 + 2,348 | 5 | 1.94 (crop p0.067) | 17,289,630 / 17,289,637 | NO LEAK DETECTED at this N | `00011-d650863356fe53be` |
| tamgarun: AES-256-GCM encrypt | A53 cpu0 | 5,814 + 5,967 | 75 | 1.68 (crop p0.973) | 5,118,668 / 5,118,673 | NO LEAK DETECTED at this N | `00012-52218d17df6c7730` |
| tamgarun: AES-256-GCM encrypt | A73 cpu6 | 11,338 + 11,600 | 6 | 1.96 (crop p0.293) | 3,531,837 / 3,531,830 | NO LEAK DETECTED at this N | `00013-3c482e950d13ff2b` |
| tamgarun: composite KEM decaps | A53 cpu0 | 644 + 688 | 76 | 1.90 (crop p0.188) | 43,383,781 / 43,381,548 | INSUFFICIENT SAMPLES | `00014-1123119448b21d7c` |
| tamgarun: composite KEM decaps | A73 cpu6 | 1,629 + 1,674 | 9 | 1.47 (second-order) | 24,442,289 / 24,442,337 | NO LEAK DETECTED at this N | `00015-589cdc8acfcd6b21` |
| tamgarun: tmgr_ct_diff | A53 cpu0 | 499,325 + 500,675 | 0 | 3.10 (second-order) | 1,091 / 1,091 | NO LEAK DETECTED at this N | `00016-803e8c146f465d64` |
| tamgarun: tmgr_ct_diff | A73 cpu6 | 499,968 + 500,030 | 2 | 0.92 (first-order) | 731 / 731 | NO LEAK DETECTED at this N | `00017-ea35db9e2bd83b44` |
| tamgarun: Ed448 sign | A53 cpu0 | 310 + 343 | 67 | 3.10 (crop p0.898) | 84,615,933 / 84,625,595 | INSUFFICIENT SAMPLES | `00018-cd2ceb6dcbdfc4ea` |
| tamgarun: Ed448 sign | A73 cpu6 | 827 + 897 | 4 | 2.25 (crop p0.732) | 46,986,169 / 46,987,079 | INSUFFICIENT SAMPLES | `00019-3ca1e304bb11150b` |
| tamgarun: HMAC-SHA512 | A53 cpu0 | 93,463 + 93,298 | 103 | 1.97 (first-order) | 322,070 / 322,070 | NO LEAK DETECTED at this N | `00020-2923d58b44415521` |
| tamgarun: HMAC-SHA512 | A73 cpu6 | 185,660 + 184,850 | 18 | 1.88 (crop p0.565) | 216,713 / 216,713 | NO LEAK DETECTED at this N | `00021-87628c94ce067412` |
| tamgarun: ML-KEM-1024 dec (slot) | A53 cpu0 | 34,434 + 34,530 | 92 | 3.24 (crop p0.823) | 822,974 / 822,966 | NO LEAK DETECTED at this N | `00022-20ae4629cd7c48ba` |
| tamgarun: ML-KEM-1024 dec (slot) | A73 cpu6 | 67,828 + 67,563 | 17 | 1.35 (crop p0.989) | 552,450 / 552,452 | NO LEAK DETECTED at this N | `00023-862a1d4a415e4041` |
| tamgarun: X448 scalar mult | A53 cpu0 | 1,341 + 1,427 | 160 | 2.26 (crop p0.426) | 20,725,127 / 20,724,422 | NO LEAK DETECTED at this N | `00024-e783588cc606b79a` |
| tamgarun: X448 scalar mult | A73 cpu6 | 3,489 + 3,542 | 9 | 2.06 (second-order) | 11,512,167 / 11,512,154 | NO LEAK DETECTED at this N | `00025-dc4540835bd14e60` |

#### Pass B - all cores, unbounded, perf-seqlock-change samples discarded (schema 2; superseded: duration-dependent discarding)
| target | core type, cpus | samples class0 + class1 | invalid | max \|t\| (test) | median cycles fixed / random | verdict | capsule |
|---|---|---|---|---|---|---|---|
| control: clean xor-rotate | A53 cpu0,1,2,3,4,5 | 9,181,516 + 9,174,814 | 14,230 | 1.01 (crop p0.997) | 13,254 / 13,254 | NO LEAK DETECTED at this N | `00026-261f90d345784914` |
| control: clean xor-rotate | A73 cpu6,7 | 8,762,103 + 8,757,995 | 2,590 | 1.91 (crop p0.979) | 6,334 / 6,334 | NO LEAK DETECTED at this N | `00027-f55a692ec8cb6c37` |
| control: early-exit compare | A53 cpu0,1,2,3,4,5 | 53,771,697 + 53,771,520 | 1,359 | 262118.37 (crop p0.732) | 239 / 44 | LEAK DETECTED (strong) | `00028-135e32db28f57a02` |
| control: early-exit compare | A73 cpu6,7 | 30,942,396 + 30,947,902 | 262 | 99255.50 (crop p0.767) | 173 / 62 | LEAK DETECTED (strong) | `00029-12a6f79901a20450` |
| tamgarun: X448 scalar mult | A53 cpu0,1,2,3,4,5 | 0 + 0 | 0 | 0.00 () | 0 / 0 | INSUFFICIENT SAMPLES | `00030-b70987f8983cdea7` |
| tamgarun: X448 scalar mult | A73 cpu6,7 | 3,143 + 3,263 | 1,786 | 1.24 (crop p0.129) | 11,509,456 / 11,509,439 | NO LEAK DETECTED at this N | `00031-5cc03c61265699b0` |
| tamgarun: X448 scalar mult | A53 cpu0,1,2,3,4,5 | 228,595 + 228,813 | 318,039 | 2.90 (crop p0.188) | 20,787,054 / 20,787,265 | NO LEAK DETECTED at this N | `00032-fe52a38874497343` |
| tamgarun: X448 scalar mult | A73 cpu6,7 | 218,341 + 218,057 | 153,862 | 2.11 (crop p0.533) | 11,513,482 / 11,513,494 | NO LEAK DETECTED at this N | `00033-cb1a8b52803e5ee2` |
| tamgarun: Ed448 sign | A53 cpu0,1,2,3,4,5 | 1,878 + 1,725 | 7,834 | 1.14 (crop p0.997) | 84,796,196 / 84,794,712 | NO LEAK DETECTED at this N | `00034-54fc29191703812f` |
| tamgarun: Ed448 sign | A73 cpu6,7 | 1,958 + 1,994 | 5,311 | 2.05 (crop p0.918) | 47,028,223 / 47,027,598 | NO LEAK DETECTED at this N | `00035-9792398b8c46c97e` |
| tamgarun: Ed448 sign | A53 cpu0,1,2,3,4,5 | 780 + 824 | 4,310 | 1.85 (crop p0.918) | 84,798,940 / 84,792,285 | INSUFFICIENT SAMPLES | `00036-7c7010bbb16f8486` |
| tamgarun: Ed448 sign | A73 cpu6,7 | 1,445 + 1,392 | 2,080 | 1.74 (crop p0.188) | 47,004,898 / 47,004,786 | NO LEAK DETECTED at this N | `00037-d302a125e481c869` |

#### Pass C - all cores, unbounded, perf user-read protocol (PMCCNTR + offset), exact statistics, raw records pinned (cycles only)
| target | core type, cpus | samples class0 + class1 | invalid | max \|t\| (test) | median cycles fixed / random | verdict | capsule |
|---|---|---|---|---|---|---|---|
| control: clean xor-rotate | A53 cpu0,1,2,3,4,5 | 6,088,993 + 6,088,415 | 0 | 0.66 (crop p0.129) | 13,277 / 13,277 | NO LEAK DETECTED at this N | `00038-5d5166059ff4f516` |
| control: clean xor-rotate | A73 cpu6,7 | 4,985,668 + 4,988,092 | 0 | 2.44 (second-order) | 6,412 / 6,412 | NO LEAK DETECTED at this N | `00039-166053dc5a7bc994` |
| control: early-exit compare | A53 cpu0,1,2,3,4,5 | 56,063,510 + 56,048,106 | 0 | 275702.64 (crop p0.732) | 262 / 67 | LEAK DETECTED (strong) | `00040-710196479f19a21f` |
| control: early-exit compare | A73 cpu6,7 | 21,025,985 + 21,027,647 | 0 | 57191.10 (crop p0.782) | 190 / 81 | LEAK DETECTED (strong) | `00041-f65d6da152d7ac79` |
| tamgarun: Ed448 sign | A53 cpu0,1,2,3,4,5 | 27,038 + 27,342 | 0 | 2.24 (crop p0.188) | 84,847,226 / 84,846,652 | NO LEAK DETECTED at this N | `00042-d5293d9e23041b06` |
| tamgarun: Ed448 sign | A73 cpu6,7 | 20,512 + 20,844 | 0 | 2.57 (crop p0.129) | 47,052,955 / 47,053,569 | NO LEAK DETECTED at this N | `00043-fbde201b745b5ef1` |
| tamgarun: composite KEM decaps | A53 cpu0,1,2,3,4,5 | 28,241 + 28,327 | 0 | 1.21 (crop p0.384) | 43,593,127 / 43,592,741 | NO LEAK DETECTED at this N | `00044-34800f4438bd6167` |
| tamgarun: composite KEM decaps | A73 cpu6,7 | 20,784 + 21,086 | 0 | 1.93 (second-order) | 24,477,584 / 24,476,768 | NO LEAK DETECTED at this N | `00045-860e700b0e918a11` |
| port: ML-KEM-1024 dec (UAGL) | A53 cpu0,1,2,3,4,5 | 44,022 + 44,086 | 0 | 1.46 (crop p0.987) | 20,484,300 / 20,484,225 | NO LEAK DETECTED at this N | `00046-5e8ad57d4a104527` |
| port: ML-KEM-1024 dec (UAGL) | A73 cpu6,7 | 21,520 + 21,494 | 0 | 1.43 (crop p0.067) | 17,314,088 / 17,313,668 | NO LEAK DETECTED at this N | `00047-aa18ab6d05cbffb1` |
| tamgarun: ML-KEM-1024 dec (slot) | A53 cpu0,1,2,3,4,5 | 376,262 + 375,537 | 0 | 2.49 (crop p0.978) | 824,395 / 824,393 | NO LEAK DETECTED at this N | `00048-be230dfb394d85a1` |
| tamgarun: ML-KEM-1024 dec (slot) | A73 cpu6,7 | 232,156 + 231,632 | 0 | 2.50 (crop p0.067) | 551,497 / 551,494 | NO LEAK DETECTED at this N | `00049-16062803f1f5bc18` |
| tamgarun: AES-256-GCM encrypt | A53 cpu0,1,2,3,4,5 | 338,547 + 337,959 | 0 | 2.47 (crop p0.732) | 5,122,805 / 5,122,846 | NO LEAK DETECTED at this N | `00050-ac10e4203e42a64d` |
| tamgarun: AES-256-GCM encrypt | A73 cpu6,7 | 203,902 + 204,199 | 0 | 1.69 (crop p0.293) | 3,532,079 / 3,532,084 | NO LEAK DETECTED at this N | `00051-1a2b44089ec1b958` |
| tamgarun: HMAC-SHA512 | A53 cpu0,1,2,3,4,5 | 546,305 + 544,933 | 0 | 2.54 (crop p0.384) | 322,096 / 322,096 | NO LEAK DETECTED at this N | `00052-182e07b56be08d10` |
| tamgarun: HMAC-SHA512 | A73 cpu6,7 | 348,907 + 346,966 | 0 | 1.56 (crop p0.990) | 216,944 / 216,944 | NO LEAK DETECTED at this N | `00053-61629a2565f19ab8` |
| tamgarun: tmgr_ct_diff | A53 cpu0,1,2,3,4,5 | 33,400,340 + 33,393,132 | 0 | 3.21 (crop p0.984) | 1,113 / 1,113 | NO LEAK DETECTED at this N | `00054-18065ef68e847537` |
| tamgarun: tmgr_ct_diff | A73 cpu6,7 | 16,143,860 + 16,140,812 | 0 | 1.50 (second-order) | 726 / 726 | NO LEAK DETECTED at this N | `00055-f86023148bb1a2d4` |
| silicon: MADD X operand latency | A53 cpu0,1,2,3,4,5 | 69,089,162 + 69,085,302 | 0 | 132759.53 (crop p0.933) | 319 / 383 | LEAK DETECTED (strong) | `00056-ae057e3b7420ff66` |
| silicon: MADD X operand latency | A73 cpu6,7 | 25,930,521 + 25,937,127 | 0 | 296224.00 (crop p0.997) | 206 / 268 | LEAK DETECTED (strong) | `00057-166ab72637c4d64e` |
| silicon: UDIV X operand latency | A53 cpu0,1,2,3,4,5 | 83,073,166 + 83,060,594 | 0 | 2930.56 (crop p0.992) | 129 / 129 | LEAK DETECTED (strong) | `00058-87c3d8dd3017e084` |
| silicon: UDIV X operand latency | A73 cpu6,7 | 27,232,842 + 27,235,766 | 0 | 4875.35 (crop p0.978) | 122 / 137 | LEAK DETECTED (strong) | `00059-f0cec0075205fc45` |
| control: secret-indexed table 4KiB | A53 cpu0,1,2,3,4,5 | 47,082,075 + 47,084,965 | 0 | 1305.56 (crop p0.905) | 382 / 382 | LEAK DETECTED (strong) | `00060-4b5a842941eaff88` |
| control: secret-indexed table 4KiB | A73 cpu6,7 | 19,895,967 + 19,896,673 | 0 | 1023.95 (crop p0.984) | 205 / 205 | LEAK DETECTED (strong) | `00061-ad8703b0106e04ec` |
| tamgarun: ML-DSA-87 NTT | A53 cpu0,1,2,3,4,5 | 871,459 + 871,958 | 0 | 2.16 (crop p0.946) | 171,697 / 171,697 | NO LEAK DETECTED at this N | `00062-9945c49ab4b03123` |
| tamgarun: ML-DSA-87 NTT | A73 cpu6,7 | 466,579 + 466,318 | 0 | 7.89 (crop p0.994) | 136,228 / 136,228 | LEAK DETECTED | `00063-92bc1d6c5cd1439b` |
| tamgarun: ML-DSA-87 power2round | A53 cpu0,1,2,3,4,5 | 1,489,842 + 1,487,950 | 0 | 1.27 (crop p0.898) | 25,180 / 25,180 | NO LEAK DETECTED at this N | `00064-02af6a56c54505b3` |
| tamgarun: ML-DSA-87 power2round | A73 cpu6,7 | 796,848 + 796,496 | 0 | 4.92 (crop p0.713) | 20,201 / 20,201 | LEAK DETECTED | `00065-357848967d3ba507` |
| tamgarun: ML-DSA-87 decompose | A53 cpu0,1,2,3,4,5 | 1,186,417 + 1,185,167 | 0 | 1.96 (crop p0.982) | 40,796 / 40,796 | NO LEAK DETECTED at this N | `00066-bd11c2e0be72cd1e` |
| tamgarun: ML-DSA-87 decompose | A73 cpu6,7 | 587,615 + 587,937 | 0 | 9.34 (crop p0.999) | 37,682 / 37,682 | LEAK DETECTED | `00067-1d3324c0798a8e81` |
| tamgarun: ML-DSA-87 make_hint | A53 cpu0,1,2,3,4,5 | 1,136,347 + 1,134,573 | 0 | 1.93 (crop p0.999) | 86,672 / 86,672 | NO LEAK DETECTED at this N | `00068-f3ef16a12e0b6e13` |
| tamgarun: ML-DSA-87 make_hint | A73 cpu6,7 | 566,181 + 567,921 | 0 | 16.41 (crop p0.990) | 76,005 / 76,000 | LEAK DETECTED (strong) | `00069-6681ea3bd45efb15` |
| port: ML-KEM-1024 dec (UAGL v2) | A53 cpu0,1,2,3,4,5 | 75,743 + 76,233 | 0 | 3.19 (crop p0.500) | 20,505,147 / 20,504,903 | NO LEAK DETECTED at this N | `00070-864df343e7ca46ae` |
| port: ML-KEM-1024 dec (UAGL v2) | A73 cpu6,7 | 39,090 + 39,210 | 0 | 2.10 (crop p0.782) | 17,336,875 / 17,336,476 | NO LEAK DETECTED at this N | `00071-62ed0398ad59ff52` |
| tamgarun: ML-DSA-87 NTT | A53 cpu0,1,2,3,4,5 | 3,506,524 + 3,507,512 | 0 | 2.25 (crop p0.993) | 171,696 / 171,696 | NO LEAK DETECTED at this N | `00072-c4a2013efd4d5f5e` |
| tamgarun: ML-DSA-87 NTT | A73 cpu6,7 | 2,053,860 + 2,053,499 | 0 | 15.09 (crop p0.990) | 136,227 / 136,227 | LEAK DETECTED (strong) | `00073-d60bb3c217fa93e9` |
| tamgarun: ML-DSA-87 power2round | A53 cpu0,1,2,3,4,5 | 5,770,171 + 5,780,549 | 0 | 3.58 (crop p0.646) | 25,180 / 25,180 | NO LEAK DETECTED at this N | `00074-0532c3dac62cfbe9` |
| tamgarun: ML-DSA-87 power2round | A73 cpu6,7 | 2,411,279 + 2,413,809 | 0 | 8.41 (crop p0.999) | 20,201 / 20,201 | LEAK DETECTED | `00075-4d1be1593d7ba274` |
| tamgarun: ML-DSA-87 decompose | A53 cpu0,1,2,3,4,5 | 5,693,108 + 5,689,421 | 0 | 3.31 (crop p0.621) | 40,796 / 40,796 | NO LEAK DETECTED at this N | `00076-ba28b77a525aa5ff` |
| tamgarun: ML-DSA-87 decompose | A73 cpu6,7 | 2,234,789 + 2,233,947 | 0 | 12.62 (crop p0.999) | 37,684 / 37,684 | LEAK DETECTED (strong) | `00077-6c7ab488f75b00b8` |
| tamgarun: ML-DSA-87 make_hint | A53 cpu0,1,2,3,4,5 | 5,040,391 + 5,041,540 | 0 | 2.32 (crop p0.621) | 86,674 / 86,674 | NO LEAK DETECTED at this N | `00078-2d08f73c663642c8` |
| tamgarun: ML-DSA-87 make_hint | A73 cpu6,7 | 2,298,161 + 2,294,737 | 0 | 34.34 (crop p0.995) | 76,000 / 75,992 | LEAK DETECTED (strong) | `00079-bd35fbb9454a8d34` |
| tamgarun: ML-DSA-87 NTT (R) | A53 cpu0,1,2,3,4,5 | 3,833,526 + 3,829,727 | 0 | 2.12 (crop p0.067) | 172,675 / 172,675 | NO LEAK DETECTED at this N | `00080-bb03ab3f53789167` |
| tamgarun: ML-DSA-87 NTT (R) | A73 cpu6,7 | 2,064,735 + 2,067,199 | 0 | 18.42 (crop p0.990) | 136,818 / 136,818 | LEAK DETECTED (strong) | `00081-21b48160d205090c` |
| tamgarun: ML-DSA-87 NTT (S) | A53 cpu0,1,2,3,4,5 | 4,251,688 + 4,256,076 | 0 | 2.44 (crop p0.933) | 172,677 / 172,677 | NO LEAK DETECTED at this N | `00082-7b90d916b48c860a` |
| tamgarun: ML-DSA-87 NTT (S) | A73 cpu6,7 | 2,264,240 + 2,263,094 | 0 | 19.29 (crop p0.992) | 136,818 / 136,818 | LEAK DETECTED (strong) | `00083-9f16bb553b1b478b` |
| tamgarun: ML-DSA-87 power2round (R) | A53 cpu0,1,2,3,4,5 | 4,336,113 + 4,335,119 | 0 | 1.77 (crop p0.986) | 26,206 / 26,206 | NO LEAK DETECTED at this N | `00084-9b66231ac3f7207d` |
| tamgarun: ML-DSA-87 power2round (R) | A73 cpu6,7 | 2,298,355 + 2,297,357 | 0 | 57.10 (crop p0.692) | 20,717 / 20,717 | LEAK DETECTED (strong) | `00085-2dc978f6ea3dc563` |
| tamgarun: ML-DSA-87 decompose (R) | A53 cpu0,1,2,3,4,5 | 4,646,399 + 4,647,425 | 0 | 1.61 (crop p0.995) | 41,824 / 41,824 | NO LEAK DETECTED at this N | `00086-5acf45361e3c768b` |
| tamgarun: ML-DSA-87 decompose (R) | A73 cpu6,7 | 2,226,003 + 2,226,349 | 0 | 22.72 (crop p0.621) | 38,197 / 38,197 | LEAK DETECTED (strong) | `00087-0bce22de074dd2c8` |
| tamgarun: ML-DSA-87 make_hint (R) | A53 cpu0,1,2,3,4,5 | 4,511,977 + 4,511,681 | 0 | 1.46 (crop p0.242) | 88,726 / 88,726 | NO LEAK DETECTED at this N | `00088-0963168ed03c730e` |
| tamgarun: ML-DSA-87 make_hint (R) | A73 cpu6,7 | 2,235,097 + 2,236,311 | 0 | 32.79 (crop p0.991) | 77,035 / 77,031 | LEAK DETECTED (strong) | `00089-edb7f3d8df4a9f39` |

#### Pass D - record v3 (cycles + 12 PMU channels), witness before the window fix: A73 results superseded (A/A control leaked on the A73)
| target | core type, cpus | samples class0 + class1 | invalid | max \|t\| (test) | median cycles fixed / random | verdict | capsule |
|---|---|---|---|---|---|---|---|
| control: clean xor-rotate [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 5,584,183 + 5,585,609 | 0 | 1.24 (crop p0.384) | 13,768 / 13,768 | NO LEAK DETECTED in all 13 measured channels at this N | `00090-9c3fd58d6a0cce54` |
| control: clean xor-rotate [13 channels: none leak] | A73 cpu6,7 | 4,754,383 + 4,752,433 | 0 | 2.28 (crop p0.998) | 6,690 / 6,690 | NO LEAK DETECTED in all 13 measured channels at this N | `00091-6ad6add0f715a5c8` |
| control: early-exit compare [10 of 13 channels leak: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A53 cpu0,1,2,3,4,5 | 15,796,471 + 15,791,881 | 0 | 11966.14 (crop p0.750) | 796 / 600 | LEAK DETECTED in 10 of 13 measured channels: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00092-ab60fc370b634f83` |
| control: early-exit compare [11 of 13 channels leak: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A73 cpu6,7 | 9,829,229 + 9,827,475 | 0 | 11697.97 (crop p0.905) | 529 / 425 | LEAK DETECTED in 11 of 13 measured channels: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00093-4fa2795774b7d069` |
| silicon: MADD X operand latency [2 of 13 channels leak: cycles, bus_access] | A53 cpu0,1,2,3,4,5 | 17,838,278 + 17,837,882 | 0 | 10599.95 (crop p0.500) | 827 / 891 | LEAK DETECTED in 2 of 13 measured channels: cycles, bus_access | `00094-4a4430718c17d082` |
| silicon: MADD X operand latency [4 of 13 channels leak: cycles, l2d_cache, l2d_cache_refill, bus_access] | A73 cpu6,7 | 11,762,016 + 11,767,456 | 0 | 38100.92 (crop p0.846) | 535 / 599 | LEAK DETECTED in 4 of 13 measured channels: cycles, l2d_cache, l2d_cache_refill, bus_access | `00095-4596799f53a8f985` |
| silicon: UDIV X operand latency [1 of 13 channels leak: cycles] | A53 cpu0,1,2,3,4,5 | 18,268,005 + 18,268,315 | 0 | 467.87 (crop p0.129) | 659 / 661 | LEAK DETECTED in 1 of 13 measured channels: cycles | `00096-9a4ae3c066205999` |
| silicon: UDIV X operand latency [5 of 13 channels leak: cycles, l1d_cache, l2d_cache, l2d_cache_refill, bus_access] | A73 cpu6,7 | 12,256,864 + 12,249,504 | 0 | 2476.87 (crop p0.996) | 449 / 455 | LEAK DETECTED in 5 of 13 measured channels: cycles, l1d_cache, l2d_cache, l2d_cache_refill, bus_access | `00097-b8e55bbdaeda6407` |
| control: secret-indexed table 4KiB [8 of 13 channels leak: cycles, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A53 cpu0,1,2,3,4,5 | 13,909,896 + 13,914,232 | 0 | 682.61 (crop p0.823) | 914 / 964 | LEAK DETECTED in 8 of 13 measured channels: cycles, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00098-c3e237696d12a5a7` |
| control: secret-indexed table 4KiB [11 of 13 channels leak: cycles, inst_retired, branches, mem_access, l1d_cache, l1d_cache_refill, l1i_tlb_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A73 cpu6,7 | 9,835,299 + 9,835,741 | 0 | 1590.69 (crop p0.990) | 534 / 539 | LEAK DETECTED in 11 of 13 measured channels: cycles, inst_retired, branches, mem_access, l1d_cache, l1d_cache_refill, l1i_tlb_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00099-a5acd418b8ac3597` |
| control: secret-indexed table 128KiB [12 of 13 channels leak: cycles, inst_retired, branches, mem_access, l1d_cache, l1d_cache_refill, l1i_cache_refill, l1i_tlb_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A53 cpu0,1,2,3,4,5 | 9,306,076 + 9,306,148 | 0 | 6048.93 (crop p0.928) | 878 / 2,593 | LEAK DETECTED in 12 of 13 measured channels: cycles, inst_retired, branches, mem_access, l1d_cache, l1d_cache_refill, l1i_cache_refill, l1i_tlb_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00100-a3c6b1154c961c16` |
| control: secret-indexed table 128KiB [10 of 13 channels leak: cycles, inst_retired, branches, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A73 cpu6,7 | 8,302,458 + 8,306,822 | 0 | 9202.84 (crop p0.782) | 521 / 597 | LEAK DETECTED in 10 of 13 measured channels: cycles, inst_retired, branches, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00101-b7587eea167e11fa` |
| tamgarun: ML-DSA-87 NTT [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 3,678,106 + 3,678,189 | 0 | 1.91 (crop p0.991) | 172,224 / 172,224 | NO LEAK DETECTED in all 13 measured channels at this N | `00102-eeda2be8f18f255e` |
| tamgarun: ML-DSA-87 NTT [2 of 13 channels leak: l1d_cache_refill, bus_access] | A73 cpu6,7 | 2,091,766 + 2,088,796 | 0 | 2.35 (crop p0.898) | 136,442 / 136,442 | LEAK DETECTED in 2 of 13 measured channels: l1d_cache_refill, bus_access | `00103-ee688e15100a3dbf` |
| tamgarun: ML-DSA-87 NTT (R) [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 3,709,202 + 3,711,393 | 0 | 1.79 (crop p0.938) | 173,340 / 173,340 | NO LEAK DETECTED in all 13 measured channels at this N | `00104-b7cce704bc779f8c` |
| tamgarun: ML-DSA-87 NTT (R) [3 of 13 channels leak: l1d_cache_refill, l2d_cache_refill, bus_access] | A73 cpu6,7 | 2,130,744 + 2,130,090 | 0 | 3.51 (crop p0.384) | 137,093 / 137,093 | LEAK DETECTED in 3 of 13 measured channels: l1d_cache_refill, l2d_cache_refill, bus_access | `00105-191ae4b60dd22723` |
| control: ML-DSA-87 NTT A/A (input ignored) [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 3,960,676 + 3,959,065 | 0 | 1.73 (crop p0.811) | 173,306 / 173,306 | NO LEAK DETECTED in all 13 measured channels at this N | `00106-213832085395a93b` |
| control: ML-DSA-87 NTT A/A (input ignored) [3 of 13 channels leak: l1d_cache_refill, l2d_cache_refill, bus_access] | A73 cpu6,7 | 2,067,581 + 2,071,367 | 0 | 2.92 (crop p0.984) | 137,281 / 137,281 | LEAK DETECTED in 3 of 13 measured channels: l1d_cache_refill, l2d_cache_refill, bus_access | `00107-081f03cf4bdd4373` |
| tamgarun: ML-DSA-87 NTT (S) [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 4,147,849 + 4,146,356 | 0 | 1.89 (crop p0.997) | 173,275 / 173,275 | NO LEAK DETECTED in all 13 measured channels at this N | `00108-43c7b00bfb8fae3c` |
| tamgarun: ML-DSA-87 NTT (S) [3 of 13 channels leak: l1d_cache_refill, l2d_cache_refill, bus_access] | A73 cpu6,7 | 2,139,631 + 2,139,147 | 0 | 1.37 (crop p0.923) | 137,105 / 137,105 | LEAK DETECTED in 3 of 13 measured channels: l1d_cache_refill, l2d_cache_refill, bus_access | `00109-310e0d572164b6d1` |
| tamgarun: ML-DSA-87 power2round [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 1,539,082 + 1,541,110 | 0 | 3.06 (crop p0.979) | 25,702 / 25,702 | NO LEAK DETECTED in all 13 measured channels at this N | `00110-38a2c98340af7eb4` |
| tamgarun: ML-DSA-87 power2round [4 of 13 channels leak: l1d_cache, l1d_cache_refill, l2d_cache_refill, bus_access] | A73 cpu6,7 | 809,594 + 808,326 | 0 | 2.59 (crop p0.883) | 20,537 / 20,537 | LEAK DETECTED in 4 of 13 measured channels: l1d_cache, l1d_cache_refill, l2d_cache_refill, bus_access | `00111-b0facd50ad7ea1ff` |
| control: ML-DSA-87 NTT A/A (input ignored) [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 3,860,990 + 3,860,311 | 0 | 2.39 (crop p0.500) | 173,311 / 173,311 | NO LEAK DETECTED in all 13 measured channels at this N | `00112-07095fbd3e0e6413` |
| control: ML-DSA-87 NTT A/A (input ignored) [2 of 13 channels leak: l1d_cache_refill, bus_access] | A73 cpu6,7 | 2,118,217 + 2,119,637 | 0 | 1.57 (crop p0.999) | 137,109 / 137,109 | LEAK DETECTED in 2 of 13 measured channels: l1d_cache_refill, bus_access | `00113-8f224d43f42936e6` |
| control: clean xor-rotate [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 5,058,376 + 5,054,648 | 0 | 2.08 (crop p0.883) | 13,758 / 13,758 | NO LEAK DETECTED in all 13 measured channels at this N | `00114-b2dc929464ca3695` |
| control: clean xor-rotate [13 channels: none leak] | A73 cpu6,7 | 4,508,751 + 4,506,545 | 0 | 1.74 (crop p0.995) | 6,695 / 6,695 | NO LEAK DETECTED in all 13 measured channels at this N | `00115-039f95aca7db7323` |
| control: early-exit compare [8 of 13 channels leak: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l2d_cache, bus_access] | A53 cpu0,1,2,3,4,5 | 27,082,054 + 27,077,306 | 0 | 14355.83 (crop p0.500) | 792 / 597 | LEAK DETECTED in 8 of 13 measured channels: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l2d_cache, bus_access | `00116-c0c3b2328776b907` |
| control: early-exit compare [11 of 13 channels leak: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A73 cpu6,7 | 16,826,415 + 16,828,369 | 0 | 31742.75 (crop p0.646) | 539 / 412 | LEAK DETECTED in 11 of 13 measured channels: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00117-09ac6083f1ec40fd` |

#### Pass E - record v3 (cycles + 12 PMU channels), witness b901b6e3+ with clean+invalidate of input lines and dsb/isb before each window; A/A control clean (current method)
| target | core type, cpus | samples class0 + class1 | invalid | max \|t\| (test) | median cycles fixed / random | verdict | capsule |
|---|---|---|---|---|---|---|---|
| control: ML-DSA-87 NTT A/A (input ignored) [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 3,806,781 + 3,804,199 | 0 | 2.55 (crop p0.949) | 173,263 / 173,262 | NO LEAK DETECTED in all 13 measured channels at this N | `00118-0b5b970b12c7167f` |
| control: ML-DSA-87 NTT A/A (input ignored) [13 channels: none leak] | A73 cpu6,7 | 2,089,722 + 2,089,219 | 0 | 1.92 (crop p0.993) | 137,266 / 137,266 | NO LEAK DETECTED in all 13 measured channels at this N | `00119-fb5ac55989d169a1` |
| control: clean xor-rotate [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 4,782,959 + 4,781,201 | 0 | 2.97 (crop p0.067) | 13,904 / 13,904 | NO LEAK DETECTED in all 13 measured channels at this N | `00120-cc5ce233094e8282` |
| control: clean xor-rotate [13 channels: none leak] | A73 cpu6,7 | 3,627,886 + 3,630,226 | 0 | 2.11 (crop p0.866) | 6,902 / 6,902 | NO LEAK DETECTED in all 13 measured channels at this N | `00121-55dea6fcc8dd4982` |
| control: early-exit compare [10 of 13 channels leak: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_cache_refill, l1i_cache_refill, l2d_cache_refill, bus_access] | A53 cpu0,1,2,3,4,5 | 23,914,701 + 23,910,195 | 0 | 12006.22 (crop p0.875) | 970 / 773 | LEAK DETECTED in 10 of 13 measured channels: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_cache_refill, l1i_cache_refill, l2d_cache_refill, bus_access | `00122-0b0f70142e8f99ec` |
| control: early-exit compare [11 of 13 channels leak: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A73 cpu6,7 | 13,310,514 + 13,307,342 | 0 | 6745.69 (crop p0.797) | 728 / 607 | LEAK DETECTED in 11 of 13 measured channels: cycles, inst_retired, branches, br_mis_pred, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00123-dffe97e3828e4883` |
| silicon: MADD X operand latency [4 of 13 channels leak: cycles, l1i_cache_refill, l1i_tlb_refill, bus_access] | A53 cpu0,1,2,3,4,5 | 24,356,868 + 24,348,668 | 0 | 8402.44 (crop p0.621) | 961 / 1,025 | LEAK DETECTED in 4 of 13 measured channels: cycles, l1i_cache_refill, l1i_tlb_refill, bus_access | `00124-c9f803c8e0a1470a` |
| silicon: MADD X operand latency [4 of 13 channels leak: cycles, l2d_cache, l2d_cache_refill, bus_access] | A73 cpu6,7 | 14,133,799 + 14,130,649 | 0 | 5110.23 (crop p0.713) | 731 / 795 | LEAK DETECTED in 4 of 13 measured channels: cycles, l2d_cache, l2d_cache_refill, bus_access | `00125-3b4b5b24a0d6495e` |
| control: secret-indexed table 4KiB [9 of 13 channels leak: cycles, mem_access, l1d_cache, l1d_cache_refill, l1i_tlb_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A53 cpu0,1,2,3,4,5 | 22,561,103 + 22,548,145 | 0 | 735.13 (crop p0.999) | 1,239 / 1,265 | LEAK DETECTED in 9 of 13 measured channels: cycles, mem_access, l1d_cache, l1d_cache_refill, l1i_tlb_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00126-725b04eb091c7730` |
| control: secret-indexed table 4KiB [10 of 13 channels leak: cycles, inst_retired, branches, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access] | A73 cpu6,7 | 14,126,890 + 14,127,318 | 0 | 378.36 (crop p0.565) | 728 / 736 | LEAK DETECTED in 10 of 13 measured channels: cycles, inst_retired, branches, mem_access, l1d_cache, l1d_cache_refill, l1d_tlb_refill, l2d_cache, l2d_cache_refill, bus_access | `00127-490ec350d9309eb0` |
| tamgarun: ML-DSA-87 NTT [13 channels: none leak] | A53 cpu0,1,2,3,4,5 | 4,205,362 + 4,203,753 | 0 | 1.63 (crop p0.426) | 172,703 / 172,703 | NO LEAK DETECTED in all 13 measured channels at this N | `00128-6a6d1b93be6c0f9d` |
| tamgarun: ML-DSA-87 NTT [4 of 13 channels leak: cycles, l1d_cache_refill, l2d_cache_refill, bus_access] | A73 cpu6,7 | 2,225,330 + 2,228,849 | 0 | 8.81 (crop p0.981) | 137,286 / 137,289 | LEAK DETECTED in 4 of 13 measured channels: cycles, l1d_cache_refill, l2d_cache_refill, bus_access | `00129-3f3567fc65c8ec7d` |

### S2-notes. Operator notes on the measurements (facts, not interpretation)

- **Measurement-window fix (2026-12-02 19:24 UTC).** An A/A control (`tamgarun_mldsa_ntt_aa`: NTT on a constant polynomial, the input is never read) leaked on the Cortex-A73 only under the earlier witnesses: the input buffer's cache-line state differed between the fixed and the random class and the out-of-order A73 resolved it inside the window. With witness b901b6e3 (clean+invalidate of the input lines, `dsb sy; isb` before each window) the A/A control is clean in all 13 channels on both core types (capsules 00118/00119). Consequence: every A73-only result before b901b6e3 - the cycles-only ML-DSA rows in Pass C and the A73 rows of Pass D - is superseded and must be re-measured before it is reported. Pass E (current method) so far covers the A/A control and the calibration controls; the re-measurement of the TAMGARUN targets was stopped by the owner at 19:36 UTC and is pending.
- **TAMGARUN scope change (2026-12-02 19:37 UTC).** By owner decision TAMGARUN is UAGL-only (owner primitives + UAGL ML-KEM port). Rows for X448, Ed448, the composite KEM decaps and the mlkem-native ML-KEM slot measure code that is no longer part of TAMGARUN; they stay as dated history.

- `00030` recorded 0 samples on the A53: that run used an agent buffer of 4096 records per core and was stopped before
  any A53 core filled it. The agent now flushes at least every ~0.5 s; the X448 run was restarted (open, operator-stopped).
- X448 on the A73 (`00031`): 1786 invalid of 8192 records. One call takes ~11.5 M cycles, longer than the 4 ms tick
  (HZ=250), so the perf seqlock changes during many calls and those samples are discarded, as designed.
- TAMGARUN targets in Pass A: Ed448 sign (both core types) and composite KEM decaps (A53) are INSUFFICIENT SAMPLES;
  all other TAMGARUN targets show no leak at their N, which for X448 / ML-KEM / AES-GCM / composite is 10^3–10^4 per class:
  **these are weak results**. Next target: unbounded all-core runs of each, reported with N.
- Instruction-level findings on this SoC (Pass A, controls `silicon: …`): **64-bit MADD latency depends on operand values
  on both cores** (64 dependent MADD: A53 294 vs 358 cycles, A73 187 vs 248); **UDIV X** shows a leak in the tails (medians
  equal); a **secret-indexed 4 KiB table** is visible on both cores. This confirms on silicon the owner's preliminary probe
  (2026-12-01) and makes `MUL/MADD` on secret 64-bit operands a review item for every UAGL routine, not only `UDIV`.

### S3. Entry status after S2
- Entries with a capsule in S2 move from SOURCE-CLASSIFIED, SILICON-UNMEASURED to **SILICON-MEASURED (N as listed)**.
  For the TAMGARUN targets that is: tmgr_ct_diff (~1M/class per core type, no leak), HMAC-SHA512 (A53 93k, A73 185k
  per class, no leak), ML-KEM-1024 dec via the stand-in slot (A53 34k, A73 68k, no leak), AES-256-GCM, X448,
  composite KEM decaps, Ed448 sign (low N, see notes).
- Every other entry stays SOURCE-CLASSIFIED, SILICON-UNMEASURED.

## 2. Empirical verification — dudect harness

The proper way to validate a constant-time claim is to MEASURE timings of
the function under two input classes that should be timing-indistinguishable,
then run Welch's t-test on the distributions. If |t| < 4.5 across many
samples, the function is empirically constant-time within measurement noise.

### Implemented (this session, 2026-05-06)

| File | Role |
|---|---|
| `verify/dudect_harness.py` | Generic dudect: `measure_timings`, `trim_outliers`, `welch_t`, `dudect()` |
| `verify/dudect_run_ghash.py` | Bug #64 demo: branchy vs branchless GHASH |
| `verify/dudect_run_sbox.py` | Bug #65 demo: table lookup vs bit-sliced AES S-box |
| `verify/dudect_run_all.sh` | Aggregate runner; non-zero exit on any LEAK verdict |

### Historical results (n=2000 per class, single run, Linux x86_64 native) — NOT evidence for this project: x86-64 is not the target silicon; kept only as history, superseded by §S2

```
Bug #64 (GHASH branch-on-secret):
  branchy   pre-fix  : |t| = 132.2  →  LEAK   (mean Δ = -154,193 ns between classes)
  branchless post-fix: |t| =   2.9  →  CT    (mean Δ =   -1,494 ns; within 4.5σ)

Bug #65 (AES S-box table-lookup vs bit-sliced):
  sbox_lookup        : |t| =   1.4  →  CT    (Python list dispatch is O(1))
  aes_sbox_bs        : |t| =   0.2  →  CT    (113-gate combinational circuit)
```

The 132σ → 3σ collapse for GHASH is the empirical signature of the Bug #64
fix. For AES S-box, both versions pass at the Python level — the Python
list lookup is O(1) at the interpreter level, so the harness can't see the
hardware-level cache leak. That leak is documented (#2 in §1), and the
bit-sliced replacement closes it by construction (no table reads).


Python's interpreter overhead dwarfs single-cycle hardware effects. For
nanosecond-resolution claims at the silicon level we would need:
- Native AArch64 host (Apple Silicon Linux, Raspberry Pi 4), OR
- Cycle-accurate counter via `MRS X9, CNTVCT_EL0` inside a custom test
  binary, OR
- Power-side-channel measurement (out of our threat model).

The Python harness CATCHES algorithmic branch-on-secret bugs (the
high-value class — Bug #64 was exactly this category and the harness
reproduces the leak detection at 132σ). It DOES NOT CATCH:
- Cache-line / TLB / branch-predictor leaks at the CPU level
- Lowering-introduced leaks (a CT Python algorithm that the assembler
  emits as `CMP + B.EQ` on the hardware would still leak)
- Power-domain leaks

So an algorithmic CT verdict is necessary but not sufficient for a
hardware CT claim. The harness sits as the first gate; Bug #64-class
errors don't pass it. Cycle-counter testing on real silicon is the next
gate; it is not in this commit and is acknowledged as unfilled.

---

## 3. The bit-sliced S-box (DONE — Bug #65)

Replaced the table lookup in `aes256_sub_bytes` and `aes256_key_schedule`
SubWord with a bit-sliced combinational circuit. Reference: Boyar-Peralta
2010 — 113 non-linear gates per byte (32 AND + 81 XOR/XNOR).

What landed:
1. **Same file** as the rest of AES — `src/crypto/aes256_gcm.uagl` `△ aes_sbox_bs`
   function (~280 lines: 131 locals + 8 bit-decompose + 113 gate ops + 1 pack/return).
   The "new file" plan was dropped to keep build pipeline simple — single
   `.uagl` → `.s` → `.o` chain unchanged.
2. **Pure boolean ops**: 32 AND + 81 XOR per call, no table reads, no branches
   on secret data, no shifts on secret data (only the input decompose uses
   shifts on the input byte itself — public input semantics).
3. **All 9 callsites updated**: `aes256_sub_bytes` loop body (×1 per byte = 16/block),
   `aes256_key_schedule` SubWord-with-RotWord (×4) + SubWord-only (×4).
4. **Reference**: `tests/refs/sbox_bs_ref.py` — Python equivalent of the same
   gate sequence; sweep over `AES_SBOX[0..255]` confirms `aes_sbox_bs(b) == AES_SBOX[b]`
   for every byte (256/256 PASS).
5. **Verification harness**: `verify/regress_gcm.sh` re-links every GCM test
   against the freshly compiled `aes256_gcm.o` and confirms bit-exact output:
   - AES-256 §C.3 KAT: `8ea2b7ca516745bfeafc49904b496089` ✅
   - GCM Test Case 13 (zero key/IV/PT): tag `530f8afbc74536b9a963b4f1c4cb738b` ✅
   - GCM Test Case 15 (full block): tag `b094dac5d93471bdec1a502270e3cc6c` ✅
   - GCM Test Case 16 (PT + AAD): tag `76fc6ece0f4e1768cddf8853bb2d551b` ✅
   - GCM decrypt round-trip: PT recovered all-zeros ✅
   - GCM AAD-decrypt: tag bit-exact ✅
   - GHASH primitive: A/B blocks bit-exact ✅
6. **Throughput cost**: ~136 boolean ops per byte vs 1 LDRB. ~100× slower per
   S-box than table lookup (worse than the original ~5-10× estimate — the
   gate count was correct but the per-gate ARM instruction overhead is higher
   than projected). For hybrid signer the AES path is not a bottleneck —
   Dilithium sign dominates by orders of magnitude, so this cost is invisible
   end-to-end. If AES throughput ever matters (e.g., bulk encryption), the
   8-byte-parallel bit-sliced variant (operate on 8 bytes' bits per register)
   amortizes the gate cost 8× and is worth implementing then. Not now.

`AES_SBOX` constant table is retained in `.rodata` only as documentation /
reference — no runtime code reads it after this fix.

---

## 4. What this audit explicitly does NOT claim

- It does NOT claim "constant-time everywhere." See §1 entries marked
  🟡 DEFERRED.
- It does NOT claim resistance to power side-channels. We are not
  modeling that threat.
- It does NOT claim cycle-accurate constant time on every AArch64
  microarchitecture. Some operations (e.g., conditional move on early
  cortex cores) have microarchitectural variation that only silicon
  measurement can establish.
- It does NOT replace a formal review by a cryptographic engineer with
  side-channel expertise. This audit is a developer-level review using
  documented patterns.

---

## 5. Status summary

| Concern class | Count | FIXED | DEFERRED | N/A |
|---|---|---|---|---|
| Branch on secret data | 10 | 9 (#7×2 GHASH — Bug #64; #10/#11 AES tag compare; #24 poly1305 final-select; #27 chacha20-poly1305 tag compare; #28 fe_cswap; #30 fe_sub borrow-add; #32 fe_reduce select; #37 fe_tobytes select) | 1 (#13 — ML-DSA rejection sampling, protocol-inherent) | 0 |
| Table lookup on secret index | 2 | **2 (#2, #6 — Bug #65 bit-sliced S-box)** | 0 | 0 |
| Variable-time arithmetic | 16 | 0 | 0 | 16 (#1, #15, #16, #17, #18, #19, #20, #21, #22, #23, #25, #33, #34, #35, #36 + #31 fe_carry) |

Entries #3, #4, #5, #8, #9, #12, #14, #26, #29, #38 are listed in §1 but
have no concern class (no secret data involved at all, or pure composition
of CT primitives). They are not summed in the table above.

After Bug #65 + D2: only one DEFERRED item remains in the entire crypto
inventory — the ML-DSA rejection-sampling loop in `crypto_sign` (#13),
which is a protocol-level property of FIPS 204 and not fixable without
a redesign of the signing scheme itself. Every other `🟡` from prior
versions of this audit has been closed. The 20 entries added in D2
(chacha20 + poly1305 + chacha20_poly1305 + x25519) are all FIXED or
N/A; no new DEFERRED items.

Status will refresh on each `.uagl` change in `src/crypto/`. The audit
now covers every primitive shipped in the canonical build target.

---

## 6. End

This is a living document. Update it (in the same commit as the change)
whenever any of the 38 inventory entries changes status or a new
function is added.
