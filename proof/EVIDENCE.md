# Evidence

## Environment

```
Clean check:    x86_64 Linux, 2 cores
Parallel check: Arch Linux, Ryzen 7 5800X, the same tool versions
EasyCrypt 98ea60218d9c854cc238eba8b9d93d408cfb640f
Why3 1.9.0, Z3 4.8.12, CVC5 1.1.2, OCaml 4.14.1
Jasmin eclib v2026.09.0 (7b15324a3168af0e26444a55f536c15f4080b3ea)
formosa-libjade c9d8d2900b3c9fde6b343d297aa939cad3fa618f
```

## Inputs

```
04f002262952ff8e6aa85f11be39d1dc4f8a117891b64237a405117bff288d3a  src/primitives.uagl
a80e0cca5373eea93f4b5c413824d25448661a9f765d7c648ec612a5e056184e  asm/primitives.s
5fdc0bc86779bdf79dc401239a172692b220b662fd9f62781cf2706526b798c6  primitives.o, the member of build/libtamgarun.a
```

### Objects

Every run on test vectors or on a phone names the object it was made with; the fault controls name the stage of the package. An object is
identified by the SHA-256 of its file. The records of the runs on the phones and on x86-64 are named by their SHA-256; they are not part of the repository.

| Object | Source | Results |
|---|---|---|
| `5fdc0bc86779…` | `src/primitives.uagl` in this repository | comparison of the assembly with the programs extracted from the source, 255 functions; constant-time check; three assemblers and LLVM; official test vectors in AArch64 emulation |
| `eb9bde0f6bec…` | the same source without the range check of s1 and s2 in the two signing cores and the erasing in `mldsa65_sign_mu`, SHA-256 `342f7794…f4c5` | EasyCrypt check in `logs/check-2026-12-28.txt`; comparison of the assembly with the 255 proved programs |
| `ccdf94651d10…` | library of stage 24, source SHA-256 `8d62c762…1891` | clean check in `logs/check.txt`; the 153 fault controls of stage 24; planted leaks; official test vectors on x86-64; Galaxy A8, 27 December 2026 |
| `7ed3d6a9d072…` | library `libprim0.so` of the owner's test application, version 2.2 | Galaxy S23 Ultra, 28 December 2026 |
| `828929f7…` | `primitives.uagl` and `mlkem1024.uagl` of TAMGARUN, the owner's earlier project | Galaxy A8, 3 December 2026 |

The machine code of `5fdc0bc86779…` was compared with the other objects function by function, relocations by the name of their target:

| Object | Same machine code | The others |
|---|---|---|
| `7ed3d6a9d072…` | 361 of 361 functions | |
| `eb9bde0f6bec…` | 359 of 361 functions | `_mldsa87_sign_core`, `mldsa65_sign_mu` |
| `ccdf94651d10…` | 251 of 255 functions for ML-KEM, ML-DSA, SHA-3, SHAKE and SHA-512 | `_mldsa87_sign_core`, `mldsa65_sign_mu`, `mldsa65_decompose`, `mldsa65_make_hint` |

So each of the 361 functions has run on the Galaxy S23 Ultra as the machine code of this repository. `mldsa65_decompose` and `mldsa65_make_hint` are
written since `ccdf94651d10…` as in ML-DSA-87, without a branch; X25519 has a field arithmetic with limbs of 26 and 25 bits, and
`ed25519_verify` refuses S ≥ L, a public key that is not canonical, and x = 0 with the sign bit set.

`_mldsa87_sign_core` and `mldsa65_sign_mu` refuse a private key with a coefficient of s1 or s2 outside [−η, η], and `mldsa65_sign_mu` erases its global
objects. `eb9bde0f6bec…` and `ccdf94651d10…` are without these statements, and the theorems of the two functions are about that code. `check.sh`
prints the statements.

## From the source to the library

`sh ../rebuild.sh` repeats every step and compares it with the files of the repository:

```
identical  object from the Rust assembler
identical  object from the Python assembler
identical  object from the C assembler
identical  asm/primitives.s
identical  .text from LLVM
identical  .data from LLVM
identical  .rodata from LLVM
object     5fdc0bc86779bdf79dc401239a172692b220b662fd9f62781cf2706526b798c6
library    build/libtamgarun.a
```

GNU assembler 2.42 and Ubuntu clang 18.1.3. Sizes: `.text` 193,560 bytes, `.data` 466,976, `.rodata` 5,192; the 2,529 relocations from
LLVM are the same. The C assembler writes 13 constants of `primitives.s` in signed notation; the machine code is the same.

For the object `ccdf94651d10…` the same steps were also run on a second machine with GNU `as` 2.47 and clang 23.1.3, and by the owner earlier
with GNU `as` 2.40, with the same result.

## Clean check

28 December 2026, the proofs in this repository, with the source of `eb9bde0f6bec…`. The 66 files that `mldsa65_decompose` and `mldsa65_make_hint` reach were compiled
with `easycrypt compile -no-eco`, each in a process of its own, 03:13 to 03:27 UTC:

```
checked 66 files: 66 PASS, 0 FAIL
```

The other 140 files hold the same code as in stage 24, and passed in a run of the same day, 02:09 to 02:31 UTC. The result of each of the 206
files is in `logs/check-2026-12-28.txt`.

The complete check with `check.sh` was made for stage 24. Its files were copied into an empty directory, without compiled files (`.eco`). The search paths in the two
`easycrypt.project` files lead only to directories of the package, so that nothing but EasyCrypt with its own library comes from outside. `sh check.sh` ended after 110 min 11 s:

```
checked 206 files: 206 PASS, 0 FAIL
admit in theories, spec, extracted, proofs: 0
axiom in theories, spec, extracted, proofs: 0
NttTreeT axioms: 10, realized in MlkemNtt_UAGL_Proof.ec: 10, in MldsaNtt_UAGL_Proof.ec: 10
```

The complete output is in `logs/check.txt`.
A parallel check of the same package on the second machine (8 jobs) gave the same result in 739 s.

The proofs in this repository have 43,354 lines and 2,441 lemmas and theorems: 13,607 and 825 for ML-KEM, SHA-3 and SHAKE with the shared
lemmas, 2,248 and 140 for SHA-512, 27,499 and 1,476 for ML-DSA.

## Growth by stage

Contents of the package at the end of each stage. "Files" counts all files that the check compiles, "time" is
the clean check on two cores.

| Stage | Added | Proof lines | Lemmas and theorems | Files | Time |
|---|---|---|---|---|---|
| 1 | Keccak-f[1600] | 650 | 41 | 17 | 2 min 26 s |
| 2 | Montgomery and Barrett reduction | 1,152 | 89 | 20 | 2 min 27 s |
| 3 | NTT | 1,865 | 136 | 47 | 5 min 47 s |
| 4 | inverse NTT | 2,577 | 169 | 48 | 13 min 44 s |
| 5 | products in the ring | 3,461 | 225 | 52 | 8 min 27 s |
| 6 | vectors | 4,182 | 279 | 56 | 9 min 11 s |
| 7 | encoding | 5,417 | 373 | 62 | 14 min 07 s |
| 8 | compression | 6,439 | 445 | 63 | 11 min 42 s |
| 9 | noise and rejection sampling | 7,649 | 512 | 81 | 15 min 43 s |
| 10, 11 | SHA-3, SHAKE, matrix generation | 9,467 | 620 | 83 | 18 min 15 s |
| 12, 13 | K-PKE, ML-KEM, exported API | 13,169 | 822 | 96 | 32 min 37 s |
| 14, 15, 16 | ML-DSA: arithmetic, NTT, polynomials, vectors | 16,921 | 1,052 | 114 | 36 min 33 s |
| 17 | ML-DSA: rounding and hints | 19,198 | 1,228 | 118 | 30 min 48 s |
| 18 | ML-DSA: bit packing | 21,875 | 1,431 | 141 | 38 min 46 s |
| 19 | ML-DSA: sampling | 24,923 | 1,592 | 148 | 47 min 32 s |
| 20 | ML-DSA: encoding of the keys | 27,226 | 1,695 | 153 | 48 min 41 s |
| 21 | ML-DSA: key generation | 29,336 | 1,784 | 161 | 61 min 56 s |
| 22 | ML-DSA: signing | 36,211 | 2,054 | 180 | 79 min 34 s |
| 23 | ML-DSA: verification | 39,564 | 2,192 | 189 | 78 min 08 s |
| 24 | ML-DSA-87: exported functions; SHA-512 | 43,353 | 2,441 | 206 | 110 min 11 s |

After stage 13, 14 unused lemmas were removed and long lines were wrapped. In stage 14 the lemmas on words, memory and
bit streams that ML-DSA uses as well moved from the ML-KEM files to `proofs/UAGL_Lib.ec`; no statement changed.
In stage 19 six more of them moved there, and `proofs/Sponge_UAGL_Proof.ec` no longer requires ML-KEM files, so that
ML-DSA can use it. In stage 20 `trunc_zext8` moved from there to `proofs/UAGL_Lib.ec`, in
stage 21 ten lemmas on copies and on addresses in a stack frame from the files of ML-KEM and SHA-3, in stage 23 six lemmas on
the comparison of byte strings from `proofs/MlkemVerify_UAGL_Proof.ec`, in stage 24 two lemmas on 8-byte loads and stores and the notation
`mbytes` from `proofs/Sponge_UAGL_Proof.ec`.

## Constant-time check

`python3 tools/uaglct.py ../src/primitives.uagl ../asm/primitives.s`

```
entry points 52, functions 249, program points 50187 of 50247
branch          0
address         0
divide          0
multiply       29  in decompose, invntt_tomont, mldsa65_decompose, mldsa65_invntt_tomont, mldsa65_montgomery_reduce, mldsa65_ntt, mldsa65_poly_chknorm, mldsa65_poly_pointwise_montgomery, mldsa65_reduce32, mlkem_barrett, mlkem_fqmul, mlkem_mont_reduce, mlkem_poly_compress, mlkem_poly_tomsg, montgomery_reduce, ntt, poly_chknorm, poly_pointwise_montgomery, reduce32, rej_eta
shift           0
declassified   10  in _mldsa87_sign_core, mldsa65_poly_chknorm, mldsa65_rej_eta, mldsa65_sign_mu, poly_chknorm, rej_eta
```

60 program points are not reached: 58 jumps that directly follow a return, and in the two copies of `poly_chknorm` the
return for a bound above (q − 1)/8, which no caller passes. `STATUS.md` lists the declassified
values; the check ends with an error if any branch, address, division or shift depends on a secret. In stage 24 it listed two branches, in
`mldsa65_decompose` and `mldsa65_make_hint` (`logs/check.txt`); both functions are now written without one.

36 leaks were planted one at a time in the source of `ccdf94651d10…`, 9 in ML-KEM, 9 in ML-DSA key generation, 10 in ML-DSA signing and 8 in the exported functions and SHA-512. The tool reported each of them.

| Function | Change | Reported as |
|---|---|---|
| `mlkem_verify` | loop bound `i < n` → `i < n - h` | branch |
| `mlkem_dec_internal` | `mlkem_cmov` replaced by a branch on `cnd` | branch |
| `mlkem_poly_compress` | sign correction by a branch on `t` | branch |
| `mlkem_indcpa_keypair` | matrix seeded with σ instead of ρ | branch |
| `mlkem_poly_reduce` | table lookup indexed by a coefficient | address |
| `mlkem_enc_internal` | `__memcpy` length taken from the message | address |
| `mlkem_barrett` | quotient by division | refused, `SDIV` is outside the modelled instructions |
| `mlkem_poly_compress` | rounding by division | divide |
| `mlkem_poly_frommsg` | shift amount taken from the message | shift |
| `caddq` | sign correction by a branch on `a` | branch |
| `crypto_sign_keypair` | matrix seeded with ρ′ instead of ρ | branch |
| `rej_eta` | a second comparison of an accepted half byte | branch |
| `pack_sk` | copies only the nonzero bytes of K | branch |
| `mldsa65_poly_power2round` | stores only nonzero coefficients | branch |
| `crypto_sign_keypair` | `__memcpy` length taken from ξ | address |
| `mldsa65_ntt` | table lookup indexed by a coefficient | address |
| `power2round` | shift amount taken from the coefficient | shift |
| `mldsa65_reduce32` | quotient by division | refused, `SDIV` is outside the modelled instructions |
| `_mldsa87_sign_core` | matrix seeded with K instead of ρ | branch |
| `decompose` | correction of the low part by a branch | branch |
| `poly_chknorm` | a branch on the sign of the coefficient | branch |
| `_mldsa87_sign_core` | `__memcpy` length taken from K | address |
| `_mldsa87_sign_core` | challenge sampled from w1 instead of c~ | branch, address |
| `polyz_unpack` | a branch on a coefficient of the mask y | branch |
| `_mldsa87_sign_core` | loop bound taken from s1 | branch |
| `mldsa65_poly_pointwise_montgomery` | a branch on a coefficient of ŝ1, ŝ2 or t̂0 | branch |
| `mldsa65_sign_mu` | loop bound taken from rnd | branch |
| `mldsa65_poly_sub` | shift amount taken from a coefficient of w | shift |
| `sha512_compress` | a branch on the working variable e | branch |
| `sha512_compress` | rotation amount taken from the working variable a | shift |
| `sha512_update` | loop bound taken from the message | branch |
| `_mldsa87_mu` | length of the last absorption taken from the message | branch |
| `crypto_sign` | array index taken from K | address |
| `mldsa87_sign_mu` | `__memcpy` length taken from rnd | address |
| `mldsa87_sign_ctx` | a branch on rnd | branch |
| `mldsa87_prehash_sign` | length of the header taken from s1 | branch |

## Structural check of the assembly, ML-KEM

`ufa_baremetal` is a rule checker for the output of the UAGL assembler, written by the owner before and
independently of this work. It is not part of the repository. Its verdicts on `primitives.s` for the 91 functions:

| Rule | Holds in |
|---|---|
| K01, balanced stack frame, aligned slots | 91 of 91 |
| K02, scratch registers saved and restored | 91 of 91 |
| K03, load and multiplication width | 91 of 91: 88 by the rule, 3 by theorem |
| K04, sign extension before a signed comparison | 91 of 91 |

The three functions are `mlkem_mont_reduce`, `mlkem_barrett` and `mlkem_fqmul` with four `MUL` instructions. Their operands are
64-bit values, and the 64-bit product is exact within the stated bounds: `mont_reduce_h`, `barrett_h`, `fqmul_h`.

## Rules K03 and K05 in four provers

The owner has proved the two emission rules of the UAGL assembler in Coq, HOL4, Isabelle and Lean. The theorems are
about the owner's model of the emitter in each prover. The entries are those of the certificates in the evidence capsules of 5 June 2026.

| Theorem | Statement |
|---|---|
| `K03_emission_correctness` | a multiplication with a 64-bit result and two operands of less than 64 bits is emitted as `SMULL` or `UMULL`, by signedness |
| `K03_no_truncation` | in that case `MUL` is never emitted |
| `K03_otherwise_is_mul` | in every other case `MUL` is emitted |
| `K05_expr_branchfree` | arithmetic, logic, shift, mask selection, load, store, move, multiplication, call and return are emitted without a conditional branch |
| `K05_no_synthesized_branch` | an emitted conditional branch comes from an `if`, a loop or a counted memory loop of the source |
| `K05_maskselect_branchfree` | mask selection, `a + ((a >> 31) & Q)`, is emitted without a conditional branch |

| Capsule | Prover | Theorems passed | Witness | Issued | SHA-256 of `certificate.md` |
|---|---|---|---|---|---|
| `EEC-2026-06-05-K03COQ-0001` | Coq | 3 of 3 | COMPLETE | 2026-06-05T13:45:55Z | `0bf4859fb98192be…` |
| `EEC-2026-06-05-K03HOL4-0001` | HOL4 | 3 of 3 | COMPLETE | 2026-06-05T13:49:42Z | `159a81d7d1d670d3…` |
| `EEC-2026-06-05-K03ISA-0001` | Isabelle | 3 of 3 | COMPLETE | 2026-06-05T13:48:34Z | `d49adfa50356e805…` |
| `EEC-2026-06-05-K03LEAN-0001` | Lean | 3 of 3 | COMPLETE | 2026-06-05T13:46:57Z | `9e0a98a7025946b7…` |
| `EEC-2026-06-05-K05COQ-0001` | Coq | 3 of 3 | COMPLETE | 2026-06-05T14:56:54Z | `23e82e98638fce1f…` |
| `EEC-2026-06-05-K05HOL4-0001` | HOL4 | 3 of 3 | COMPLETE | 2026-06-05T14:57:54Z | `7dae0277a876549c…` |
| `EEC-2026-06-05-K05ISA-0001` | Isabelle | 3 of 3 | COMPLETE | 2026-06-05T14:57:14Z | `961f657472701cfa…` |
| `EEC-2026-06-05-K05LEAN-0001` | Lean | 3 of 3 | COMPLETE | 2026-06-05T14:57:05Z | `3e7c89a497a39630…` |

## Fault controls, ML-KEM

These runs used the ML-KEM package of stage 13. The extracted programs have not changed since.

305 faults were injected one at a time. For a change to the source, the changed source was assembled, the
model was extracted again and the proof file was compiled. For rows that start with "assembly:", only the
`.s` file was changed. All 305 were rejected: 290 by a proof, 15 by the extractor. The last column names the first
statement that fails.

In addition, 31,139 single-instruction changes were applied to the assembly of the 91 functions: deletion,
duplication, and changes of immediate, register, mnemonic and operand order.

| Result | Changes |
|---|---|
| the comparison with the source fails | 28,658 |
| kind of a right shift changed (LSR, ASR): the model changes and a proof rejects it | 30 |
| accepted: a repeated or redundant instruction that leaves the same register values | 2,451 |

| Function | Change | Rejected by |
|---|---|---|
| `KECCAK_ROT` | 44 → 43 | `rot_eq`, Keccakf1600_UAGL_Proof.ec |
| `keccak_f1600` | θ: `C[(x + 4) % 5]` → `C[(x + 3) % 5]` | `uagl_keccak_f1600_h`, Keccakf1600_UAGL_Proof.ec |
| `mlkem_mont_reduce` | `62209` → `62210` | `mont_reduce_h`, MlkemReduce_UAGL_Proof.ec |
| `mlkem_mont_reduce` | assembly: `ASR` → `LSR` | `mont_reduce_h`, MlkemReduce_UAGL_Proof.ec |
| `mlkem_mont_reduce` | assembly: `ASR` line removed | extractor |
| `mlkem_poly_reduce` | `i < 256` → `i < 255` | `poly_reduce_h`, MlkemReduce_UAGL_Proof.ec |
| `mlkem_poly_tomont` | `1353` → `1354` | `poly_tomont_h`, MlkemReduce_UAGL_Proof.ec |
| `mlkem_zetas` | `1493` → `1494` | `zetas_list`, MlkemNtt_UAGL_Proof.ec |
| `mlkem_poly_ntt` | `a - t` → `a + t` | `poly_ntt_tree`, MlkemNtt_UAGL_Proof.ec |
| `mlkem_poly_ntt` | `len >> 1` → `len >> 2` | `poly_ntt_tree`, MlkemNtt_UAGL_Proof.ec |
| `mlkem_poly_ntt` | assembly: `LSR` → `ASR` | `poly_ntt_tree`, MlkemNtt_UAGL_Proof.ec |
| `mlkem_poly_invntt` | `1441` → `1440` | `poly_invntt_code`, MlkemInvNtt_UAGL_Proof.ec |
| `mlkem_poly_invntt` | `b - a` → `a - b` | `poly_invntt_code`, MlkemInvNtt_UAGL_Proof.ec |
| `mlkem_poly_invntt` | `mlkem_barrett ○ s` → `s` | `poly_invntt_code`, MlkemInvNtt_UAGL_Proof.ec |
| `mlkem_poly_invntt` | assembly: `LSL` → `LSR` | extractor |
| `mlkem_poly_sub` | `a[i] - b[i]` → `b[i] - a[i]` | `poly_sub_h`, MlkemBasemul_UAGL_Proof.ec |
| `mlkem_basemul` | `r1 ─ x + y` → `x - y` | `basemul_h`, MlkemBasemul_UAGL_Proof.ec |
| `mlkem_basemul` | `r1 ─ r1 + y` → `r1 + x` | `basemul_h`, MlkemBasemul_UAGL_Proof.ec |
| `mlkem_basemul` | assembly: `CBZ` → `CBNZ` | extractor |
| `mlkem_poly_basemul` | `0 - zeta` → `0 + zeta` | `poly_basemul_h`, MlkemBasemul_UAGL_Proof.ec |
| `mlkem_poly_basemul` | `64 + i` → `63 + i` | `poly_basemul_h`, MlkemBasemul_UAGL_Proof.ec |
| `mlkem_polyvec_ntt` | `256 * i` → `255 * i` | `polyvec_ntt_h`, MlkemPolyvec_UAGL_Proof.ec |
| `mlkem_polyvec_ntt` | assembly: `ADD …, LSL #2` → `LSL #3` | extractor |
| `mlkem_polyvec_add` | `256 * k` → `255 * k` | `polyvec_add_h`, MlkemPolyvec_UAGL_Proof.ec |
| `mlkem_polyvec_basemul_acc` | initial value `i ─ 1` → `i ─ 0` | `polyvec_basemul_acc_h`, MlkemPolyvec_UAGL_Proof.ec |
| `mlkem_polyvec_basemul_acc` | in the loop: `acc` 1 → 0 | `polyvec_basemul_acc_h`, MlkemPolyvec_UAGL_Proof.ec |
| `mlkem_polyvec_basemul_acc` | `pb ─ &b[po]` → `&a[po]` | `polyvec_basemul_acc_h`, MlkemPolyvec_UAGL_Proof.ec |
| `mlkem_polyvec_basemul_acc` | `mlkem_poly_reduce ○ r` removed | `polyvec_basemul_acc_h`, MlkemPolyvec_UAGL_Proof.ec |
| `mlkem_poly_tobytes` | `t0 - 3329` → `t0 - 3328` | `poly_tobytes_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_tobytes` | `t1 << 4` → `t1 << 3` | `poly_tobytes_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_tobytes` | `t1 >> 4` → `t0 >> 4` | `poly_tobytes_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_tobytes` | assembly: `ASR` → `LSR` | `poly_tobytes_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_tobytes` | assembly: `ADD` → `SUB` | extractor |
| `mlkem_poly_frombytes` | `4095` → `2047` | `poly_frombytes_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_frombytes` | `x2 << 4` → `x2 << 5` | `poly_frombytes_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_frombytes` | assembly: `LDRB` → `LDRSB` | extractor |
| `mlkem_poly_frombytes` | assembly: `STR W` → `STRH W` | extractor |
| `mlkem_poly_frommsg` | `1665` → `1664` | `poly_frommsg_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_frommsg` | `byte >> j` → `byte >> i` | `poly_frommsg_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_tomsg` | `1665` → `1661` | `poly_tomsg_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_tomsg` | `u << j` → `u << i` | `poly_tomsg_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_poly_tomsg` | `m & 3329` → `m & 3328` | `poly_tomsg_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_polyvec_tobytes` | `384 * i` → `383 * i` | `polyvec_tobytes_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_polyvec_tobytes` | `pb ─ pp` → `pp ─ pb` | extractor |
| `mlkem_polyvec_frombytes` | `256 * i` → `255 * i` | `polyvec_frombytes_h`, MlkemEncode_UAGL_Proof.ec |
| `mlkem_zetas` | assembly, table: `-758` → `-757` | extractor |
| `mlkem_poly_compress` | d = 4: `80635` → `80636` (changes 1 of 3329 values) | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | d = 5: `1664` → `1665` (changes 1 of 3329 values) | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | d = 10: `1290167` → `1290168` (changes 1 of 3329 values) | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | d = 11: `645084` → `645083` (changes 4 of 3329 values) | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | `d == 10` → `d == 9` | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | `(1 << d) - 1` → `(1 << d) - 2` | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | `m & 3329` → `m & 3328` | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | `u << nb` → `u << d` | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | `nb >= 8` → `nb >= 9` | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | `acc >> 8` → `acc >> 7` | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | `nb - 8` → `nb - 7` | `poly_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_compress` | assembly: `B.NE` → `B.GE` | extractor |
| `mlkem_poly_compress` | assembly: `B.LT` → `B.LE` | extractor |
| `mlkem_poly_compress` | assembly: `MOV X9, #1664` → `#1665` | extractor |
| `mlkem_poly_compress` | assembly: `SUB X9, X9, X10` → `SUB X9, X10, X9` | extractor |
| `mlkem_poly_compress` | assembly: `[X29, #72]` → `[X29, #64]` | extractor |
| `mlkem_poly_decompress` | `1 << (d - 1)` → `1 << (d - 2)` | `poly_decompress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_decompress` | `nb < d` → `nb < 8` | `poly_decompress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_decompress` | `byte << nb` → `byte << d` | `poly_decompress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_decompress` | `acc & dmask` → `acc & 255` | `poly_decompress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_poly_decompress` | `x * 3329` → `x * 3328` | `poly_decompress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_polyvec_compress` | `32 * du` → `31 * du` | `polyvec_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_polyvec_compress` | `pb ─ pp ─ du` → `pb ─ pp ─ k` | `polyvec_compress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_polyvec_decompress` | `256 * i` → `255 * i` | `polyvec_decompress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_polyvec_decompress` | `bs * i` → `bs * k` | `polyvec_decompress_h`, MlkemCompress_UAGL_Proof.ec |
| `mlkem_cbd` | η = 2: `b1 << 8` → `b1 << 9` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 2: `1431655765` → `1431655764` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 2: `t >> 1` → `t >> 2` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 2: `sh ─ 4 * j` → `2 * j` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 2: `& 3` → `& 1` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 2: `sh + 2` → `sh + 1` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 2: `x - y` → `y - x` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 2: `8 * i + j` → `4 * i + j` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 2: `i < 32` → `i < 31` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | `eta == 2` → `eta == 4` | `cbd2_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 3: `t >> 2` → `t >> 1` | `cbd3_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 3: `x - y` → `x + y` | `cbd3_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 3: `6 * j` → `3 * j` | `cbd3_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 3: `b2 << 16` → `b2 << 15` | `cbd3_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_cbd` | η = 3: `3 * i` → `4 * i` | `cbd3_h`, MlkemCbd_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `__memcpy` 32 → 31 bytes | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | transposed = 0: `ext[32] ─ j` → `i` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | transposed ≠ 0: `ext[32] ─ i` → `j` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `transposed == 0` → `transposed == 1` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `shake128_absorb` 34 → 33 bytes | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `&ext[0]` → `&ext[8]` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | in the loop: `shake128_init` removed | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `shake128_finalize` → `shake128_init` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `i * k + j` → `j * k + i` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | loop: `ctr < 256` → `ctr < 255` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `&blk[0]` → `&blk[1]` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `q < 168` → `q < 165` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `b1 & 15` → `b1 & 31` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `b1 >> 4` → `b1 >> 3` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `d1 < 3329` → `d1 < 3330` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `d1 < 3329` → `d1 < 3328` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `d2 < 3329` → `d2 < 3330` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | for d1: `ctr < 256` → `ctr < 257` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | for d2: `ctr < 256` → `ctr < 257` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `a[ix] ─ d1` → `d2` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `mlkem_gen_matrix` | `q + 3` → `q + 6` | `gen_matrix_spec`, MlkemSample_UAGL_Proof.ec |
| `keccak_state_init` | `i < 25` → `i < 24` | `state_init_h`, Sponge_UAGL_Proof.ec |
| `load64_le` | `i * 8` → `i * 4` | `load64_le_h`, Sponge_UAGL_Proof.ec |
| `load64_le` | `i < 8` → `i < 7` | `load64_le_h`, Sponge_UAGL_Proof.ec |
| `store64_le` | `i * 8` → `i * 4` | `store64_le_h`, Sponge_UAGL_Proof.ec |
| `store64_le` | `0xFF` → `0x7F` | `store64_le_h`, Sponge_UAGL_Proof.ec |
| `store64_le` | `i < 8` → `i < 7` | `store64_le_h`, Sponge_UAGL_Proof.ec |
| `keccak_absorb_block` | `rate / 8` → `rate / 16` | `absorb_block_h`, Sponge_UAGL_Proof.ec |
| `keccak_absorb_block` | `^` → `\|` | `absorb_block_h`, Sponge_UAGL_Proof.ec |
| `keccak_absorb_block` | `&block[i * 8]` → `&block[i * 4]` | `absorb_block_h`, Sponge_UAGL_Proof.ec |
| `keccak_absorb_block` | `keccak_f1600 ○ s` removed | `absorb_block_h`, Sponge_UAGL_Proof.ec |
| `keccak_squeeze_block` | `rate / 8` → `rate / 16` | `squeeze_block_h`, Sponge_UAGL_Proof.ec |
| `keccak_squeeze_block` | `&out[i * 8]` → `&out[i * 4]` | `squeeze_block_h`, Sponge_UAGL_Proof.ec |
| `keccak_squeeze_block` | `keccak_f1600 ○ s` removed | `squeeze_block_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_absorb` | `pos == 0` → `pos == 1` | `xof_absorb_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_absorb` | `i + rate <= len` → `<= len + 1` | `xof_absorb_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_absorb` | `&data[i]` → `&data[0]` | `xof_absorb_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_absorb` | `i + rate` → `i + 1` | `xof_absorb_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_absorb` | `data[i]` → `data[pos]` | `xof_absorb_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_absorb` | `pos + 1` → `pos + 2` | `xof_absorb_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_absorb` | `pos == rate` → `pos == len` | `xof_absorb_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_absorb` | `pos ─ 0` → `pos ─ 1` | `xof_absorb_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_absorb` | `→ pos` → `→ i` | `xof_absorb_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_finalize` | `0x1F` → `0x06` | `xof_finalize_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_finalize` | padding: `buf[pos] ─ 0` → `1` | `xof_finalize_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_finalize` | `buf_pos` after it: `pos + 1` → `pos + 2` | `xof_finalize_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_finalize` | `0x80` → `0x40` | `xof_finalize_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_finalize` | `rate - 1` → `rate - 2` | `xof_finalize_h`, Sponge_UAGL_Proof.ec |
| `keccak_xof_finalize` | `keccak_absorb_block` removed | `xof_finalize_h`, Sponge_UAGL_Proof.ec |
| `shake128_absorb` | rate 168 → 136 | `shake128_absorb_h`, Sponge_UAGL_Proof.ec |
| `shake128_finalize` | rate 168 → 136 | `shake128_finalize_h`, Sponge_UAGL_Proof.ec |
| `shake128_squeezeblock` | rate 168 → 136 | `shake128_squeezeblock_h`, Sponge_UAGL_Proof.ec |
| `shake128_init` | `buf_pos ─ 0` → `1` | `shake128_init_h`, Sponge_UAGL_Proof.ec |
| `shake256_absorb` | rate 136 → 168 | `shake256_absorb_h`, Sponge_UAGL_Proof.ec |
| `shake256_finalize` | rate 136 → 168 | `shake256_finalize_h`, Sponge_UAGL_Proof.ec |
| `shake256_init` | `buf_pos ─ 0` → `1` | `shake256_init_h`, Sponge_UAGL_Proof.ec |
| `shake256_finalize` | `squeeze_pos ─ 0` → `1` | `shake256_finalize_h`, Sponge_UAGL_Proof.ec |
| `shake256_squeeze` | `src_pos == 136` → `src_pos == 135` | `shake256_squeeze_h`, Sponge_UAGL_Proof.ec |
| `shake256_squeeze` | `keccak_squeeze_block` rate 136 → 128 | `shake256_squeeze_h`, Sponge_UAGL_Proof.ec |
| `shake256_squeeze` | `src_pos ─ 0` → `1` | `shake256_squeeze_h`, Sponge_UAGL_Proof.ec |
| `shake256_squeeze` | `src_pos == 0` → `src_pos == 1` | `shake256_squeeze_h`, Sponge_UAGL_Proof.ec |
| `shake256_squeeze` | `li < 17` → `li < 16` | `shake256_squeeze_h`, Sponge_UAGL_Proof.ec |
| `shake256_squeeze` | `buf[li * 8]` → `buf[li * 4]` | `shake256_squeeze_h`, Sponge_UAGL_Proof.ec |
| `shake256_squeeze` | `out[written]` → `out[src_pos]` | `shake256_squeeze_h`, Sponge_UAGL_Proof.ec |
| `shake256_squeeze` | `buf[src_pos]` → `buf[written]` | `shake256_squeeze_h`, Sponge_UAGL_Proof.ec |
| `shake256_squeeze` | `written < outlen` → `<=` | extractor |
| `shake256` | `shake256_finalize` removed | `shake256_h`, Sponge_UAGL_Proof.ec |
| `shake256` | `inlen` → `outlen` | `shake256_h`, Sponge_UAGL_Proof.ec |
| `shake256` | `shake256_absorb` twice | `shake256_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | `6` → `31` | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | `pos + 1` → `pos + 2` | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | padding: `buf[pos] ─ 0` → `1` | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | `128` → `64` | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | `rate - 1` → `rate - 2` | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | `keccak_absorb_block` removed | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | `outlen >> 3` → `outlen >> 4` | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | `&out[i * 8]` → `&out[i * 4]` | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | first `keccak_state_init` removed | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_core` | `keccak_xof_absorb` start position 0 → 1 | `sha3_core_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_256` | rate 136 → 72 | `sha3_256_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_256` | output 32 → 64 bytes | `sha3_256_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_512` | rate 72 → 136 | `sha3_512_h`, Sponge_UAGL_Proof.ec |
| `mlkem_sha3_512` | output 64 → 32 bytes | `sha3_512_h`, Sponge_UAGL_Proof.ec |
| `mlkem_shake256_2` | first absorption: `in1` → `in2` | `shake256_2_h`, Sponge_UAGL_Proof.ec |
| `mlkem_shake256_2` | second `shake256_absorb` removed | `shake256_2_h`, Sponge_UAGL_Proof.ec |
| `mlkem_shake256_2` | `len2` → `len1` | `shake256_2_h`, Sponge_UAGL_Proof.ec |
| `mlkem_shake256_2` | `shake256_finalize` removed | `shake256_2_h`, Sponge_UAGL_Proof.ec |
| `mlkem_getnoise` | `64 * eta` → `32 * eta` | `getnoise_h`, MlkemSample_UAGL_Proof.ec |
| `mlkem_getnoise` | `nb[0] ─ nonce` → `eta` | `getnoise_h`, MlkemSample_UAGL_Proof.ec |
| `mlkem_getnoise` | `seed` 32 → 31 bytes | `getnoise_h`, MlkemSample_UAGL_Proof.ec |
| `mlkem_getnoise` | `nb` 1 → 2 bytes | `getnoise_h`, MlkemSample_UAGL_Proof.ec |
| `mlkem_getnoise` | `&nb[0]` → `&nb[1]` | `getnoise_h`, MlkemSample_UAGL_Proof.ec |
| `mlkem_getnoise` | `mlkem_cbd` input `&buf[0]` → `&buf[64]` | `getnoise_h`, MlkemSample_UAGL_Proof.ec |
| `mlkem_getnoise` | `mlkem_cbd`: `eta` → `olen` | `getnoise_h`, MlkemSample_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `__memcpy ○ &inb[0] ─ d` 32 → 31 bytes | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `inb[32] ─ k` → `eta1` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `mlkem_sha3_512` input 33 → 32 bytes | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `prho ─ &buf[0]` → `&buf[32]` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `pnoise ─ &buf[32]` → `&buf[0]` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `mlkem_gen_matrix` transposed 0 → 1 | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `nonce ─ 0` → `1` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | for s: `eta1` → `k` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | in the loop over s: `nonce ─ nonce + 1` removed | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | in the loop over e: `256 * i` → `255 * i` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `&epv[po]` → `&skpv[po]` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `mlkem_polyvec_ntt ○ &skpv[0]` removed | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `mlkem_polyvec_ntt ○ &epv[0]` removed | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `k * po` → `i * po` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | in the product: `&skpv[0]` → `&epv[0]` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `mlkem_poly_tomont` removed | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | in the sum: `&epv[0]` → `&skpv[0]` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `mlkem_polyvec_reduce` removed | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | sk ← `&skpv[0]` → `&pkpv[0]` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | pk ← `&pkpv[0]` → `&skpv[0]` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | `384 * k` → `383 * k` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | copy of ρ: `prho` → `pnoise` | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_keypair` | copy of ρ 32 → 31 bytes | `keypair_kf`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `384 * k` → `256 * k` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `mlkem_gen_matrix` transposed 1 → 0 | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | for y: `eta1` → `two` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | for e₁: `two` → `eta1` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | in the loop over e₁: `nonce ─ nonce + 1` removed | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | for e₂: `nonce` → `i` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `mlkem_polyvec_ntt ○ &sp[0]` removed | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `k * po` → `i * po` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | product for u: `&sp[0]` → `&ep[0]` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | product for v: `&pkpv[0]` → `&bp[0]` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `mlkem_polyvec_invntt` removed | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `mlkem_poly_invntt` removed | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `&ep[0]` → `&sp[0]` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | sum v + e₂ removed | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | sum v + μ removed | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `mlkem_polyvec_reduce` removed | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `mlkem_poly_reduce` removed | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | for c₁: `du` → `dv` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | `32 * du * k` → `32 * dv * k` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_enc` | for c₂: `dv` → `du` | `encrypt_kf`, MlkemKpkeEnc_UAGL_Proof.ec |
| `mlkem_indcpa_dec` | for c₁: `du` → `dv` | `indcpa_dec_h`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_dec` | `32 * du * k` → `32 * dv * k` | `indcpa_dec_h`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_dec` | for c₂: `dv` → `du` | `indcpa_dec_h`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_dec` | `mlkem_polyvec_ntt` removed | `indcpa_dec_h`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_dec` | `&skpv[0]` → `&bp[0]` | `indcpa_dec_h`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_dec` | `mlkem_poly_invntt` removed | `indcpa_dec_h`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_dec` | `vp - tp` → `tp - vp` | `indcpa_dec_h`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_dec` | `mlkem_poly_reduce` removed | `indcpa_dec_h`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_indcpa_dec` | `&mp[0]` → `&vp[0]` | `indcpa_dec_h`, MlkemKpke_UAGL_Proof.ec |
| `mlkem_verify` | `h \| (x ^ y)` → `x ^ y` | `verify_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_verify` | `h \| (x ^ y)` → `h & (x ^ y)` | `verify_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_verify` | `>> 63` → `>> 62` | `verify_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_verify` | `0 - h` → `h` | `verify_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_verify` | `i ─ 0` → `1` | `verify_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_cmov` | `0 - cnd` → `cnd` | `cmov_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_cmov` | `~mask` → `mask` | `cmov_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_cmov` | `\|` → `&` | `cmov_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_cmov` | `x & mask` → `y & mask` | `cmov_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_cmov` | `src[i]` → `dst[i]` | `cmov_h`, MlkemVerify_UAGL_Proof.ec |
| `mlkem_check_pk` | `384 * k` → `383 * k` | `check_pk_h`, MlkemKem_UAGL_Proof.ec |
| `mlkem_check_pk` | `d != 0` → `d == 0` | `check_pk_h`, MlkemKem_UAGL_Proof.ec |
| `mlkem_check_pk` | `→ -1` → `→ 1` | `check_pk_h`, MlkemKem_UAGL_Proof.ec |
| `mlkem_check_pk` | comparison: `pk` → `&pkb[0]` | `check_pk_h`, MlkemKem_UAGL_Proof.ec |
| `mlkem_check_sk` | `vo + 32` → `vo + 64` | `check_sk_h`, MlkemKem_UAGL_Proof.ec |
| `mlkem_check_sk` | `vo + pklen` → `pklen` | `check_sk_h`, MlkemKem_UAGL_Proof.ec |
| `mlkem_check_sk` | `&sk[vo]` → `&sk[pklen]` | `check_sk_h`, MlkemKem_UAGL_Proof.ec |
| `mlkem_check_sk` | comparison 32 → 31 bytes | `check_sk_h`, MlkemKem_UAGL_Proof.ec |
| `mlkem_check_sk` | `d != 0` → `d == 0` | `check_sk_h`, MlkemKem_UAGL_Proof.ec |
| `mlkem_keypair_internal` | `vo + 32` → `vo + 0` | `keypair_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_keypair_internal` | copy of ek: `pk` → `sk` | `keypair_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_keypair_internal` | `vo + pklen` → `vo + vo` | `keypair_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_keypair_internal` | input of H: `pk` → `sk` | `keypair_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_keypair_internal` | `pq + 32` → `pq + 0` | `keypair_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_keypair_internal` | `&coins[32]` → `&coins[0]` | `keypair_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_keypair_internal` | copy of z 32 → 31 bytes | `keypair_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_keypair_internal` | `→ 0` → `→ 1` | `keypair_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | `32 * dv` → `31 * dv` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | `r != 0` → `r == 0` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | rejection branch: `__memset ○ ct` removed | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | rejection branch: `__memset ○ ss` removed | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | `→ -1` → `→ 0` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | `coins` → `pk` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | `&buf[32]` → `&buf[0]` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | input of G 64 → 32 bytes | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | `&kr[32]` → `&kr[0]` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | `&buf[0]` → `&kr[0]` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | `eta1` → `k` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | `du ─ dv` → `dv ─ du` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_enc_internal` | ss ← `&kr[0]` → `&kr[32]` | `enc_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `r != 0` → `r == 0` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | rejection branch: `__memset ○ ss` removed | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `→ -1` → `→ 0` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `32 * dv` → `31 * dv` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `vo + pklen` → `vo` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | copy of H(ek) removed | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | input of G 64 → 32 bytes | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `&sk[vo]` → `&sk[pklen]` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `&kr[32]` → `&kr[0]` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `&buf[0]` → `&kr[0]` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | comparison `ct` with `ct` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | comparison `ctlen` → 32 bytes | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `po + 32` → `po + 0` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | input of J: `ct` → `&ctc[0]` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | output of J 32 → 31 bytes | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `mlkem_cmov` 32 → 0 bytes | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `&kr[0]` → `&kr[32]` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `cnd` → `0` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `cnd` → `1` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `mlkem_dec_internal` | `→ 0` → `→ 1` | `dec_internal_spec`, MlkemKem_UAGL_Proof.ec |
| `jade_…_mlkem512_…_keypair_derand` | k: 2 → 3 | `jade_keypair_derand`, Mlkem512_UAGL_Proof.ec |
| `jade_…_mlkem512_…_keypair_derand` | η₁: 3 → 2 | `jade_keypair_derand`, Mlkem512_UAGL_Proof.ec |
| `jade_…_mlkem512_…_enc_derand` | d_u: 10 → 11 | `jade_enc_derand`, Mlkem512_UAGL_Proof.ec |
| `jade_…_mlkem512_…_dec` | d_v: 4 → 5 | `jade_dec`, Mlkem512_UAGL_Proof.ec |
| `mlkem512_enc_derand` | `ct ─ ss` → `ss ─ ct` | `mlkem_enc_derand`, Mlkem512_UAGL_Proof.ec |
| `jade_…_mlkem768_…_keypair_derand` | k: 3 → 2 | `jade_keypair_derand`, Mlkem768_UAGL_Proof.ec |
| `jade_…_mlkem768_…_enc_derand` | η₁: 2 → 3 | `jade_enc_derand`, Mlkem768_UAGL_Proof.ec |
| `jade_…_mlkem768_…_dec` | d_v: 4 → 5 | `jade_dec`, Mlkem768_UAGL_Proof.ec |
| `jade_…_mlkem768_…_check_pk` | k: 3 → 2 | `jade_check_pk`, Mlkem768_UAGL_Proof.ec |
| `jade_…_mlkem1024_…_keypair_derand` | η₁: 2 → 3 | `jade_keypair_derand`, Mlkem1024_UAGL_Proof.ec |
| `jade_…_mlkem1024_…_enc_derand` | d_u: 11 → 10 | `jade_enc_derand`, Mlkem1024_UAGL_Proof.ec |
| `jade_…_mlkem1024_…_dec` | d_v: 5 → 4 | `jade_dec`, Mlkem1024_UAGL_Proof.ec |
| `jade_…_mlkem1024_…_check_sk` | k: 4 → 3 | `jade_check_sk`, Mlkem1024_UAGL_Proof.ec |

## Fault controls, ML-DSA and SHA-512

749 faults, in the same way. All were rejected: 692 by a proof, 57 by the extractor.

In addition, 91,096 single-instruction changes were applied to the assembly of the 154 ML-DSA and the 10 SHA-512 functions.

| Result | Changes |
|---|---|
| the comparison with the source fails | 83,797 |
| kind of a right shift or of a product changed: the model changes and a proof rejects it | 151 |
| accepted: a repeated or redundant instruction that leaves the same register values | 7,148 |

| Function | Change | Rejected by |
|---|---|---|
| `montgomery_reduce` | low half taken with a shift by 31 | `mont_h`, MldsaReduce_UAGL_Proof.ec |
| `montgomery_reduce` | factor QINV → Q | `mont_h`, MldsaReduce_UAGL_Proof.ec |
| `montgomery_reduce` | second truncation with a shift by 33 | `mont_h`, MldsaReduce_UAGL_Proof.ec |
| `montgomery_reduce` | a − t·q → a + t·q | `mont_h`, MldsaReduce_UAGL_Proof.ec |
| `montgomery_reduce` | final shift 32 → 31 | `mont_h`, MldsaReduce_UAGL_Proof.ec |
| `reduce32` | rounding constant 2^22 → 2^22 − 1 | `reduce32_h`, MldsaReduce_UAGL_Proof.ec |
| `reduce32` | shift 23 → 22 | `reduce32_h`, MldsaReduce_UAGL_Proof.ec |
| `reduce32` | a − t·q → a + t·q | `reduce32_h`, MldsaReduce_UAGL_Proof.ec |
| `caddq` | sign taken with a shift by 30 | `caddq_h`, MldsaReduce_UAGL_Proof.ec |
| `caddq` | a + … → a − … | `caddq_h`, MldsaReduce_UAGL_Proof.ec |
| `freeze` | call of `caddq` omitted | `freeze_h`, MldsaReduce_UAGL_Proof.ec |
| `DILITHIUM_ZETAS` | entry 1: 25847 → 25848 | `zetas_list`, MldsaNtt_UAGL_Proof.ec |
| `DILITHIUM_ZETAS` | entry 201: sign changed | `zetas_list`, MldsaNtt_UAGL_Proof.ec |
| `ntt` | first length 128 → 64 | `ntt_tree_h`, MldsaNtt_UAGL_Proof.ec |
| `ntt` | table index starts at 1 | `ntt_tree_h`, MldsaNtt_UAGL_Proof.ec |
| `ntt` | last level omitted, `len > 1` | `ntt_tree_h`, MldsaNtt_UAGL_Proof.ec |
| `ntt` | `start < 256` → `start < 255` | `ntt_tree_h`, MldsaNtt_UAGL_Proof.ec |
| `ntt` | inner loop `j < start + 1` | `ntt_tree_h`, MldsaNtt_UAGL_Proof.ec |
| `ntt` | sum and difference exchanged | `ntt_tree_h`, MldsaNtt_UAGL_Proof.ec |
| `ntt` | a[j] − t → t − a[j] | `ntt_tree_h`, MldsaNtt_UAGL_Proof.ec |
| `ntt` | product with a[j] instead of a[j + len] | `ntt_tree_h`, MldsaNtt_UAGL_Proof.ec |
| `invntt_tomont` | final factor 41978 → 41979 | `invntt_code_h`, MldsaInvNtt_UAGL_Proof.ec |
| `invntt_tomont` | first length 1 → 2 | `invntt_code_h`, MldsaInvNtt_UAGL_Proof.ec |
| `invntt_tomont` | table index starts at 255 | `invntt_code_h`, MldsaInvNtt_UAGL_Proof.ec |
| `invntt_tomont` | last level omitted, `len < 128` | `invntt_code_h`, MldsaInvNtt_UAGL_Proof.ec |
| `invntt_tomont` | sign of the twiddle factor | `invntt_code_h`, MldsaInvNtt_UAGL_Proof.ec |
| `invntt_tomont` | t − u → u − t | `invntt_code_h`, MldsaInvNtt_UAGL_Proof.ec |
| `invntt_tomont` | t + u → t − u | `invntt_code_h`, MldsaInvNtt_UAGL_Proof.ec |
| `invntt_tomont` | last coefficient without the final product | `invntt_code_h`, MldsaInvNtt_UAGL_Proof.ec |
| `poly_zero` | 255 coefficients | `poly_zero_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_zero` | writes 1 | `poly_zero_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_copy` | copies c to itself | `poly_copy_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_add` | + → − | `poly_add_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_sub` | a − b → b − a | `poly_sub_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_shiftl` | shift D → ETA | `poly_shiftl_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_ntt` | calls `invntt_tomont` | `poly_ntt_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_ntt` | pointer to coefficient 1 | `poly_ntt_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_pointwise_montgomery` | a·b → a·a | `poly_pointwise_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_reduce` | calls `caddq` | `poly_reduce_h`, MldsaPoly_UAGL_Proof.ec |
| `poly_caddq` | calls `reduce32` | `poly_caddq_h`, MldsaPoly_UAGL_Proof.ec |
| `polyveck_add` | 7 polynomials | `vaddk_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyveck_add` | 9 polynomials | `vaddk_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyveck_add` | a + b → b + b | `vaddk_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyveck_sub` | calls `poly_add` | `vsubk_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyvecl_add` | 8 polynomials | `vaddl_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyveck_reduce` | calls `poly_caddq` | `vreducek_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyvecl_ntt` | 6 polynomials | `vnttl_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyveck_invntt_tomont` | calls `poly_ntt` | `vinvnttk_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyvecl_pointwise_acc_montgomery` | loop starts at 0: the first product is added twice | `vacc_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyvecl_pointwise_acc_montgomery` | first product with v[1] | `vacc_87`, MldsaPolyvec_UAGL_Proof.ec |
| `polyvecl_pointwise_acc_montgomery` | sum replaced by 2t | `vacc_87`, MldsaPolyvec_UAGL_Proof.ec |
| `montgomery_reduce` | assembly: `SMULL` → `UMULL` | `mont_h`, MldsaReduce_UAGL_Proof.ec |
| `reduce32` | assembly: `ASR` → `LSR` | `reduce32_h`, MldsaReduce_UAGL_Proof.ec |
| `caddq` | assembly: `LDRSW` → `LDR` | extractor |
| `DILITHIUM_Q` | assembly: value 8380417 → 8380418 | extractor |
| `invntt_tomont` | assembly: `NEG` → `MVN` | extractor |
| `polyveck_ntt` | assembly: element size 1024 → 512 | extractor |
| `mldsa65_montgomery_reduce` | factor QINV → Q | `montgomery_reduce_65`, MldsaReduce_UAGL_Proof.ec |
| `mldsa65_reduce32` | shift 23 → 22 | `reduce32_65`, MldsaReduce_UAGL_Proof.ec |
| `mldsa65_caddq` | sign taken with a shift by 30 | `caddq_65`, MldsaReduce_UAGL_Proof.ec |
| `mldsa65_ntt` | last level omitted, `len > 1` | `ntt_65`, MldsaNtt_UAGL_Proof.ec |
| `mldsa65_invntt_tomont` | t − u → u − t | `invntt_65`, MldsaInvNtt_UAGL_Proof.ec |
| `mldsa65_poly_add` | + → − | `poly_add_65`, MldsaPoly_UAGL_Proof.ec |
| `mldsa65_poly_pointwise_montgomery` | a·b → a·a | `poly_pointwise_65`, MldsaPoly_UAGL_Proof.ec |
| `mldsa65_polyveck_add` | l instead of k polynomials | `vaddk_65`, MldsaPolyvec_UAGL_Proof.ec |
| `mldsa65_polyvecl_ntt` | k instead of l polynomials | `vnttl_65`, MldsaPolyvec_UAGL_Proof.ec |
| `mldsa65_polyvecl_pointwise_acc_montgomery` | k instead of l products | `vacc_65`, MldsaPolyvec_UAGL_Proof.ec |
| `mldsa65_polyveck_invntt_tomont` | calls `poly_ntt` | `vinvnttk_65`, MldsaPolyvec_UAGL_Proof.ec |
| `power2round` | rounding constant 4095 → 4096 | `power2round_h`, MldsaRound_UAGL_Proof.ec |
| `power2round` | shift 13 → 12 | `power2round_h`, MldsaRound_UAGL_Proof.ec |
| `power2round` | a1 · 2^13 → a1 · 2^12 | `power2round_h`, MldsaRound_UAGL_Proof.ec |
| `power2round` | results exchanged | `power2round_h`, MldsaRound_UAGL_Proof.ec |
| `power2round` | a − … → a + … | `power2round_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | 127 → 126 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | 127 → 128 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | shift 7 → 8 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | factor 1025 → 1024 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | factor 1025 → 1026 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | the constants for γ2 = (q − 1)/88 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | shift 22 → 21 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | mask 15 → 31 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | without the mask | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | 2γ2 = 523776 → 523775 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | 2γ2 for γ2 = (q − 1)/88 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | limit 4190208 → 8118529 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | limit 4190208 → 261887 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | without the subtraction of q | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | − q → + q | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | mask from a shift by 63 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `decompose` | mask from a shift by 21 | `decompose_87_h`, MldsaRound_UAGL_Proof.ec |
| `make_hint` | second call with z instead of r + z | `make_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `make_hint` | r + z → r − z | `make_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `make_hint` | both results in one variable | `make_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `make_hint` | compares the low part of r | `make_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `make_hint` | `^` → `&` | `make_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `make_hint` | shift 63 → 62 | `make_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `make_hint` | 0 − d → d | `make_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `use_hint` | hint == 0 → hint == 1 | `use_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `use_hint` | a0 > 0 → a0 >= 0 | `use_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `use_hint` | a0 > 0 → a1 > 0 | `use_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `use_hint` | +1 and −1 exchanged | `use_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `use_hint` | a1 + 1 without the mask | `use_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `use_hint` | mask 15 → 7 for a1 − 1 | `use_hint_87_h`, MldsaRound_UAGL_Proof.ec |
| `poly_chknorm` | limit 1047552 → 1047551 | `poly_chknorm_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_chknorm` | 255 coefficients | `poly_chknorm_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_chknorm` | sign taken with a shift by 22 | `poly_chknorm_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_chknorm` | 2v → 3v | `poly_chknorm_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_chknorm` | t >= B → t > B | `poly_chknorm_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_chknorm` | compares v instead of \|v\| | `poly_chknorm_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_chknorm` | returns 0 inside the loop | `poly_chknorm_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_chknorm` | returns 1 after the loop | `poly_chknorm_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_decompose` | results stored in the wrong arrays | `poly_decompose_87_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_decompose` | &t0 and &t1 exchanged | `poly_decompose_87_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_decompose` | 255 coefficients | `poly_decompose_87_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_power2round` | calls `decompose` | `poly_power2round_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_power2round` | stores to coefficient 0 | `poly_power2round_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_make_hint` | arguments exchanged | `poly_make_hint_87_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_make_hint` | counts every coefficient | `poly_make_hint_87_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_make_hint` | returns the last hint | `poly_make_hint_87_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `poly_use_hint` | arguments exchanged | `poly_use_hint_87_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `polyveck_decompose` | 7 polynomials | `polyveck_decompose_87_h`, MldsaRoundVec_UAGL_Proof.ec |
| `polyveck_decompose` | outputs exchanged | `polyveck_decompose_87_h`, MldsaRoundVec_UAGL_Proof.ec |
| `polyvecl_chknorm` | 6 polynomials | `polyvecl_chk_87`, MldsaRoundVec_UAGL_Proof.ec |
| `polyvecl_chknorm` | 8 polynomials | `polyvecl_chk_87`, MldsaRoundVec_UAGL_Proof.ec |
| `polyveck_chknorm` | 7 polynomials | `polyveck_chk_87`, MldsaRoundVec_UAGL_Proof.ec |
| `polyveck_chknorm` | returns 0 inside the loop | `polyveck_chk_87`, MldsaRoundVec_UAGL_Proof.ec |
| `polyveck_chknorm` | condition r ╱ 0 → r == 0 | `polyveck_chk_87`, MldsaRoundVec_UAGL_Proof.ec |
| `polyveck_make_hint` | count of the last polynomial only | `polyveck_make_hint_87_h`, MldsaRoundVec_UAGL_Proof.ec |
| `polyveck_make_hint` | arguments exchanged | `polyveck_make_hint_87_h`, MldsaRoundVec_UAGL_Proof.ec |
| `polyveck_use_hint` | arguments exchanged | `polyveck_use_hint_87_h`, MldsaRoundVec_UAGL_Proof.ec |
| `mldsa65_decompose` | 127 → 126 | `decompose_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_decompose` | factor 1025 → 1024 | `decompose_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_decompose` | mask 15 → 7 | `decompose_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_decompose` | limit 4190208 → 8118529 | `decompose_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_decompose` | limit 4190208 → 261887 | `decompose_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_decompose` | − q → + q | `decompose_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_make_hint` | ╱ → == | `make_hint_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_make_hint` | second call with z instead of r + z | `make_hint_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_make_hint` | returns 0 in both cases | `make_hint_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_use_hint` | a0 > 0 → a0 >= 0 | `use_hint_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_use_hint` | hint == 0 → hint == 1 | `use_hint_65_h`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_poly_chknorm` | t >= B → t > B | `poly_chknorm_65`, MldsaRoundPoly_UAGL_Proof.ec |
| `mldsa65_poly_chknorm` | limit 1047552 → 1047551 | `poly_chknorm_65`, MldsaRoundPoly_UAGL_Proof.ec |
| `mldsa65_power2round` | rounding constant 4095 → 4096 | `power2round_65`, MldsaRound_UAGL_Proof.ec |
| `mldsa65_poly_decompose` | &t0 and &t1 exchanged | `poly_decompose_65_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `mldsa65_poly_make_hint` | counts every coefficient | `poly_make_hint_65_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `mldsa65_poly_use_hint` | arguments exchanged | `poly_use_hint_65_h`, MldsaRoundPoly_UAGL_Proof.ec |
| `mldsa65_polyvecl_chknorm` | k instead of l polynomials | `polyvecl_chk_65`, MldsaRoundVec_UAGL_Proof.ec |
| `mldsa65_polyveck_chknorm` | l instead of k polynomials | `polyveck_chk_65`, MldsaRoundVec_UAGL_Proof.ec |
| `mldsa65_polyveck_decompose` | l instead of k polynomials | `polyveck_decompose_65_h`, MldsaRoundVec_UAGL_Proof.ec |
| `mldsa65_polyveck_make_hint` | count of the last polynomial only | `polyveck_make_hint_65_h`, MldsaRoundVec_UAGL_Proof.ec |
| `mldsa65_polyveck_use_hint` | l instead of k polynomials | `polyveck_use_hint_65_h`, MldsaRoundVec_UAGL_Proof.ec |
| `poly_chknorm` | assembly: `LDRSW` → `LDR` for B | extractor |
| `make_hint` | assembly: both calls write one slot | extractor |
| `make_hint` | assembly: `ADD` → `SUB` for r + z | extractor |
| `polyveck_make_hint` | assembly: `ADD` → `SUB` for the sum | extractor |
| `polyveck_chknorm` | assembly: `CBZ` → `CBNZ` | extractor |
| `use_hint` | assembly: `B.LE` → `B.LT` | extractor |
| `polyt1_pack` | c0 >> 8 → c0 >> 7 | `polyt1_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyt1_pack` | c2 << 4 → c2 << 5 | `polyt1_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyt1_pack` | c3 << 6 → c2 << 6 | `polyt1_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyt1_pack` | 63 iterations | `polyt1_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyt1_unpack` | shift 2 → 3 | `polyt1_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyt1_unpack` | byte 5i + 3 → 5i + 4 | `polyt1_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyt1_unpack` | mask 0x3FF → 0x1FF | `polyt1_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyt1_unpack` | stores to coefficient 4i + 2 | `polyt1_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyt0_pack` | 2^12 → 4095 | `polyt0_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyt0_pack` | 2^12 − a → 2^12 + a | `polyt0_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyt0_pack` | mask 0x1FFF → 0xFFF | `polyt0_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyt0_pack` | t4 >> 12 → t4 >> 11 | `polyt0_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyt0_pack` | t7 → t6 | `polyt0_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyt0_unpack` | shift 12 → 11 | `polyt0_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyt0_unpack` | byte 13i + 10 → 13i + 9 | `polyt0_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyt0_unpack` | mask 0x1FFF → 0xFFF | `polyt0_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyt0_unpack` | t4 → t5 | `polyt0_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyeta_pack` | t5 << 7 → t5 << 6 | `polyeta_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyeta_pack` | t5 >> 1 → t5 >> 2 | `polyeta_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyeta_pack` | t2 << 6 → t1 << 6 | `polyeta_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyeta_pack` | 31 iterations | `polyeta_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyeta_unpack` | shift 2 → 3 | `polyeta_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyeta_unpack` | mask 7 → 3 | `polyeta_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyeta_unpack` | without η | `polyeta_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyeta_unpack` | byte 3i + 2 → 3i + 1 | `polyeta_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyz_pack` | c1 << 4 → c1 << 5 | `polyz_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyz_pack` | mask 0xFFFFF → 0x7FFFF | `polyz_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyz_pack` | c1 → c0 | `polyz_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyz_unpack` | shift 16 → 15 | `polyz_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyz_unpack` | mask 0xFFFFF → 0x7FFFF | `polyz_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyz_unpack` | shift 4 → 5 | `polyz_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyz_unpack` | v1 → v0 | `polyz_unpack_h`, MldsaUnpack_UAGL_Proof.ec |
| `polyw1_pack` | shift 4 → 5 | `polyw1_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyw1_pack` | coefficient 2i → 2i + 1 | `polyw1_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyw1_pack` | 127 iterations | `polyw1_pack_h`, MldsaPack_UAGL_Proof.ec |
| `polyveck_pack_w1` | 7 polynomials | `polyveck_pack_w1_87_h`, MldsaPackVec_UAGL_Proof.ec |
| `polyveck_pack_w1` | 64 bytes per polynomial | `polyveck_pack_w1_87_h`, MldsaPackVec_UAGL_Proof.ec |
| `pack_h` | only 70 bytes set to zero | `pack_h_87`, MldsaPackHint_UAGL_Proof.ec |
| `pack_h` | writes the positions of the zeros | `pack_h_87`, MldsaPackHint_UAGL_Proof.ec |
| `pack_h` | k + 1 → k + 2 | `pack_h_87`, MldsaPackHint_UAGL_Proof.ec |
| `pack_h` | counters from byte 74 | `pack_h_87`, MldsaPackHint_UAGL_Proof.ec |
| `pack_h` | writes the row instead of the position | `pack_h_87`, MldsaPackHint_UAGL_Proof.ec |
| `pack_h` | counter k → j | `pack_h_87`, MldsaPackHint_UAGL_Proof.ec |
| `pack_h` | 255 coefficients | `pack_h_87`, MldsaPackHint_UAGL_Proof.ec |
| `pack_h` | row 0 for every i | `pack_h_87`, MldsaPackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | refuses an empty row | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | accepts the counter 76 | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | accepts a repeated position | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | compares positions of different rows | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | coefficient 1 → 2 | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | every row starts at byte 0 | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | padding checked up to byte 73 | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | padding not checked | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | last row not set to zero | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | returns 0 for wrong padding | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | returns 1 on success | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `_vfy_unpack_h` | counters from byte 74 | `unpack_h_87`, MldsaUnpackHint_UAGL_Proof.ec |
| `mldsa65_polyt1_pack` | c1 >> 6 → c1 >> 5 | `polyt1_pack_eq`, MldsaPackSpec_UAGL_Proof.ec |
| `mldsa65_polyt1_unpack` | mask 0x3FF → 0x1FF | `polyt1_unpack_eq`, MldsaPackSpec_UAGL_Proof.ec |
| `mldsa65_polyt0_pack` | t3 >> 9 → t3 >> 8 | `polyt0_pack_eq`, MldsaPackSpec_UAGL_Proof.ec |
| `mldsa65_polyt0_unpack` | t3 → t4 | `polyt0_unpack_eq`, MldsaPackSpec_UAGL_Proof.ec |
| `mldsa65_polyeta_pack` | shift 4 → 3 | `polyeta_pack_65_h`, MldsaPack_UAGL_Proof.ec |
| `mldsa65_polyeta_pack` | t1 → t0 | `polyeta_pack_65_h`, MldsaPack_UAGL_Proof.ec |
| `mldsa65_polyeta_pack` | η − a → η + a | `polyeta_pack_65_h`, MldsaPack_UAGL_Proof.ec |
| `mldsa65_polyeta_unpack` | mask 15 → 7 | `polyeta_unpack_65_h`, MldsaUnpack_UAGL_Proof.ec |
| `mldsa65_polyeta_unpack` | shift 4 → 3 | `polyeta_unpack_65_h`, MldsaUnpack_UAGL_Proof.ec |
| `mldsa65_polyz_pack` | c1 → c0 | `polyz_pack_eq`, MldsaPackSpec_UAGL_Proof.ec |
| `mldsa65_polyz_unpack` | shift 12 → 11 | `polyz_unpack_eq`, MldsaPackSpec_UAGL_Proof.ec |
| `mldsa65_polyw1_pack` | shift 4 → 5 | `polyw1_pack_eq`, MldsaPackSpec_UAGL_Proof.ec |
| `mldsa65_polyveck_pack_w1` | l instead of k polynomials | `polyveck_pack_w1_65_h`, MldsaPackVec_UAGL_Proof.ec |
| `mldsa65_pack_h` | only 50 bytes set to zero | `pack_h_65`, MldsaPackHint_UAGL_Proof.ec |
| `mldsa65_pack_h` | l instead of k rows | `pack_h_65`, MldsaPackHint_UAGL_Proof.ec |
| `mldsa65_pack_h` | writes the positions of the zeros | `pack_h_65`, MldsaPackHint_UAGL_Proof.ec |
| `mldsa65_pack_h` | counters from byte k | `pack_h_65`, MldsaPackHint_UAGL_Proof.ec |
| `mldsa65__vfy_unpack_h` | limit 55 → 75 | `unpack_h_65`, MldsaUnpackHint_UAGL_Proof.ec |
| `mldsa65__vfy_unpack_h` | accepts a repeated position | `unpack_h_65`, MldsaUnpackHint_UAGL_Proof.ec |
| `mldsa65__vfy_unpack_h` | compares positions of different rows | `unpack_h_65`, MldsaUnpackHint_UAGL_Proof.ec |
| `mldsa65__vfy_unpack_h` | padding checked up to byte 53 | `unpack_h_65`, MldsaUnpackHint_UAGL_Proof.ec |
| `mldsa65__vfy_unpack_h` | sets coefficient k | `unpack_h_65`, MldsaUnpackHint_UAGL_Proof.ec |
| `mldsa65__vfy_unpack_h` | l instead of k rows | `unpack_h_65`, MldsaUnpackHint_UAGL_Proof.ec |
| `polyt1_pack` | assembly: `ORR` → `AND` | extractor |
| `polyt0_unpack` | assembly: `LSR` → `LSL` | extractor |
| `polyz_pack` | assembly: `STRB` → `STRH` | extractor |
| `pack_h` | assembly: `CBZ` → `CBNZ` | extractor |
| `_vfy_unpack_h` | assembly: `B.LT` → `B.LE` | extractor |
| `_vfy_unpack_h` | assembly: `B.LE` → `B.LT` | extractor |
| `stream128_init` | nonce >> 8 → nonce >> 7 | `stream128_87_h`, MldsaStream_UAGL_Proof.ec |
| `stream128_init` | low nonce byte stored at index 1 | `stream128_87_h`, MldsaStream_UAGL_Proof.ec |
| `stream128_init` | absorbs one nonce byte | `stream128_87_h`, MldsaStream_UAGL_Proof.ec |
| `stream128_init` | absorbs 31 seed bytes | `stream128_87_h`, MldsaStream_UAGL_Proof.ec |
| `stream256_init` | init instead of finalize | `stream256_87_h`, MldsaStream_UAGL_Proof.ec |
| `stream256_init` | absorbs 32 bytes for every length | `stream256_87_h`, MldsaStream_UAGL_Proof.ec |
| `rej_uniform` | limit q → 2^23 − 1 | `rej_uniform_87`, MldsaRej_UAGL_Proof.ec |
| `rej_uniform` | accepts q | `rej_uniform_87`, MldsaRej_UAGL_Proof.ec |
| `rej_uniform` | mask of 22 bits | `rej_uniform_87`, MldsaRej_UAGL_Proof.ec |
| `rej_uniform` | shift 8 → 7 | `rej_uniform_87`, MldsaRej_UAGL_Proof.ec |
| `rej_uniform` | shift 16 → 15 | `rej_uniform_87`, MldsaRej_UAGL_Proof.ec |
| `rej_uniform` | reads one byte past the buffer | `rej_uniform_87`, MldsaRej_UAGL_Proof.ec |
| `rej_uniform` | skips the last group | `rej_uniform_87`, MldsaRej_UAGL_Proof.ec |
| `rej_uniform` | ctr + 1 → ctr + 2 | `rej_uniform_87`, MldsaRej_UAGL_Proof.ec |
| `rej_eta` | limit 15 → 16 | `rej_eta_87_h`, MldsaRej_UAGL_Proof.ec |
| `rej_eta` | limit 15 → 14 | `rej_eta_87_h`, MldsaRej_UAGL_Proof.ec |
| `rej_eta` | 205 → 204 | `rej_eta_87_h`, MldsaRej_UAGL_Proof.ec |
| `rej_eta` | shift 10 → 11 | `rej_eta_87_h`, MldsaRej_UAGL_Proof.ec |
| `rej_eta` | η − t0 → η + t0 | `rej_eta_87_h`, MldsaRej_UAGL_Proof.ec |
| `rej_eta` | mask 15 → 7 | `rej_eta_87_h`, MldsaRej_UAGL_Proof.ec |
| `rej_eta` | writes one coefficient past the end | `rej_eta_87_h`, MldsaRej_UAGL_Proof.ec |
| `rej_eta` | t1 → t0 | `rej_eta_87_h`, MldsaRej_UAGL_Proof.ec |
| `poly_uniform` | 4 of 5 blocks filled | `poly_uniform_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform` | blocks 136 bytes apart | `poly_uniform_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform` | refill writes from coefficient 0 | `poly_uniform_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform` | refill for 256 coefficients | `poly_uniform_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform` | no new block before the refill | `poly_uniform_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform` | stops at 255 coefficients | `poly_uniform_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform` | uses 165 of 168 bytes | `poly_uniform_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform` | loses the count | `poly_uniform_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform_eta` | uses 135 of 136 bytes | `poly_uniform_eta_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform_eta` | rate 136 → 72 | `poly_uniform_eta_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform_eta` | 32 bytes of the seed | `poly_uniform_eta_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform_eta` | refill writes from coefficient 0 | `poly_uniform_eta_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform_eta` | stops at 128 coefficients | `poly_uniform_eta_87_ph`, MldsaUniform_UAGL_Proof.ec |
| `poly_uniform_gamma1` | 4 of 5 blocks filled | `poly_uniform_gamma1_87_h`, MldsaExpand_UAGL_Proof.ec |
| `poly_uniform_gamma1` | unpacks from byte 1 | `poly_uniform_gamma1_87_h`, MldsaExpand_UAGL_Proof.ec |
| `poly_uniform_gamma1` | 32 bytes of the seed | `poly_uniform_gamma1_87_h`, MldsaExpand_UAGL_Proof.ec |
| `poly_uniform_gamma1` | blocks 135 bytes apart | `poly_uniform_gamma1_87_h`, MldsaExpand_UAGL_Proof.ec |
| `poly_challenge` | 59 nonzero coefficients | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | 32 bytes of the seed | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | reads the sign bytes as positions | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | rejects b = i | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | last byte of a block not used | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | reads one byte past the buffer | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | signs exchanged | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | uses every second sign bit | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | last 60 coefficients not set to zero | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | c[i] = 0 instead of c[b] | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | sign stored at i | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | skips 8 bytes after a refill | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | sign bytes 7 bits apart | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `poly_challenge` | first position b = i without reading a byte | `poly_challenge_87_ph`, MldsaChallenge_UAGL_Proof.ec |
| `mldsa65_stream128_init` | nonce >> 8 → nonce >> 7 | `stream128_65_h`, MldsaStream_UAGL_Proof.ec |
| `mldsa65_stream256_init` | absorbs 32 bytes for every length | `stream256_65_h`, MldsaStream_UAGL_Proof.ec |
| `mldsa65_stream256_init` | low nonce byte stored at index 1 | `stream256_65_h`, MldsaStream_UAGL_Proof.ec |
| `mldsa65_rej_uniform` | limit q → 2^23 − 1 | `rej_uniform_65`, MldsaRej_UAGL_Proof.ec |
| `mldsa65_rej_uniform` | skips the last group | `rej_uniform_65`, MldsaRej_UAGL_Proof.ec |
| `mldsa65_rej_eta` | limit 9 → 10 | `rej_eta_65_h`, MldsaRej_UAGL_Proof.ec |
| `mldsa65_rej_eta` | limit 9 → 8 | `rej_eta_65_h`, MldsaRej_UAGL_Proof.ec |
| `mldsa65_rej_eta` | η − t0 → η + t0 | `rej_eta_65_h`, MldsaRej_UAGL_Proof.ec |
| `mldsa65_rej_eta` | writes one coefficient past the end | `rej_eta_65_h`, MldsaRej_UAGL_Proof.ec |
| `mldsa65_rej_eta` | shift 4 → 5 | `rej_eta_65_h`, MldsaRej_UAGL_Proof.ec |
| `mldsa65_poly_uniform` | 4 of 5 blocks filled | `poly_uniform_65_ph`, MldsaUniform_UAGL_Proof.ec |
| `mldsa65_poly_uniform` | refill writes from coefficient 0 | `poly_uniform_65_ph`, MldsaUniform_UAGL_Proof.ec |
| `mldsa65_poly_uniform_eta` | uses 135 of 136 bytes | `poly_uniform_eta_65_ph`, MldsaUniform_UAGL_Proof.ec |
| `mldsa65_poly_uniform_eta` | no new block before the refill | `poly_uniform_eta_65_ph`, MldsaUniform_UAGL_Proof.ec |
| `mldsa65_poly_uniform_gamma1` | 4 of 5 blocks filled | `poly_uniform_gamma1_65_h`, MldsaExpand_UAGL_Proof.ec |
| `mldsa65_poly_uniform_gamma1` | 32 bytes of the seed | `poly_uniform_gamma1_65_h`, MldsaExpand_UAGL_Proof.ec |
| `mldsa65_poly_challenge` | 60 instead of 49 nonzero coefficients | `poly_challenge_65_ph`, MldsaChallenge_UAGL_Proof.ec |
| `mldsa65_poly_challenge` | 32 bytes of the seed | `poly_challenge_65_ph`, MldsaChallenge_UAGL_Proof.ec |
| `mldsa65_poly_challenge` | reads the sign bytes as positions | `poly_challenge_65_ph`, MldsaChallenge_UAGL_Proof.ec |
| `mldsa65_poly_challenge` | uses every second sign bit | `poly_challenge_65_ph`, MldsaChallenge_UAGL_Proof.ec |
| `mldsa65_poly_challenge` | sign stored at i | `poly_challenge_65_ph`, MldsaChallenge_UAGL_Proof.ec |
| `mldsa65_poly_challenge` | rejects b = i | `poly_challenge_65_ph`, MldsaChallenge_UAGL_Proof.ec |
| `rej_uniform` | assembly: `B.LE` → `B.LT` | extractor |
| `rej_eta` | assembly: `B.LT` → `B.LE` | extractor |
| `poly_uniform` | assembly: `MSUB` → `MADD` | extractor |
| `poly_challenge` | assembly: `B.LE` → `B.LT` | extractor |
| `poly_challenge` | assembly: `LDRSW` → `LDRSB` | extractor |
| `stream128_init` | assembly: `STRB` → `STRH` | extractor |
| `pack_pk` | copies 31 bytes of ρ | `pack_pk_87_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_pk` | reads one byte past ρ | `pack_pk_87_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_pk` | ρ stored from byte 1 | `pack_pk_87_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_pk` | t1 from byte 31 | `pack_pk_87_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_pk` | polynomials 319 bytes apart | `pack_pk_87_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_pk` | calls `polyt0_pack` | `pack_pk_87_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_pk` | 7 polynomials | `pack_pk_87_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_pk` | polynomial 0 in every place | `pack_pk_87_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `unpack_pk` | copies 31 bytes of ρ | `unpack_pk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_pk` | ρ read from byte 1 | `unpack_pk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_pk` | t1 from byte 0 | `unpack_pk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_pk` | polynomials 312 bytes apart | `unpack_pk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_pk` | 7 polynomials | `unpack_pk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_pk` | every polynomial stored in place 0 | `unpack_pk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `pack_sk` | K written over ρ | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | ρ instead of K | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | 32 bytes of tr | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | tr from byte 96 | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | 8 polynomials of s1 | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | s1 from byte 96 | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | polynomials of s1 95 bytes apart | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | s2 from byte 896 | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | 7 polynomials of s2 | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | s1 instead of s2 | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | t0 from byte 1472 | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | polynomials of t0 320 bytes apart | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | 7 polynomials of t0 | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `pack_sk` | calls `polyt1_pack` | `pack_sk_87_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `unpack_sk` | K read from byte 0 | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | K stored in ρ | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | 32 bytes of tr | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | tr read from byte 32 | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | 8 polynomials of s1 | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | s1 from byte 96 | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | s2 from byte 896 | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | s2 stored in s1 | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | t0 from byte 1536 | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | polynomials of t0 415 bytes apart | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | 7 polynomials of t0 | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `unpack_sk` | calls `polyeta_unpack` | `unpack_sk_87_a`, MldsaKeyDec_UAGL_Proof.ec |
| `mldsa65_pack_pk` | l instead of k polynomials | `pack_pk_65_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `mldsa65_pack_pk` | t1 from byte 31 | `pack_pk_65_h`, MldsaKeyEnc_UAGL_Proof.ec |
| `mldsa65_unpack_pk` | l instead of k polynomials | `unpack_pk_65_a`, MldsaKeyDec_UAGL_Proof.ec |
| `mldsa65_unpack_pk` | every polynomial stored in place 0 | `unpack_pk_65_a`, MldsaKeyDec_UAGL_Proof.ec |
| `mldsa65_pack_sk` | ρ instead of K | `pack_sk_65_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `mldsa65_pack_sk` | k instead of l polynomials of s1 | `pack_sk_65_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `mldsa65_pack_sk` | polynomials of s1 96 bytes apart | `pack_sk_65_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `mldsa65_pack_sk` | s2 from byte 800, the place in ML-DSA-87 | `pack_sk_65_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `mldsa65_pack_sk` | t0 from byte 1568, the place in ML-DSA-87 | `pack_sk_65_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `mldsa65_pack_sk` | l instead of k polynomials of t0 | `pack_sk_65_a`, MldsaKeyEnc_UAGL_Proof.ec |
| `mldsa65_unpack_sk` | K read from byte 0 | `unpack_sk_65_a`, MldsaKeyDec_UAGL_Proof.ec |
| `mldsa65_unpack_sk` | k instead of l polynomials of s1 | `unpack_sk_65_a`, MldsaKeyDec_UAGL_Proof.ec |
| `mldsa65_unpack_sk` | polynomials of s1 96 bytes apart | `unpack_sk_65_a`, MldsaKeyDec_UAGL_Proof.ec |
| `mldsa65_unpack_sk` | s2 from byte 800, the place in ML-DSA-87 | `unpack_sk_65_a`, MldsaKeyDec_UAGL_Proof.ec |
| `mldsa65_unpack_sk` | t0 from byte 1568, the place in ML-DSA-87 | `unpack_sk_65_a`, MldsaKeyDec_UAGL_Proof.ec |
| `pack_pk` | assembly: `B.GE` → `B.GT` | extractor |
| `pack_pk` | assembly: element size 1024 → 512 | extractor |
| `unpack_pk` | assembly: `STRB` → `STRH` | extractor |
| `pack_sk` | assembly: 416 → 408 | extractor |
| `pack_sk` | assembly: calls `polyt1_pack` | extractor |
| `unpack_sk` | assembly: `LDRB` → `LDRSB` | extractor |
| `crypto_sign_keypair` | byte 7 instead of k = 8 in the seed | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | l written over k | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | hashes ξ without k and l | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | 64 instead of 128 bytes of output | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | 31 bytes of ξ | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | ρ from byte 32 | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | ρ′ from byte 0 | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | K from byte 64 | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | 8 columns | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | 7 rows | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | rows 8 polynomials apart | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | indices exchanged: the transposed matrix | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | nonce 128 r + c | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | matrix from ρ′ | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | s1 with the nonces of s2 | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | s2 from nonce k instead of l | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | 7 polynomials of s2 | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | 8 polynomials of s1 | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | copies ŝ1 to itself | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | copies 6 polynomials | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | `polyvecl_reduce` instead of the NTT | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | row starts at 6 r | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | multiplies by s1 instead of ŝ1 | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | without the reduction of t | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | without the inverse NTT | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | t = A s1 − s2 | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | adds t instead of s2 | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | `polyveck_reduce` instead of `polyveck_caddq` | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | t1 and t0 exchanged | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | rounds 7 polynomials | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | packs t0 in pk | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | hashes 2591 bytes of pk | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | 32 bytes of tr | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | hashes sk | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | ρ instead of K in sk | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | t1 instead of t0 in sk | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `crypto_sign_keypair` | ŝ1 instead of s1 in sk | `kg_87`, MldsaKeygen87_UAGL_Proof.ec |
| `_dbg_keygen_step4` | matrix nonce 1 | `dbg_87`, MldsaKeygenDbg_UAGL_Proof.ec |
| `_dbg_keygen_step4` | result in polynomial 1 | `dbg_87`, MldsaKeygenDbg_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | byte k instead of l in the seed | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | hashes ξ without k and l | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | rows k polynomials apart | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | indices exchanged: the transposed matrix | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | s2 from nonce k instead of l | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | `polyvecl_reduce` instead of the NTT | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | row starts at 6 r | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | without the reduction of t | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | t = A s1 − s2 | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | t1 and t0 exchanged | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | hashes 1920 bytes of pk | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65_crypto_sign_keypair` | ŝ1 instead of s1 in sk | `kg_65`, MldsaKeygen65_UAGL_Proof.ec |
| `mldsa65__dbg_keygen_step4` | polynomial 1 of s1 | `dbg_65`, MldsaKeygenDbg_UAGL_Proof.ec |
| `crypto_sign_keypair` | assembly: `LSL` → `LSR` in the nonce | extractor |
| `crypto_sign_keypair` | assembly: `ORR` → `AND` in the nonce | extractor |
| `crypto_sign_keypair` | assembly: clears every second pair of words | extractor |
| `crypto_sign_keypair` | assembly: frame 16 bytes smaller | extractor |
| `mldsa65_crypto_sign_keypair` | assembly: calls `mldsa65_polyveck_reduce` | extractor |
| `_dbg_keygen_step4` | assembly: address of another object | extractor |

The rows of `mldsa65_decompose` and `mldsa65_make_hint` above name lines of the source of `ccdf94651d10…`.

The 444 faults in the functions of stages 14 to 21 ran with the package of stage 21. Since then the extractor has changed and the
proofs of these functions have not. For all of these faults and for the 125 model changes in these functions, `uagl2ec` 0.16 gives the
same programs and the same refusals as 0.15.

83 of the faults are in the two signing functions. In the package 77 of them fail in `sign_split_87` or `sign_split_65`, which
state that the program equals the sequence of steps in `MldsaSignMod_UAGL_Proof.ec`. They ran with the package of stage 22; the
extractor and the proofs of the signing functions are the same in this one. In a second run this sequence was generated
again from the changed program, so that the fault was in the steps as well. The last column names the first statement
that fails then.

| Function | Change | Rejected by, with the fault in the steps |
|---|---|---|
| `_mldsa87_sign_core` | s1 read from byte 96 | `setA_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | 6 polynomials of s1 | `setA_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | s2 read from byte 896 | `setA_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | t0 polynomials 384 bytes apart | `setA_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | `polyvecl_reduce` instead of the NTT of s1 | `setA_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | NTT applied twice to s2, not to t0 | `setA_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | rows of A 8 polynomials apart | `setB_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | indices exchanged: the transposed matrix | `setB_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | matrix from K | `setB_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | 7 rows of A | `setB_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | ρ instead of K in ρ″ | `setC_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | 16 bytes of rnd | `setC_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | 32 bytes of μ | `setC_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | ρ″ without μ | `setC_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | κ starts at 1 | `setC_87`, MldsaSignSet87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | the same nonce for all polynomials of y | `i1_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | κ raised by 8 | `i1_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | the copy of y copied to itself | `i1_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | `polyvecl_reduce` instead of the NTT of y | `i1_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | row starts at 8 r | `i2_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | without the reduction of w | `i2_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | NTT instead of its inverse | `i2_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | `polyveck_reduce` instead of `polyveck_caddq` | `i2_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | w1 and w0 exchanged | `i3_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | packs w0 | `i3_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | 32 bytes of μ before w1 | `i3_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | 1023 bytes of w1 | `i3_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | hashes 1024 bytes | `i3_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | 32 bytes of c~ | `i3_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | challenge from μ | `i3_87`, MldsaSignTry87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | z from s2 | `i4_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | adds the transformed y | `i4_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | z = 2 c s1, without y | `i4_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | bound γ1 instead of γ1 − β | `i4_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | bound of z raised by 1 | `i4_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | continues when the test of z fails | `body_87`, MldsaSignAtt87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | c t0 instead of c s2 | `i5_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | w + c s2 | `i5_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | without the reduction of w − c s2 | `i5_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | low part of w | `i5_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | bound γ2 instead of γ2 − β | `i5_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | tests the high part | `i5_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | c s2 instead of c t0 | `i6_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | bound 2 γ2 instead of γ2 | `i6_87`, MldsaSignTst87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | −c s2 as first argument of the hint | `i7_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | w − c s2 − c t0 | `i7_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | arguments of the hint exchanged | `i7_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | accepts 76 hints | `i7_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | rejects 75 hints | `i7_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | never accepts | `i7_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | z polynomials 576 bytes apart | `enc_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | z written over c~ | `enc_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | hint from byte 4540 | `enc_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | packs w1 as hint | `enc_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | ŝ1 not erased | `wipe_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | ŷ not erased | `wipe_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | 64 of the 128 bytes with K erased | `wipe_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | counter not cleared | `wipe_87`, MldsaSignEnd87_UAGL_Proof.ec |
| `_mldsa87_sign_core` | returns 1 | `sg_87`, MldsaSign87_UAGL_Proof.ec |
| `mldsa65_sign_mu` | s2 read from byte 640 | `setA_65`, MldsaSignSet65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | indices exchanged: the transposed matrix | `setB_65`, MldsaSignSet65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | copies 32 bytes of μ | `setC_65`, MldsaSignSet65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | 16 bytes of rnd | `setC_65`, MldsaSignSet65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | one attempt more, with a nonce above 16 bits | `sg_65`, MldsaSign65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | one attempt less | `sg_65`, MldsaSign65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | returns −4 after the last attempt | `sg_65`, MldsaSign65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | κ raised by k | `i1_65`, MldsaSignTry65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | row starts at k r | `i2_65`, MldsaSignTry65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | 32 bytes of c~ | `i3_65`, MldsaSignTry65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | bound of ML-DSA-87 for z | `i4_65`, MldsaSignTst65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | bound of ML-DSA-87 for the low part | `i5_65`, MldsaSignTst65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | bound 2 γ2 instead of γ2 | `i6_65`, MldsaSignTst65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | −c s2 as first argument of the hint | `i7_65`, MldsaSignEnd65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | rejects 55 hints | `i7_65`, MldsaSignEnd65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | z polynomials 576 bytes apart | `enc_65`, MldsaSignEnd65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | hint from byte 3244 | `enc_65`, MldsaSignEnd65_UAGL_Proof.ec |
| `mldsa65_sign_mu` | returns 1 | `enc_65`, MldsaSignEnd65_UAGL_Proof.ec |
| `_mldsa87_sign_core` | assembly: 74 as bound of the hint weight | extractor |
| `_mldsa87_sign_core` | assembly: calls `polyveck_use_hint` | extractor |
| `_mldsa87_sign_core` | assembly: address of another object | extractor |
| `_mldsa87_sign_core` | assembly: steps of 2 in the copy and erasing loops | extractor |
| `mldsa65_sign_mu` | assembly: `B.LE` → `B.LT` | extractor |
| `mldsa65_sign_mu` | assembly: 64-bit loads of the 32-bit variables | extractor |

69 of the faults are in the two verification functions; they ran with the package of stage 23. `vf_87` and `vf_65`, in `MldsaVfy87_UAGL_Proof.ec` and `MldsaVfy65_UAGL_Proof.ec`,
are the proofs of the two programs; the line is the first step that fails.

| Function | Change | Rejected by |
|---|---|---|
| `_mldsa87_verify_core` | takes a signature of 4628 bytes | `vf_87`, line 83 |
| `_mldsa87_verify_core` | returns 0 for a wrong length | `mldsa87_verify_core_len`, line 737 |
| `_mldsa87_verify_core` | t1 read from byte 0 | `vf_87`, line 124 |
| `_mldsa87_verify_core` | t1 polynomials 288 bytes apart | `vf_87`, line 124 |
| `_mldsa87_verify_core` | 7 polynomials of t1 | `vf_87`, line 110 |
| `_mldsa87_verify_core` | z read from byte 0 | `vf_87`, line 171 |
| `_mldsa87_verify_core` | z polynomials 576 bytes apart | `vf_87`, line 171 |
| `_mldsa87_verify_core` | 6 polynomials of z | `vf_87`, line 156 |
| `_mldsa87_verify_core` | hint from byte 4540 | `vf_87`, line 192 |
| `_mldsa87_verify_core` | rejects a well-formed hint | `vf_87`, line 206 |
| `_mldsa87_verify_core` | returns 0 for a malformed hint | `vf_87`, line 205 |
| `_mldsa87_verify_core` | bound γ1 instead of γ1 − β | `vf_87`, line 229 |
| `_mldsa87_verify_core` | bound of z raised by 1 | `vf_87`, line 229 |
| `_mldsa87_verify_core` | without the norm test of z | `vf_87`, line 234 |
| `_mldsa87_verify_core` | returns 0 when z is too large | `vf_87`, line 233 |
| `_mldsa87_verify_core` | indices exchanged: the transposed matrix | `vf_87`, line 310 |
| `_mldsa87_verify_core` | matrix from the first bytes of t1 | `vf_87`, line 310 |
| `_mldsa87_verify_core` | rows of A 6 polynomials apart | `vf_87`, line 310 |
| `_mldsa87_verify_core` | 7 rows of A | `vf_87`, line 275 |
| `_mldsa87_verify_core` | challenge from z | `vf_87`, line 335 |
| `_mldsa87_verify_core` | without the NTT of c | `vf_87`, line 355 |
| `_mldsa87_verify_core` | `polyvecl_reduce` instead of the NTT of z | `vf_87`, line 376 |
| `_mldsa87_verify_core` | row starts at 6 r | `vf_87`, line 435 |
| `_mldsa87_verify_core` | 7 rows of A z | `vf_87`, line 419 |
| `_mldsa87_verify_core` | t1 without the factor 2^13 | `vf_87`, line 456 |
| `_mldsa87_verify_core` | `polyveck_reduce` instead of the NTT of t1 | `vf_87`, line 476 |
| `_mldsa87_verify_core` | 7 polynomials of c t1 | `vf_87`, line 516 |
| `_mldsa87_verify_core` | c h instead of c t1 | `vf_87`, line 531 |
| `_mldsa87_verify_core` | A z + c t1 | `vf_87`, line 548 |
| `_mldsa87_verify_core` | c t1 − A z | `vf_87`, line 551 |
| `_mldsa87_verify_core` | without the reduction | `vf_87`, line 564 |
| `_mldsa87_verify_core` | NTT instead of its inverse | `vf_87`, line 580 |
| `_mldsa87_verify_core` | `polyveck_reduce` instead of `polyveck_caddq` | `vf_87`, line 597 |
| `_mldsa87_verify_core` | t1 as hint | `vf_87`, line 614 |
| `_mldsa87_verify_core` | hint applied to c t1 | `vf_87`, line 614 |
| `_mldsa87_verify_core` | packs w′ without the hint | `vf_87`, line 629 |
| `_mldsa87_verify_core` | 32 bytes of μ before w1′ | `vf_87`, line 646 |
| `_mldsa87_verify_core` | 1023 bytes of w1′ | `vf_87`, line 646 |
| `_mldsa87_verify_core` | hashes 1024 bytes | `vf_87`, line 656 |
| `_mldsa87_verify_core` | 32 bytes of c~′ | `vf_87`, line 656 |
| `_mldsa87_verify_core` | compares 63 bytes | `vf_87`, line 678 |
| `_mldsa87_verify_core` | keeps the last difference only | `vf_87`, line 696 |
| `_mldsa87_verify_core` | `&` instead of `^` in the comparison | `vf_87`, line 696 |
| `_mldsa87_verify_core` | comparison starts at 1 | `vf_87`, line 676 |
| `_mldsa87_verify_core` | accepts a difference of 1 | `vf_87`, line 700 |
| `_mldsa87_verify_core` | returns 0 for a wrong c~ | `vf_87`, line 701 |
| `mldsa65_verify_mu` | takes a signature of 3310 bytes | `vf_65`, line 84 |
| `mldsa65_verify_mu` | returns 0 for a wrong length | `mldsa65_verify_mu_len`, line 759 |
| `mldsa65_verify_mu` | t1 read from byte 0 | `vf_65`, line 125 |
| `mldsa65_verify_mu` | z read from byte 64 | `vf_65`, line 172 |
| `mldsa65_verify_mu` | hint from byte 3244 | `vf_65`, line 194 |
| `mldsa65_verify_mu` | returns 0 for a malformed hint | `vf_65`, line 207 |
| `mldsa65_verify_mu` | bound of ML-DSA-87 for z | `vf_65`, line 231 |
| `mldsa65_verify_mu` | returns 0 when z is too large | `vf_65`, line 235 |
| `mldsa65_verify_mu` | copies 32 bytes of μ | `vf_65`, line 255 |
| `mldsa65_verify_mu` | indices exchanged: the transposed matrix | `vf_65`, line 331 |
| `mldsa65_verify_mu` | row starts at k r | `vf_65`, line 456 |
| `mldsa65_verify_mu` | t1 without the factor 2^13 | `vf_65`, line 477 |
| `mldsa65_verify_mu` | A z + c t1 | `vf_65`, line 569 |
| `mldsa65_verify_mu` | t1 as hint | `vf_65`, line 635 |
| `mldsa65_verify_mu` | 32 bytes of c~′ | `vf_65`, line 677 |
| `mldsa65_verify_mu` | compares 32 bytes | `vf_65`, line 699 |
| `mldsa65_verify_mu` | returns 0 for a wrong c~ | `vf_65`, line 722 |
| `_mldsa87_verify_core` | assembly: `B.GE` → `B.GT` in the loops | extractor |
| `_mldsa87_verify_core` | assembly: the final test reversed | extractor |
| `_mldsa87_verify_core` | assembly: calls `polyveck_make_hint` | extractor |
| `_mldsa87_verify_core` | assembly: `ORR` → `AND` in the comparison | extractor |
| `mldsa65_verify_mu` | assembly: the length test reversed | extractor |
| `mldsa65_verify_mu` | assembly: 64-bit loads of the 32-bit variables | extractor |

153 of the faults are in the exported functions of ML-DSA-87 and in SHA-512. They ran with the source of `ccdf94651d10…`. Extractor 0.17 gives the same programs as
0.16 for the functions of the earlier stages.

| Function | Change | Rejected by |
|---|---|---|
| `sha512_rotr` | 64 − n → 63 − n | `rotr_ph`, Sha512_UAGL_Proof.ec |
| `sha512_rotr` | x >> n → x >> (n + 1) | `rotr_ph`, Sha512_UAGL_Proof.ec |
| `sha512_k_init` | K[0] + 1 | `k_init_h`, Sha512_UAGL_Proof.ec |
| `sha512_k_init` | K[79] − 1 | `k_init_h`, Sha512_UAGL_Proof.ec |
| `sha512_k_init` | K[19] stored in K[20] | `k_init_h`, Sha512_UAGL_Proof.ec |
| `load64_be` | shift 8 → 7 | `load64_be_h`, Sha512_UAGL_Proof.ec |
| `load64_be` | 7 bytes | `load64_be_h`, Sha512_UAGL_Proof.ec |
| `store64_be` | 56 → 48 | `store64_be_h`, Sha512_UAGL_Proof.ec |
| `store64_be` | 8·i → 4·i | `store64_be_h`, Sha512_UAGL_Proof.ec |
| `store64_be` | 7 bytes | `store64_be_h`, Sha512_UAGL_Proof.ec |
| `sha512_init` | h[0] + 1 | `init_h`, Sha512_UAGL_Proof.ec |
| `sha512_init` | h[7] − 1 | `init_h`, Sha512_UAGL_Proof.ec |
| `sha512_init` | `buf_len` starts at 1 | `init_h`, Sha512_UAGL_Proof.ec |
| `sha512_init` | `total_len_lo` starts at 1 | `init_h`, Sha512_UAGL_Proof.ec |
| `sha512_init` | `total_len_hi` starts at 1 | `init_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | block[8·t] → block[4·t] | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | 15 words of the block | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | σ1: rotation 19 → 18 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | σ1: rotation 61 → 60 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | σ1: shift 6 → 5 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | σ0: rotation 1 → 2 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | σ0: rotation 8 → 9 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | σ0: shift 7 → 6 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | w[t − 7] → w[t − 6] | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | w[t − 16] → w[t − 15] | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | 79 words of the schedule | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | Ch: ~e & g → ~e & f | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | Σ1: rotation 14 → 13 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | Σ1: rotation 18 → 19 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | Σ1: rotation 41 → 40 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | K[t] → K[0] | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | w[t] → w[0] | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | Maj: b & c → a & c | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | Σ0: rotation 28 → 27 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | Σ0: rotation 34 → 35 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | Σ0: rotation 39 → 38 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | h = g → h = f | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | e = d + t1 → e = d | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | a = t1 + t2 → a = t1 | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | 79 rounds | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | h[0] + a → h[0] + b | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_compress` | h[7] + h → h[7] + g | `compress_h`, Sha512_UAGL_Proof.ec |
| `sha512_update` | msg[i] → msg[0] | `update_h`, Sha512_UAGL_Proof.ec |
| `sha512_update` | fill >= 128 → fill > 128 | `update_h`, Sha512_UAGL_Proof.ec |
| `sha512_update` | fill restarts at 1 | `update_h`, Sha512_UAGL_Proof.ec |
| `sha512_update` | the length is not updated | `update_h`, Sha512_UAGL_Proof.ec |
| `sha512_update` | carry → 1 | `update_h`, Sha512_UAGL_Proof.ec |
| `sha512_update` | carry: shift 63 → 62 | `update_h`, Sha512_UAGL_Proof.ec |
| `sha512_update` | `buf_len` = 0 | `update_h`, Sha512_UAGL_Proof.ec |
| `sha512_update` | one byte of the message | `update_h`, Sha512_UAGL_Proof.ec |
| `sha512_final` | length · 8 → length · 4 | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | high word of the length: shift 61 → 60 | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | 0x80 → 0x40 | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | second block from 113 bytes on | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | 256 → 240 | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | one zero byte less | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | high word of the length 8 bytes earlier | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | low word of the length → high word | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | total_pad_len >= 256 → > 256 | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | second block: pad[128] → pad[0] | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | 7 words of the digest | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_final` | out[8·i] → out[4·i] | `final_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512` | msg[128·i] → msg[64·i] | `sha512_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512` | the last bytes taken from the start of the message | `sha512_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512` | 0x80 → 0x81 | `sha512_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512` | length · 8 → length · 16 | `sha512_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512` | rem < 112 → rem <= 112 | `sha512_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512` | high word of the length → low word | `sha512_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512` | pad[128·i] → pad[0] | `sha512_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512` | h[i] → h[0] | `sha512_h0`, Sha512Digest_UAGL_Proof.ec |
| `sha512_oneshot` | out and msg exchanged | `sha512_oneshot_ph`, Sha512Digest_UAGL_Proof.ec |
| `_mldsa87_mu` | 32 bytes of tr | `mu_h`, MldsaApiMu87_UAGL_Proof.ec |
| `_mldsa87_mu` | ctx in place of hdr | `mu_h`, MldsaApiMu87_UAGL_Proof.ec |
| `_mldsa87_mu` | m in place of ctx | `mu_h`, MldsaApiMu87_UAGL_Proof.ec |
| `_mldsa87_mu` | ctx in place of m | `mu_h`, MldsaApiMu87_UAGL_Proof.ec |
| `_mldsa87_mu` | `shake256_finalize` → `shake256_init` | `mu_h`, MldsaApiMu87_UAGL_Proof.ec |
| `_mldsa87_mu` | 32 bytes of output | `mu_h`, MldsaApiMu87_UAGL_Proof.ec |
| `crypto_sign` | low 16 bits of mlen | `crypto_sign_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `crypto_sign` | first byte of M′: 0 → 1 | `crypto_sign_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `crypto_sign` | length of ctx: 0 → 1 | `crypto_sign_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `crypto_sign` | tr read at byte 32 of sk | `crypto_sign_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `crypto_sign` | 1 byte of the header | `crypto_sign_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `crypto_sign` | sk and rnd exchanged | `crypto_sign_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `crypto_verify` | low 16 bits of siglen | `crypto_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `crypto_verify` | siglen 4627 → 4628 | `crypto_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `crypto_verify` | returns 0 for a different siglen | `crypto_verify_err`, MldsaApiVfySpec87_UAGL_Proof.ec |
| `crypto_verify` | 32 bytes of tr | `crypto_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `crypto_verify` | tr = H of 2560 bytes of pk | `crypto_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `crypto_verify` | first byte of M′: 0 → 1 | `crypto_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `crypto_verify` | length of ctx: 0 → 1 | `crypto_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `crypto_verify` | tr read from `_vfy_mu` | `crypto_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `crypto_verify` | returns 0 | `crypto_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `_mldsa87_sha512_oidph` | OID byte 3: 0x86 → 0x87 | `oidph_h`, MldsaApiOid87_UAGL_Proof.ec |
| `_mldsa87_sha512_oidph` | OID byte 10: 3 → 2 | `oidph_h`, MldsaApiOid87_UAGL_Proof.ec |
| `_mldsa87_sha512_oidph` | hash of the empty message | `oidph_h`, MldsaApiOid87_UAGL_Proof.ec |
| `_mldsa87_sha512_oidph` | digest stored at byte 10 | `oidph_h`, MldsaApiOid87_UAGL_Proof.ec |
| `_mldsa87_sha512_oidph` | another state initialised | extractor |
| `mldsa87_sign_internal` | returns 0 for a length out of range | `mldsa87_sign_internal_err`, MldsaApiSignSpec87_UAGL_Proof.ec |
| `mldsa87_sign_internal` | mplen → 0 | `mldsa87_sign_internal_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_sign_internal` | limit 2^32 → 2^31 | `mldsa87_sign_internal_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_sign_ctx` | ctxlen limit 2^8 → 2^7 | `mldsa87_sign_ctx_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_sign_ctx` | ctxlen limit 2^8 → 2^9 | `mldsa87_sign_ctx_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_sign_ctx` | returns 0 for ctxlen > 255 | `mldsa87_sign_ctx_err`, MldsaApiSignSpec87_UAGL_Proof.ec |
| `mldsa87_sign_ctx` | mlen limit 2^32 → 2^33 | `mldsa87_sign_ctx_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_sign_ctx` | first byte of M′: 0 → 1 | `mldsa87_sign_ctx_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_sign_ctx` | second byte of M′: ctxlen → 0 | `mldsa87_sign_ctx_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_sign_ctx` | ctx and M exchanged | `mldsa87_sign_ctx_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_sign_mu` | 32 bytes of mu | `mldsa87_sign_mu_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_sign_mu` | mu copied to `_vfy_mu` | `mldsa87_sign_mu_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_hash_sign_sha512` | ctxlen limit 2^8 → 2^9 | `mldsa87_hash_sign_sha512_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_hash_sign_sha512` | mlen limit 2^32 → 2^33 | `mldsa87_hash_sign_sha512_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_hash_sign_sha512` | hash of ctx | `mldsa87_hash_sign_sha512_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_hash_sign_sha512` | first byte of M′: 1 → 0 | `mldsa87_hash_sign_sha512_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_hash_sign_sha512` | second byte of M′: ctxlen → mlen | `mldsa87_hash_sign_sha512_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_hash_sign_sha512` | 75 → 64 bytes of OID ‖ PH(M) | `mldsa87_hash_sign_sha512_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_hash_sign_sha512` | OID omitted | `mldsa87_hash_sign_sha512_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_prehash_sign` | first byte of M′: 1 → 0 | `mldsa87_prehash_sign_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_prehash_sign` | oidphlen test inverted | extractor |
| `mldsa87_prehash_sign` | ctx in place of oidph | `mldsa87_prehash_sign_ph`, MldsaApiSign87_UAGL_Proof.ec |
| `mldsa87_verify_internal` | limit 2^32 → 2^31 | `mldsa87_verify_internal_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_internal` | siglen test inverted | `mldsa87_verify_internal_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_internal` | returns 0 for a different siglen | `mldsa87_verify_internal_err`, MldsaApiVfySpec87_UAGL_Proof.ec |
| `mldsa87_verify_internal` | tr = H of 2591 bytes of pk | `mldsa87_verify_internal_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_internal` | mplen → 0 | `mldsa87_verify_internal_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_internal` | returns 0 | `mldsa87_verify_internal_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_ctx` | ctxlen limit 2^8 → 2^9 | `mldsa87_verify_ctx_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_ctx` | mlen limit 2^32 → 2^33 | `mldsa87_verify_ctx_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_ctx` | siglen 4627 → 4595 | `mldsa87_verify_ctx_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_ctx` | returns 0 for a different siglen | `mldsa87_verify_ctx_err`, MldsaApiVfySpec87_UAGL_Proof.ec |
| `mldsa87_verify_ctx` | first byte of M′: 0 → 1 | `mldsa87_verify_ctx_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_ctx` | second byte of M′: ctxlen → 0 | `mldsa87_verify_ctx_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_ctx` | `_vfy_mu` and `_vfy_tr` exchanged | `mldsa87_verify_ctx_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_mu` | 63 bytes of mu | `mldsa87_verify_mu_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_mu` | returns 0 | `mldsa87_verify_mu_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_verify_mu` | siglen → 4627 | `mldsa87_verify_mu_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_hash_verify_sha512` | hash of ctx | `mldsa87_hash_verify_sha512_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_hash_verify_sha512` | first byte of M′: 1 → 0 | `mldsa87_hash_verify_sha512_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_hash_verify_sha512` | 75 → 64 bytes of OID ‖ PH(M) | `mldsa87_hash_verify_sha512_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_hash_verify_sha512` | siglen → mlen in the call of the core | `mldsa87_hash_verify_sha512_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_prehash_verify` | siglen 4627 → 4628 | `mldsa87_prehash_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_prehash_verify` | first byte of M′: 1 → 0 | `mldsa87_prehash_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_prehash_verify` | second byte of M′: ctxlen → oidphlen | `mldsa87_prehash_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `mldsa87_prehash_verify` | ctx in place of oidph | `mldsa87_prehash_verify_ph`, MldsaApiVfy87_UAGL_Proof.ec |
| `sha512_compress` | assembly: call of `load64_be` → `store64_be` | extractor |
| `sha512_rotr` | assembly: `LSR` → `ASR` | `rotr_ph`, Sha512_UAGL_Proof.ec |
| `sha512_update` | assembly: `B.LT` → `B.LE` | extractor |
| `sha512_final` | assembly: `B.GE` → `B.GT` | extractor |
| `crypto_sign` | assembly: call of the signing core → verification core | extractor |
| `mldsa87_sign_ctx` | assembly: `CBZ` → `CBNZ` | extractor |
| `mldsa87_verify_ctx` | assembly: `#4627` → `#4626` | extractor |
| `mldsa87_verify_internal` | assembly: `LDRSW` → `LDR` | extractor |
| `_mldsa87_mu` | assembly: call of `shake256_finalize` → `shake256_init` | extractor |
| `_mldsa87_sha512_oidph` | assembly: `STRB W9` → `STRB W10` | extractor |

## Official test vectors, AArch64 emulation

28 December 2026, object `5fdc0bc86779…`, the library of this repository, run as AArch64 code by `qemu-aarch64` 8.2.2.

| Functions | Vectors | Passed |
|---|---|---|
| SHA-256 | NIST ACVP | 513 of 513 |
| HMAC-SHA-256 | NIST ACVP, Wycheproof | 1,299 of 1,299 |
| HKDF-SHA-256 | NIST ACVP, Wycheproof | 186 of 186 |
| X25519 | RFC 7748, Wycheproof | 522 of 522 |
| Ed25519: public key, signing, verification, encodings that a strict verifier refuses | NIST ACVP, RFC 8032, Wycheproof, CCTV | 1,171 of 1,171 |
| AES-256-GCM | Wycheproof | 66 of 66 |
| ChaCha20, Poly1305, ChaCha20-Poly1305 | RFC 8439, Wycheproof | 326 of 326 |
| **SHA-256, HMAC, HKDF, X25519, Ed25519, AEAD** | | **4,083 of 4,083** |
| ML-KEM-512, 768, 1024 | NIST ACVP, Wycheproof, CCTV | 4,452 of 4,452 |
| SHA3-256, SHA3-512, SHAKE128, SHAKE256 | NIST ACVP | 997 of 997 |
| SHA-512 | NIST ACVP | 1,025 of 1,025 |
| ML-DSA-65, ML-DSA-87 | NIST ACVP, Wycheproof | 1,107 of 1,107 |

The ML-DSA vectors include the four of Wycheproof in which the private key has coefficients outside [−η, η]; signing returns −1.

## Official test vectors, x86-64

Run 41 of 28 December 2026, capsule SHA-256 `4e4bc6fe7eeb527a…`, vector file `bc8747e29080…`. The code under test is `primitives.s`
(`primitives.o` `ccdf94651d10…`) translated to x86-64 by `uagl-x86`. The vectors are those of NIST ACVP and CAVP, Wycheproof
and CCTV. OpenSSL 3.5.4 received the same file under the same rules, with its default settings.

| Functions | UAGL: passed, failed | OpenSSL 3.5.4: passed, failed |
|---|---|---|
| ML-KEM-512, 768, 1024 | 4,635, 0 | 4,605 to 4,612, 23 to 30 (16 runs) |
| SHA-3, SHAKE | 4,589, 0 | not run |
| SHA-512 | 1,282, 0 | not run |
| ML-DSA-87 | 631, 2 | 553, 0; 80 vectors not run |
| ML-DSA-65 | 598, 2 | 600, 0 |

- ML-KEM: the vectors that OpenSSL fails belong to 36 NIST vectors with a decapsulation key whose parts do not match ("m' mismatch"). NIST
  publishes the expected shared secret; the UAGL functions return it for all 36. OpenSSL tests an imported key with a random encapsulation
  and refuses some of these keys, a different number in each run. With that test switched off (`ml-kem.import_pct_type=none`) it passes 4,635.
- ML-DSA: in 4 Wycheproof vectors the private key has coefficients of s1 or s2 outside [−η, η], and signing is expected to refuse. The
  functions of `ccdf94651d10…` sign; `ML-DSA.Sign_internal` of FIPS 204 has no such test. The source in this repository has it, and the four vectors
  pass: previous section.

On random inputs, 16 rounds for each function on every worker, the outputs for these functions equal those of OpenSSL byte by byte.

## Galaxy S23 Ultra, 28 December 2026

The owner ran the test application, version 2.2, on a Galaxy S23 Ultra (SM-S918B) from 02:59:44 to 03:09:45, UTC+1. Library under test: `libprim0.so` `7ed3d6a9d072…`; it calls
51 functions through an outer function that erases the stack after them. Record of the run: 294 lines in a hash chain, SHA-256 `b66dbf1e8745306a…`.

| Check | Result |
|---|---|
| Functions called | 361 of 361 |
| Calls | 871,088,126; wrong results: 0 |
| Official vectors | 11,664 of 11,664 |
| Random inputs, against RustCrypto and dalek | every output the same, byte for byte |
| Planted faults, the test of the application itself | 16 of 16 found |
| Stack after 28 operations with secrets | 0 bytes left |

## TAMGARUN, 3 December 2026, Cortex-A53 and Cortex-A73

Source: `TAMGARUN_Gates.md`, the owner's record of the run, SHA-256 `9d6d4b4c1e83ae5c…`. Device: Samsung Galaxy A8 SM-A530F, Exynos 7885, cpu0
Cortex-A53 and cpu6 Cortex-A73. Object under test: `all.o` `828929f7…`, built from `primitives.uagl` and `mlkem1024.uagl`.

| Test | Reference | Cortex-A53: passed, failed | Cortex-A73: passed, failed |
|---|---|---|---|
| Official vectors, 4,887 lines | NIST CAVP and ACVP, RFC 4231, 5869, 7748, 8032 | 4,887, 0 | 4,887, 0 |
| Differential and hosted tests | OpenSSL, dilithium-py, kyber-py, NIST files | 32,662, 0 | 47,197, 0 |
| ML-KEM-1024, golden corpus and ACVP | kyber-py, libjade AVX2 and mlkem-native, where the three agree | 4,228, 0 | 4,228, 0 |
| ML-DSA-87, ACVP | NIST ACVP and dilithium-py | 452, 0 | 452, 0 |
| Wycheproof and CCTV | the published files | 2,990, 11 | 2,990, 11 |

The 11 failures are the same on both cores: 9 X25519 vectors (51, 139, 140, 354, 381, 390, 496, 497, 499) and 2 ML-DSA-87 vectors with a private key
out of range (`sign_noseed` 47 and 48). Wycheproof marks 5 of the 9 as valid (51, 354, 496, 497, 499) and 4 as acceptable; the record requires the result of RFC 7748 for both. With the owner's correction of X25519, object `69252201…`, the X25519 set gives 518, 0 on Cortex-A53.

### Ed25519, inputs that a strict RFC 8032 verifier rejects

The same inputs were given to UAGL and to OpenSSL.

| Group | Inputs | Accepted by UAGL |
|---|---|---|
| public key A not canonical | 42 | 0 |
| forged A with x = 0 | 8 | 0 |
| R not canonical | 38 | 0 |
| S ≥ L | 42 | 0 |
| **Total** | **130** | **0** |

OpenSSL accepted 12 of the 130. The whole set has 522 cases, with the RFC 8032 vectors, 200 valid and 180 altered signatures; UAGL gives the decision of RFC 8032 in
522 of 522 on both cores. The X25519 and Ed25519 functions of this repository pass 522 of 522 and 1,171 of 1,171 vectors: "Official test vectors, AArch64 emulation".

## Object `ccdf94651d10…` on the Galaxy A8, 27 December 2026

The owner ran the test program KriptoTest, first version, on the Galaxy A8 (AArch64, Linux 7.4.0-rc4) at 22:31:48 UTC. Object under test: `primitives.o`
`ccdf94651d10…`. Result file: `sonuc.txt`, SHA-256 `845093eef3bbdf18…`. The run was stopped by hand: 2,690 of 2,979 tests had run, 7 of them
tests of the program itself.

| Functions | Passed | Failed |
|---|---|---|
| ML-KEM-512, 768, 1024: key generation, encapsulation, decapsulation, key checks; NIST vectors | 240 | 0 |
| ML-DSA-87: key generation and every signing and verification function; NIST vectors | 208 | 0 |
| ML-DSA-65: key generation, `sign_mu`, `verify_mu`; NIST vectors | 205 | 0 |
| SHA-512; NIST vectors | 1,025 | 0 |
| SHA3-256, SHA3-512, SHAKE128, SHAKE256; NIST vectors | 997 | 0 |
| Random keys and messages, 100 rounds each: ML-KEM, three sets; ML-DSA-87, five pairs of functions | 8 | 0 |
| **Total** | **2,683** | **0** |

The program runs every one of these tests twice, on cpu6, Cortex-A73, and on cpu5, Cortex-A53, and counts a test as passed when both results are correct.
Speed and timing had not started when the run was stopped.

## Conditions for the two sets of proofs

| | UAGL | libjade `c9d8d29` |
|---|---|---|
| EasyCrypt | `98ea602` | `98ea602` |
| Own proofs compiled with | Z3 4.8.12, CVC5 1.1.2 | Z3 4.13.4, CVC5 1.3.1, the versions of its project files (next section) |
| Its files used in this package compiled with | | Z3 4.8.12, CVC5 1.1.2 |
| Proof files changed for this EasyCrypt or these solvers | 0 | 2 files, 4 places in this package; 1 file, 1 place outside it |
| Compiled with the solver versions of the other side | not run | the 2 files: with Z3 4.13.4 and CVC5 1.3.1 they pass unchanged |

The changed places in the proofs of libjade. No statement and no definition is changed. Each original line was put back on its own and
the file compiled again, on 28 December 2026:

| File | Place | Original line, Z3 4.8.12 and CVC5 1.1.2 | Original file, Z3 4.13.4 and CVC5 1.3.1 | Changed file, Z3 4.8.12 and CVC5 1.1.2 |
|---|---|---|---|---|
| `mldsa/spec/Serialization.ec` | line 385 | `cannot prove goal (strict)`, limit 20 s and limit 300 s | passes | passes |
| same | line 412 | `cannot prove goal (strict)` in 3 of 3 runs with both cores busy; passes in 35 s on an idle machine; passes with limit 300 s | passes | passes |
| same | line 414 | `cannot prove goal (strict)`, limit 20 s and limit 300 s; in the second case the system stopped Z3 at about 5 GB of memory | passes | passes |
| `mldsa/spec/properties/ZqRounding.eca` | line 827 | `cannot prove goal (strict)`, limit 20 s and limit 300 s | passes | passes |

| File | Place | Original file, EasyCrypt `98ea602` | Changed file |
|---|---|---|---|
| `mlkem/security/FO_UU.ec`, not part of this package | 1 line added after line 1225 | line 1226: `conseq: not a phl/prhl judgement` | passes |

```
Serialization.ec
line 385, libjade:
  have /= := param_sets; case=> />; smt().
line 385, this package:
  move: Hi; have /= := param_sets; case=> [|[|]] [#] h1 h2 h3 h4 h5 h6 h7 h8; rewrite ?h5 ?h6 ?h7 /= => Hi; smt().
line 412, libjade:
  rewrite size_drop; first smt(param_sets).
line 412, this package:
  rewrite size_drop; first by move: Hi; have /= := param_sets; case=> [|[|]] [#] h1 h2 h3 h4 h5 h6 h7 h8; rewrite ?h5 ?h6 ?h7 /= => Hi; smt().
line 414, libjade:
  have /= := param_sets; case=> />; smt().
line 414, this package:
  move: Hi; have /= := param_sets; case=> [|[|]] [#] h1 h2 h3 h4 h5 h6 h7 h8; rewrite ?h5 ?h6 ?h7 /= => Hi; smt().
ZqRounding.eca
line 827, libjade:
  by rewrite /(%|) /#.
line 827, this package:
  by rewrite dvdzN dvdzz.
FO_UU.ec, added after line 1225:
  by auto => />; smt(DBool.dbool_ll).
```

- Lines 385, 412 and 414: the changed line writes out the case split over the three parameter sets of ML-DSA and inserts the values of the set before the
  solver is called.
- Line 827 is α ∣ −α. The changed line names the two lemmas, `dvdzN` and `dvdzz`.
- `FO_UU.ec`: EasyCrypt `603749c` of 20 December 2026 added a side condition to the `rnd` rule; libjade `c9d8d29` is of 17 December 2026. The added
  line proves the condition.
- `mldsa/proofs/` uses `Serialization.ec` and `ZqRounding.eca`. With the original lines the check of this package fails at these two files.

The UAGL proofs were written with the solver versions of this package, the proofs of libjade with those of its project files. The UAGL proofs were not
compiled with Z3 4.13.4 and CVC5 1.3.1.

## libjade, for comparison

The ML-KEM proofs of formosa-libjade `c9d8d29` were compiled with the same EasyCrypt and with the solver
versions of its project files (Z3 4.13.4, CVC5 1.3.1), each file on its own. The extracted models are not
compiled on their own, as in its `tests.config`.

| Directory | Files | Pass unchanged |
|---|---|---|
| `mlkem/spec`, `mlkem/eclib`, `mlkem/avx2/sct/correctness` | 81 | 81 |
| `mlkem/avx2/sct/safety` | 3 | 3 |
| `mlkem/security` | 9 | 8 |
| `core`, `fips202` | 116 | 116 |

`mlkem/security/FO_UU.ec` passes after one line, `by auto => />; smt(DBool.dbool_ll).`, is added after line
1225. EasyCrypt commit `603749c` of 20 December 2026 added a side condition to the `rnd` rule, and libjade
`c9d8d29` is from 17 December.


```
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ EVIDENCE.md ◇
║  kapsam ─ 123638 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  b0b37dc6d86a44965d567504a0609c4d01e2086398134dde8456b8446dfe5f7da57b577669a8d02338bac0f5956524a61cf3c0a4ab3f688a0802d765402c7409
║
║  9b4aa1fd082b7cd375f2f34033dab364986b5f8b7708f7f30d9402bf3977f498e3fc05084ba2c0243679940f5f5d7a80a9552988987762777de606cb38790070
║  d213341298f7e2649ae1ac0b96d952fd56b232bed8cee40995f4d0f12f7bd416021edc9efd3cd1beca01f464c18f2124b8e0d46c6adee1b457b4d89c8fb48bb5
║  d64b6aa3af23a099807680cf372b2da09ff7774da80fe02610d8728cbf8344a10ecb550d492ac200526cf196926a84589f35340a5ad55e2de54d5dc0bbd81cbe
║  389eb609b55a20c86a0cf760b24270cd07cae1cceeafc18741ff7df32218e18daa61a03d503c56510b8436cb5f5f20e84858c75e44d97ca66f52c155d11a3a54
║  ea512dd9ab9ca4c9eabb7ad8b66139572d4e02ea734b0d80b576ef2ba4bf635b4b0700d13450dd7dfd34df681b95df2c75bd135417d216208a7e182e05a92bc8
║  18098bd2752d0aa65eba51cf9f7dcb3104ae72656a0ab48d95adf9d9f19d2c4b8fefb788f516c03718840a0f69b2689168b4014ed3341bdd781dd6af76e8eb71
║  e73fd8dab80d812384828cdd606860c874a589b6543105a79a3792eb8ba7894fb76fc9d8f19984cbe77b48fb2686917d24bb0a8c356ee563d70c4370fe9d1803
║  bc8a71703e9cfecdf77b2d25194c71125e923ac34226c21e8f0c894ce9c0af8687fb8787e152e970332dc86028d2d84a0180535312b7cb6eff197384a1068b7b
║  9bcdc5a953843cc18c5c717641f095a9900f7512ad62136ea9d6205c085242fa949fdf86d16d7f968d015b7cf9d3d61c19710b0887a431dbd720796c581d56c7
║  aba11b6c17303a8412d8dbcfd0ed12ac7cc5f8361d7f7d5aa03db8852642c8905385ef6b6586dca4b9e6d915ce9eefaec8514c73330c94bae8a3424df6a2e419
║  8f4cb904e63a4517e4a71fef339df71bcb886326fd3f5ed81fbe7278378693225d090e4774c24aeb046ab3091d48ddcd9ff30a208dbf23234044a7b4e591eee9
║  0aa585051fc53f782217211cf4da2e500b6f076bce0b05a91a37beb22043c8cab88b1985f2f3b3e311008fbeda3137b2dadeb2dfd97c349d00aaebfda4d14c50
║  f7b16fb0fd11d60a0eb0c6acb4844d988049b57be360551d60985b64e6fba1d9a89bff14be10c2261d6636cec426b4f4e7d615645e275f2dc236cb1fc566ef3f
║  52699c78db9c336871289ec14c4e6f35cdfb735923347958c8047894f7981a7d8a8765ee9c7484f32bed381d877eb5f26a4e4ddc11d01d28b4115db57670bfd5
║  3b3ba23895148f86ef4fe1ce30a767415ef89e7a52c117d7b2a6c62448e0b47e781207e77d01e6b50ce2acba50e19f2a02716225374a2e1516d6509a5db9d3a9
║  1a79f4614241acfeae9830ae6ecae24fe1b447a6b68815f022684b068e523d99699a44d86a8ca507344cad1428108eeaf663878d8fa84cb1ed44f5cb44d3e923
║  60b6f95b5e601a706bf097cda9bc092afa71bd7f302afbdb2686e3f9b44062ba6cd72a90ffc5f4290800af08cb510c36a995aff82527deaf1e0d316ea82b68a0
║  f5fc7b0886d1825aa1dd4d3dfe37052d30483bafbb9638673de2f96a6382e1f464232abab10527fcbee84fd263603bd105d674c16d3738115fd3a44f2d370471
║  65dc94f584b8b7ed557410f3b6285a0eac64ee620e7aee885d9d80dd97d106f85b4b1ba6568916d08f24497f9ab88e6335613d17856724349091d731f3f57ac6
║  aa0db6b5a35a00987a5900d88aa83a671f8772e9435930cd424db6b6829af583ffe93d982ef58daed66be3a9520e4fcb60b27ca76398758fb9d5c38f910ad388
║  1a4d29822e2f0a2d17564019a43b21788713b2919fe903ac4845c1523f25a7657d2baa25ba8b6cad177cbd784d8c1199d6736cb2629e3380c744b4e08230f8e0
║  e31cef628559ff066e5a411249e1604203d0f7942b29bb0adc853cbfdbafc862fc2ae57cb4a3320b466a7e13fff3e65123b5836b72e0e27de595683d85f23ff9
║  e78197b309e637e316d22da809846d188ac1abac2667ad570f9b6ff872371daa44173913a4b0f9c94a59282778d93744d78405b979819f41f2fbb9d05140bdcb
║  d1c1a8340ccb919ff4c377976986399c54d3da70bdc7dea83b6affcc6a2862b1af1a0b6f6db0dbb734daeabf706ba4efa3926a895196ea9adfbb1922f3835ac9
║  b118ea692e1ac1508dca26b230799c44acb5003040b9b5017315194f406a179953d05dc5b89d6bd1c488db920123dc50e807f75355c6308903ef5ae250b5f3b5
║  7f1962f2e285ac8159953d127a93ca3b6c45282cba920a83d40826d836b6aeb0b100aadafa2d7e8350cdfb12615d2d4d1973941066a18c9d3ae1fd21a2886280
║  86b3e7aa97c754f04417572df145f22a9137e3c00fd1ff6c2b8f769723cb417339c351e5e8a18b13320dac2e3cb6d514c34b1cb9916ade831cd59a65d0fa3a21
║  efb31ff696db401070808f684f0ab5071feb76efaf188107b0224f102368e78d186e29b1b38922d501acd7335df909fce8fb6c76ec9f466cefacc12e79981fe7
║  3a6ccb8b6422d9dcfa3f3ea98dddb0ba5f100e062d4a674e1f425e24819ff72d398f27d0a6dcf5bf64c32d81cb6eeece89399349b7d9a1ce8689a9b3b19dd77b
║  889f5c3f81b7c21e6502bd6445b7628c796d561cd2324bbd2cf16ad56f7eb144ee9c4c4559ce685f00a84e4b6b059f3c923d15e0abf6fa514ac2c76e3e594e17
║  d1d29ecc6b88378c7dd4de2b0fd9f4aa9447ef84a24bec466f4d6c1c0aa13e9bd4d936678e5ff1643a609255dc8d6c16a10c3cbbaaed7221f674c770fd49bc7a
║  245fd983b2ff7d0b9360b1aba93dbbf529f72a65d62d66cf22c69bc855d6150280b3b37483e7e3f8f76013dc3407b15d5782216ae0cea88db7fadb42df96c524
║  eb09e8582dcc0ef7d2c85df9852faeb312a2604c02815b35211fc5fe2f33625345a480ee6a3eee6cd3f5e0a9d580760eee2399ab5f59f1b6225af4c138e87554
║  42bfa06f0a3296ce65e701f701505636191929be07b65a3359727eb4aacf3b0df788cd29a15a30842a5767737aed328b4718c4eb146e127ab9fca0333a38472b
║  704f2d3e142c185f2fc131e99c8103695e1d88aa66b29612235a9522b35e47ec02ab5cfe7b624543c1e040868bb1dd74374f07ca7b2c99e739e367948878e066
║  983c81aebabae00e886a781b0167e01d8107524e6a9dcfb7f52d0e062a5dadaee55c204ac2cac21b02639f648c6d863b08a0d672f03f164571c05f56db9eb82f
║  2ea1d0c7cc7ffc8589563be8538c104384afd7975baa44b8b33cb0dd26075b7614bf458826727fdf334010d163044dc73f8ed9c18278343220bc2ee4377b1a41
║  9f56221571fcdadf29f03599e73b7e9ea8847a744ee1bf4829566d49248a8c8b66970a49035d9bfca39c9d070674d0851b5f6b0a47e7247dd6fa93b58faf13f8
║  c49c0ad4aaebf18fca282c94eefafae0a5bcca2270add004058b0470bf8dbd1017b91d04d612ea9096c7ffb7bebd2a9d58c012aa2467bee32675ae394ea002e4
║  34b1d08ef09ec3eed078c06e0badea674e50c5c8f624241fc89e376f364d904704e335b17a5e95a6765c5491863b524bfe528c066829245e7b43327960d12dda
║  6bf039eadf01515b33144c0439a6ef7fb349381c5e98cc3fed0e90d8f0d1890188f2d03f0b9e892b7f42ae023c36cfe0a016018fb98197d1b9b0e739fdd61f71
║  8783debb6c6b7464ab4f4c47de555b5226fea2f6ae7392783a4dec76913aaf24362aadf23e9a6ac3e12b444ee1c06e6eb1baa5d6da07e4da227910b30e3e30f3
║  170aa6b2760eefa6e932c5291d95f5358d85d39002e762f265aa545fa272502cf09510e48a19a94969c7927556f807091a5422d37b59fa4a155a99936ce389f3
║  d18bb5b54937cb66bb3c22418c743f1f1c2a922b6d7371b2bb30ac5e9017a3b5e378a5ecdc5249557a966888a6e1ab06828c80a40d4e5bab1d9040198ca5b3ec
║  aaf59f85389c67ff599d14c5eb3a119955255465711a16115dac6adfb891d5ae88443982c5b7dc7ba06e7c609acd7014e83d536019c132d527d86d17ae8c2fa4
║  dd4174369f4faa2bc2edbbd0d2357b7284bd44fc8b7de0d75c3a85c9cd1957bc28f9266ac885f6176bd9330e6ef19bdc78c4d1caa19d2888118db480ae3a2a39
║  f1028f0408b815266e5301d493f24d8423927714efaada3fd665bf2cc3777e34730dbc5de45a9876f223ae29a3d89d04ffbbb8e8bfc0e347dee210f9863b3598
║  1404b8faad1323afbf0957c55631d7af14faf0e2935b3542d25a2b1b110648e9d2bf499129993a68c7f56ca9d315f57497a0edccd25b366ef7b63ccaf0ae1c8a
║  3bf8d922ba7234ed84c660ac9359b544e79e6758081d94a755290ae72ba112aaa62768b7826b42ac8f356795fba5eda670f324549f15688143e492c2d4e2681a
║  ce3b9e80c5c3d383bc5122ca277ff09adba67432b21697fbf138781c0879542e59b176fdfecdf1f0f45b8a3ea607a28be26d2dcd2ec7ef8fb79070f61c7d84a6
║  46a1b1f1de9eeebf79fd336cde10f6ad93a5e07bdbd3d7719ffc05e7f8508ec5b981f3767f87a54be214bef6fdcfbf8b9b664c6592295d02742e374bc6371bc6
║  a2fea9140a12411e6d18a42cc138d2e82bd2067c444c29713ce407c68713c0e285856dbc3e660fa50520765e60bc90b89eb4b7f6bb78c4c324ff7849c420afa5
║  2872b3dbe7cfa0acb37d4226d4434cf826bb2e08e70c5a66ac3998c9b21f292ee4caee0e6e6f70ac3aefc3b2640b8c9467f9bd083ce25f16576a4d668e8c28d2
║  3622a5de8ec836ceb6c1eb90b17a6d282a04d1e8ffc26db7f4a34d5b3beb9cae050581efc862b8699e3ec1c801b967f2049e811d4d6eed1248bcaabde1ebe8f3
║  cea9db7f05a23e0ab4d119e1473636399a3327ad6eca1717f16a40b4e9759cef08049fe10b5bfd30cbee56d686d7b57d21e1e2f95dba2e2c710871885987cefa
║  44f4f568821d0cf510187871c6df8cf5b93f868e34235b43c81e7cfee029ecb70d73252dab94d8155a9d371aa0c45ad241cb35fb7c752d8c978475059a4f4826
║  dde53cb6a7c6286fb8f6986d4b0d48bffa12d0beb0e41015661cdab8743e65a4f71048e4b7601a2e8a7c02391d065d824e4e4a890312a21ba9162b07b6e92bee
║  ebb506883c92862ade1aab8a3d0a857ef08744fd317b7f7772983b6e2b6a32f1e9d4b87050c6a536029b97a90726162b956f593039909f2ed64792c5b2a55987
║  3a65945b87559a1a2651c112af0a3bd237bf3abd1ab5fd0169210346dcdbc1acc04874bfb862a35760d3207bac789147c9364c9347c2918e008622c58219ad97
║  4f99de2ca4208a4b974b491e051816af9ff077f4c72a64d5038b6835d007a5b3b60051dd03e6ecf276fe77cd0589045d6b7845587312d2916308a38db777b555
║  d3ef7701486feb5c05c27ae65309685f55cb692ef0d2e08e4ba319f5bfaf8612f5ae4ea7b8d21d6d7e7f9df7cf0dfd2cf16a09e896596d497129acfc118cd5c9
║  8fd5af927fcab43b10b607ddb0d50e453529ad934c2491b9938889e30846a6699b8b60e122af19517e8e67cf4d3f6dcf70d39aec766d103abf98e5a7989c17f9
║  11000931e65af12f752195eda13fea29b739b8881cd2a2d450414ec71e575944202265fa8bb196739c7fd6d585587c2a65dbe1246eee666c3dc847d807184d63
║  0528ff4b25daf22be218bb47ca626c0d473f2a2410a4385bc66909c83769428d9fa3bc379dcf74b5dd15196e8fe855c1286d746899d5de88c084947dd6202959
║  b58485ee78d7b166a812691be7b8d01e247153d763f5932434f125ee2ec7227b0713764851f56ad56f2a2beee6b1225e89db888fac4bbc00f733f2030d3023aa
║  46ed7d55d9e1762645ec2900df9d1abf2577b751d4c050a4812c8ed5d5a1b5b217764f678128b97613aa539bc126190f7996e7b8b18531b0817f97f0948c931c
║  eba3ef0d54df3715b145959f4a59f6c23497b2300b79312ba5d09dc6d4f3c05ec9498878ccd1ab881d74078a05da94546c72c0969114272757270359c3b612ba
║  fb617a221e428ec32611ecd9790a4165ed00c64520c6c39c9f2d55fab003a3db1df7b9a0a201254089423eb6231d77117a53544c23b49978d76139e71d3cbfb6
║  0153e1eea583cd2934f9fccda835e4c7df31d36ee9f6729710cd5bb0f44cb65623362a98e07789d24385e2dc5267c899e14319e13c4686c123bafbc66adaddb4
║  4e4ea0b474d30be3695c39e8ebfd5b62bb1379aff49e437d65a453f72cc30f75a000beb732f3aafc3575a46bcd8e0896ce431978daf6477d349712dc85ee7b8a
║  e47c688bc8cc1bcca6d4805e03f51d562ebb55055c76b5e7eeea341af676611a697c6b43ddf34ad81b8ae36a95e40a4f46ed24b12552eae90becd5450937a188
║  171f364c5bbef2fcb9cb020a3c5a5f868990a4ea00192438485e8ae5f903299ab8e2f20e26808a92a3dd23377176aaedfb3e6e7d98f2f3000000000000000000
║  0000000000000000000000080a141d232a3137
╚═══ 1 ═══╝
```
