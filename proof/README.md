# Tamgarun: the proofs

EasyCrypt proofs that functions of `../src/primitives.uagl` are functionally correct with respect to
machine-readable specifications of FIPS 180-4, FIPS 202, FIPS 203 and FIPS 204.

- ML-KEM-512, ML-KEM-768 and ML-KEM-1024, complete: 91 functions, from Keccak-f[1600] to the 30
  functions of the exported API
- ML-DSA-87 and ML-DSA-65, complete: 84 and 70 functions, from the modular arithmetic and the NTT to
  `ML-DSA.KeyGen_internal`, `ML-DSA.Sign_internal` and `ML-DSA.Verify_internal`, and for ML-DSA-87 the exported functions for
  `ML-DSA.Sign`, `ML-DSA.Verify`, `HashML-DSA.Sign` and `HashML-DSA.Verify`
- SHA-512: 10 functions
- 2,441 lemmas and theorems in 43,354 lines; no `admit`, no axiom of its own
- The AArch64 assembly of every function is compared with the program that is proved
- The library file is rebuilt from the source byte for byte, with three implementations of the assembler

`tools/uagl2ec.py` translates the UAGL source into EasyCrypt programs (`extracted/`). The files in
`proofs/` and `mldsa/proofs/` relate these programs to the specifications: those of libjade for FIPS 202, FIPS 203 and
the internal algorithms of FIPS 204, and two written here, `theories/SHA512_Spec.ec` for FIPS 180-4 and
`mldsa/spec/MLDSA87_External.ec` for Algorithms 2 to 5 of FIPS 204. `tools/uaglct.py` checks the
assembly of ML-KEM, ML-DSA and SHA-512 for branches, addresses, divisions and shift amounts that depend on a secret.

| Statement | Established by |
|---|---|
| each of the 255 programs computes the function of its standard | EasyCrypt: 206 files, 2,441 lemmas and theorems |
| these programs are the functions of the UAGL source, and the assembly performs the same operations | `tools/uagl2ec.py` |
| the library is this assembly | `../rebuild.sh`, byte for byte |
| in ML-KEM, ML-DSA and SHA-512 no branch, address, division or shift amount depends on a secret, apart from the values listed in `STATUS.md` | `tools/uaglct.py` |
| results on a Galaxy S23 Ultra, on Cortex-A53 and Cortex-A73, in AArch64 emulation and on x86-64 | runs of official test vectors and random inputs, `EVIDENCE.md` |

| Document | Content |
|---|---|
| `STATUS.md` | what is proved, what tools check, what comes next |
| `EVIDENCE.md` | versions, result of the check, fault controls |
| `logs/check-2026-12-28.txt` | result of each of the 206 files for this repository |
| `logs/check.txt` | complete output of the clean check of stage 24 |
| `AXIOMS.txt` | every axiom in the environment of the proofs |
| `SHA256SUMS` | hash of every file in this folder |

## Check

Versions: EasyCrypt 98ea602, Why3 1.9.0, Z3 4.8.12, CVC5 1.1.2, OCaml 4.14.1. Ubuntu 24.04 has these versions of Z3, CVC5 and OCaml.

```sh
sudo apt install opam z3 cvc5 libgmp-dev libmpfr-dev pkg-config
opam init --bare -n --disable-sandboxing
opam switch create ec ocaml-system && eval $(opam env --switch=ec)
git clone https://github.com/EasyCrypt/easycrypt.git && git -C easycrypt checkout 98ea602
opam pin add -n easycrypt ./easycrypt && opam install easycrypt
easycrypt why3config

sha256sum -c SHA256SUMS
sh check.sh
```

`check.sh` extracts the programs from `../src/primitives.uagl`, compares them with `../asm/primitives.s`, runs the constant-time check and compiles the 206
EasyCrypt files one by one. It takes about 110 minutes on two cores. Another source and assembly can
be given as arguments: `sh check.sh SOURCE.uagl ASSEMBLY.s`.

```sh
sh ../rebuild.sh
```

rebuilds the library from the source and compares every step. The UAGL assembler in Rust, in Python and in C, each
followed by GNU `as`, gives the same `primitives.o`, which is the only member of `build/libtamgarun.a`; its hash is in
`../asm/primitives.o.sha256`. LLVM gives the same code, data and relocations.
The theorems therefore apply to an identified library file.

## Files

| Path | Content |
|---|---|
| `../src/primitives.uagl` | UAGL source |
| `../assembler/` | UAGL assembler in Rust, in Python and in C |
| `../asm/primitives.s` | its output for the source |
| `../rebuild.sh` | rebuilds the library from the source and compares each step |
| `tools/uagl2ec.py` | extractor and comparison with the assembly |
| `tools/uaglct.py` | static constant-time check |
| `theories/UAGL_Sem.ec` | meaning of the UAGL operators |
| `theories/SHA512_Spec.ec`, `theories/Array80.ec` | specification of SHA-512; arrays of 80 words |
| `extracted/` | generated programs: `UKeccak`, `UMlkem`, `USponge`, `UMlkemGen`, `UMlkemKem`, `UMlkem512`, `UMlkem768`, `UMlkem1024`, `USha512` |
| `proofs/` | proofs for ML-KEM, SHA-3, SHAKE and SHA-512; `UAGL_Lib.ec` holds the lemmas on words, memory, frames and bit streams that all proofs share; the proofs of ML-DSA also use `Keccakf1600_UAGL_Proof.ec`, `Sponge_UAGL_Proof.ec`, `Sha512_UAGL_Proof.ec` and `Sha512Digest_UAGL_Proof.ec` |
| `mldsa/` | ML-DSA: `extracted/` (`UMldsa87`, `UMldsa65`, `UMldsa87Gen`, `UMldsa65Gen`, `UMldsa87Enc`, `UMldsa65Enc`, `UMldsa87Kg`, `UMldsa65Kg`, `UMldsa87Sign`, `UMldsa65Sign`, `UMldsa87Vf`, `UMldsa65Vf`, `UMldsa87Api`), `spec/` with the external algorithms of FIPS 204, `proofs/`, `vendor/libjade/spec/` with the FIPS 204 specification files in use. It has its own `easycrypt.project`, because libjade uses the same theory names for both standards |
| `vendor/jasmin-eclib/` | word, memory and array theories of Jasmin v2026.09.0, MIT |
| `vendor/libjade/` | specifications and theories of formosa-libjade `c9d8d29`, CC0-1.0 or Apache-2.0. In `mlkem/spec/properties/`, `NttRing.ec`, `Compress.ec` and `EncDec.ec` are line ranges of libjade's `Correctness.ec`, `MLKEMLib.ec` and `EncDecCorrectness.ec`; each file states its ranges. Two files have changed proof lines, 4 in all: lines 385, 412 and 414 of `mldsa/vendor/libjade/spec/Serialization.ec` and line 827 of `mldsa/vendor/libjade/spec/properties/ZqRounding.eca`. The original lines pass with Z3 4.13.4 and CVC5 1.3.1, the versions libjade uses; with Z3 4.8.12 and CVC5 1.1.2, used here, lines 385, 414 and 827 fail and line 412 depends on the load of the machine. Original text, changed text and the result of each: `EVIDENCE.md`, "Conditions for the two sets of proofs". No statement or definition is changed. All other files are unchanged |

## Theorems

### Notation

q = 3329 and R = 2^16. `x ≡ y` is congruence mod q. The operators come from the specification files:

- `Spec/Rq.ec`, `Spec/VecMat.ec`: `ntt`, `invntt`, `basemul`, `ntt_dotp`, `dotpw`, and `&*`, the
  product in Z_q[X]/(X^256 + 1)
- `Spec/Serialization.ec`: `encode12`, `decode12`, `encode1`, `decode1` are `ByteEncode_d` and
  `ByteDecode_d`; the suffix `_vec` means 384k bytes; `encode_poly`, `decode_poly` use d = d_v;
  `encode_vec`, `decode_vec` use d = d_u and k polynomials
- `Spec/GFq.ec`: `Compress`, `Decompress`
- `Spec/Sampling.ec`: `SamplePolyCBD`, `SampleNTT`; `Spec/Symmetric.ec`: `PRF` (SHAKE256), XOF (SHAKE128)
- `CryptoSpecs/Keccak1600_Spec.ec`: `SHA3_256`, `SHA3_512`, `SHAKE256`, `KECCAK1600` on bytes; the
  same file proves them equal to the bit-level definitions of FIPS 202
- `Spec/KPKE.ec`, `Spec/MLKEM.ec`: the algorithms of FIPS 203

Encodings: ek = t̂ ‖ ρ (384k + 32 bytes), dk = ŝ ‖ ek ‖ H(ek) ‖ z (768k + 96 bytes),
c = c₁ ‖ c₂ (32(d_u k + d_v) bytes).

### Form

| Name | Statement |
|---|---|
| `_h` | Hoare triple |
| `_ll` | termination on every input |
| `_ph`, `_spec` of vector functions | both, with probability 1 |
| `cbd_spec`, `gen_matrix_spec`, `indcpa_*_spec`, `*_internal_spec`, API theorems | `equiv` with the procedure of the specification |

The theorem of every function that writes memory also states two facts. Bytes outside its output
region, its stack range and its global objects do not change. Every index and offset lies inside the region it belongs to.
All theorems assume that a region does not wrap around 2^64.

An `equiv` states that both programs terminate on the same inputs with the same result. Termination of
matrix sampling depends on the output of SHAKE128; the theorems of `mlkem_gen_matrix` and its callers are of
this form.

"Frame n" below means: the range [sp − n, sp) is disjoint from the regions of the pointers, and n ≤ sp.
It includes the modelled frames of all callees.

### Keccak, SHA-3, SHAKE

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `keccak_f1600` | `uagl_keccak_f1600_h`, `_spec` | the FIPS 202 permutation on 25 lanes; `equiv` with the imperative specification of libjade | |
| `rol64` | `rol64_h` | a rotated left by n bits | n < 64 |
| `load64_le`, `store64_le` | `load64_le_h`, `store64_le_h` | little-endian load and store of 8 bytes | |
| `keccak_state_init` | `state_init_h` | the 200 bytes of s are zero | |
| `keccak_absorb_block` | `absorb_block_ph` | s = f(s ⊕ block), f = Keccak-f[1600] | 8 divides the rate, rate ≤ 200 |
| `keccak_squeeze_block` | `squeeze_block_h` | out = first rate bytes of s; s = f(s) | same |
| `keccak_xof_absorb` | `xof_absorb_h` | state after l → state after l ‖ data; returns \|l ‖ data\| mod rate | \|data\| < 2^32 |
| `keccak_xof_finalize` | `xof_finalize_h` | s = f(`ABSORB1600`(0x1F, rate, l)) | |
| `shake128_init`, `_absorb`, `_finalize`, `_squeezeblock` | `shake128_*_h` | steps of SHAKE128, rate 168; each call returns the next 168 bytes | |
| `shake256_init`, `_absorb`, `_finalize`, `_squeeze` | `shake256_*_h` | steps of SHAKE256, rate 136; successive calls of `_squeeze` continue the output | outlen < 2^32 |
| `shake256` | `shake256_ph` | out = `SHAKE256`(in, outlen) | inlen, outlen < 2^32; frame 400 |
| `mlkem_shake256_2` | `shake256_2_ph` | out = `SHAKE256`(in1 ‖ in2, outlen) | lengths < 2^32; frame 432 |
| `mlkem_sha3_core` | `sha3_core_h` | out = `KECCAK1600`(rate, data, 0x06, outlen) | outlen ≤ rate ≤ 144, 8 \| outlen; frame 240 |
| `mlkem_sha3_256`, `mlkem_sha3_512` | `sha3_256_ph`, `sha3_512_ph` | out = `SHA3_256`(data), `SHA3_512`(data) | len < 2^32; frame 496 |

### Arithmetic and NTT

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `mlkem_mont_reduce` | `mont_reduce_h`, `mont_int_cong`, `mont_int_bnd` | r ≡ a·R⁻¹, −q < r < q | \|a\| ≤ 2^62; for the range −2^15·q ≤ a < 2^15·q |
| `mlkem_barrett` | `barrett_h`, `barrett_cong`, `barrett_bnd` | r ≡ a, \|r\| ≤ 1664 | \|a\| < 2^40; for the range \|a\| ≤ 74902 |
| `mlkem_fqmul` | `fqmul_h` | r ≡ a·b·R⁻¹ | \|a\|, \|b\| ≤ 2^31 |
| `mlkem_poly_reduce` | `poly_reduce_h` | r[i] ← barrett(r[i]) | |
| `mlkem_poly_tomont` | `poly_tomont_h`, `tomont_cong` | r[i] ≡ r[i]·R | |
| `mlkem_poly_ntt` | `uagl_poly_ntt_h` | r = `ntt`(r), \|r[i]\| ≤ 1664 | \|r[i]\| ≤ 45561 |
| `mlkem_poly_invntt` | `uagl_poly_invntt_spec_h` | r = `invntt`(r)·R, \|r[i]\| < q | \|r[i]\| ≤ 32767 |
| `mlkem_poly_add`, `_sub` | `uagl_poly_add_h`, `uagl_poly_sub_h` | r[i] = a[i] ± b[i] | the result fits INT32 |
| `mlkem_basemul` | `basemul_h` | acc = 0: r[o] and r[o + 1] = the Montgomery product of the coefficients o and o + 1 of a and b with the factor zeta; acc ≠ 0: the product is added to them | \|a[i]·b[j]\| < 2^15·q, \|zeta\| ≤ 1664 |
| `mlkem_poly_basemul` | `uagl_poly_basemul_h` | acc = 0: r = `basemul`(a, b)·R⁻¹; acc ≠ 0: r = r + `basemul`(a, b)·R⁻¹ | \|a[i]·b[j]\| < 2^15·q; for acc ≠ 0 \|r[i]\| ≤ 2^31 − 6657 |

### Vectors, encoding, compression, sampling

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `mlkem_polyvec_ntt`, `_invntt`, `_reduce`, `_add` | `polyvec_ntt_spec`, `polyvec_invntt_spec`, `polyvec_reduce_spec`, `polyvec_add_spec` | the result above for each of k polynomials; stated with `nttv`, `invnttv`, `+` | as above per polynomial; for `_reduce` \|r[i]\| ≤ 74902 |
| `mlkem_polyvec_basemul_acc` | `polyvec_basemul_acc_h` | r = Σᵢ `basemul`(aᵢ, bᵢ)·R⁻¹, \|r[j]\| ≤ 1664 | 1 ≤ k ≤ 11, \|aᵢ[j]·bᵢ[l]\| < 2^15·q |
| `mlkem_poly_tobytes` | `poly_tobytes_ph` | r = `encode12`(a mod q) | −q ≤ a[i] < 2q |
| `mlkem_poly_frombytes` | `poly_frombytes_ph` | r[i] = `decode12`(a)[i], 0 ≤ r[i] < 4096 | |
| `mlkem_poly_frommsg` | `poly_frommsg_ph` | r = `Decompress`₁(`decode1`(msg)), 0 ≤ r[i] ≤ 1665 | |
| `mlkem_poly_tomsg` | `poly_tomsg_ph` | msg = `encode1`(`Compress`₁(a)) | −q ≤ a[i] < q |
| `mlkem_polyvec_tobytes` | `polyvec_tobytes_spec` | r = `encode12_vec`(a mod q) | −q ≤ aᵢ[j] < 2q |
| `mlkem_polyvec_frombytes` | `polyvec_frombytes_spec` | rᵢ[j] = `decode12_vec`(a)[256i + j] | |
| `mlkem_poly_compress` | `poly_compress_ph`, `poly_compress_spec` | r = `ByteEncode`_d(`Compress`_d(a)) | d ∈ {4, 5, 10, 11}, −q ≤ a[i] < q |
| `mlkem_poly_decompress` | `poly_decompress_ph`, `poly_decompress_spec` | r = `Decompress`_d(`ByteDecode`_d(a)), 0 ≤ r[i] < q | 1 ≤ d ≤ 11 |
| `mlkem_polyvec_compress` | `polyvec_compress_h`, `polyvec_compress_spec` | r = `encode_vec`(`Compress`_d(a)) | d ∈ {4, 5, 10, 11}, −q ≤ aᵢ[j] < q |
| `mlkem_polyvec_decompress` | `polyvec_decompress_h`, `polyvec_decompress_spec` | r = `Decompress`_d(`decode_vec`(a)), 0 ≤ rᵢ[j] < q | 1 ≤ d ≤ 11 |
| `mlkem_cbd` | `cbd_ph`, `cbd_spec` | r = `SamplePolyCBD`_η(buf), \|r[i]\| ≤ η | η ∈ {2, 3} |
| `mlkem_gen_matrix` | `gen_matrix_spec` | polynomial i·k + j of a = `SampleNTT`(ρ ‖ j ‖ i), or `SampleNTT`(ρ ‖ i ‖ j) for transposed ≠ 0; 0 ≤ coefficient < q; any k | frame 736 |
| `mlkem_getnoise` | `getnoise_ph` | r = `SamplePolyCBD`_η(`PRF`_η(seed, nonce)), \|r[i]\| ≤ η | η ∈ {2, 3}; frame 688 |

### K-PKE, ML-KEM, exported API

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `mlkem_verify` | `verify_ph` | 0 if the n bytes are equal, else 1; memory unchanged | n < 2^32 |
| `mlkem_cmov` | `cmov_ph` | cnd = 0: dst = src; cnd = 1: dst unchanged | n < 2^32; dst and src disjoint |
| `mlkem_indcpa_keypair` | `indcpa_keypair_spec` | (ek, ŝ) = `KPKE.keygen`(d) | pk and sk disjoint; frame 29648 |
| `mlkem_indcpa_enc` | `indcpa_enc_spec` | c = `KPKE.encrypt`(ek, m, r) | frame 36736 |
| `mlkem_indcpa_dec` | `indcpa_dec_spec`, `indcpa_dec_ph` | m = `KPKE.decrypt`(ŝ, c) | frame 11344 |
| `mlkem_check_pk` | `check_pk_ph` | 0 if `check_ek`(ek), else −1 (FIPS 203, Section 7.2) | frame 5680 |
| `mlkem_check_sk` | `check_sk_ph` | 0 if `check_dk`(dk), else −1 (FIPS 203, Section 7.3) | frame 608 |
| `mlkem_keypair_internal` | `keypair_internal_spec` | (ek, dk) = `MLKEM.keygen_internal`(d, z), returns 0 | pk, sk, coins pairwise disjoint; frame 29760 |
| `mlkem_enc_internal` | `enc_internal_spec` | (c, K) = `MLKEM.encaps_derand`(ek, m); if `check_ek` fails: c = 0, K = 0, returns −1 | ct and ss disjoint; frame 36992 |
| `mlkem_dec_internal` | `dec_internal_spec` | K = `MLKEM.decaps`(c, dk), with implicit rejection K = J(z ‖ c); if `check_dk` fails: K = 0, returns −1 | frame 38592 |
| `jade_kem_mlkem_mlkemN_aarch64_uagl_*`, N = 512, 768, 1024 | `jade_keypair_derand`, `jade_enc_derand`, `jade_dec`, `jade_check_pk`, `jade_check_sk` in `MlkemN_UAGL_Proof.ec` | the five results above with the parameters of N | frame 29808, 37056, 38640, 5712, 640 |
| `mlkemN_*` | `mlkem_keypair_derand`, `mlkem_enc_derand`, `mlkem_dec`, `mlkem_check_pk`, `mlkem_check_sk` in the same files | the same | frame 29856, 37120, 38688, 5744, 672 |

In the K-PKE, KEM and API theorems, (k, η₁, d_u, d_v) is one of the three parameter sets of FIPS 203.
The `_spec` theorems of the vector functions are instantiated for k = 2, 3, 4; in the `_h` theorems k is general.

### Overlap of regions

An output region equals an input region or is disjoint from it. In `polyvec_basemul_acc` and in the
encoding and compression functions, the output is disjoint from the inputs. In the product sequences,
a and b are disjoint. For `shake256`, `mlkem_shake256_2`, `mlkem_sha3_core`, `mlkem_sha3_256` and
`mlkem_sha3_512` the output may overlap the inputs. In the other sponge functions, state, buffer, input
and output are pairwise disjoint.

### Sequences of calls

| Sequence | Theorem | Result |
|---|---|---|
| `poly_ntt a`; `poly_ntt b`; `poly_basemul r a b 0`; `poly_invntt r` | `uagl_mul_h` | r = a `&*` b |
| `polyvec_basemul_acc r a b k`; `poly_tomont r` | `dot_hat_spec` | r = `ntt_dotp` a b |
| `polyvec_basemul_acc r a b k`; `poly_invntt r` | `dot_inv_spec` | r = `invntt` (`ntt_dotp` a b) |
| `polyvec_ntt a k`; `polyvec_ntt b k`; `polyvec_basemul_acc r a b k`; `poly_invntt r` | `dot_ring_spec` | r = `dotpw` a b |
| `polyvec_frombytes p a k`; `polyvec_tobytes b p k` | `recode_spec`, `modulus_check` | b = `encode12_vec`(`decode12_vec`(a) mod q); b = a iff every value is < q (FIPS 203, Section 7.2) |

Round trips: `encode1`(`Compress`₁(`Decompress`₁(`decode1` m))) = m (`msg_roundtrip`);
`decode12`(`encode12` p) = p for p ∈ Z_q^256 (`dec12_enc12`); `Compress`_d(`Decompress`_d(y)) = y for
1 ≤ d ≤ 11 and 0 ≤ y < 2^d (`compressK`); decompressing and recompressing a ciphertext returns the same
bytes (`recompress_poly`, `recompress_vec`).

Tables: `KECCAK_RC` = `rc_spec`, `KECCAK_ROT` = `rhotates` (`rc_eq`, `rot_eq`);
`mlkem_zetas[m]` ≡ 17^br7(m)·R for all 128 entries (`zetas_ok`).

### ML-DSA: arithmetic, NTT, polynomials, vectors

q = 8380417 and R = 2^32 in this section. The operators come from `mldsa/vendor/libjade/spec/`: `ntt`, `invntt`,
`basemul` and `&*`, the product in Z_q[X]/(X^256 + 1), from `Rq.ec`; `lifts_wpoly` reads 256 INT32 values in Z_q,
`liftm_wpoly` = R · `lifts_wpoly`.

The theorems name the ML-DSA-87 functions. Each ML-DSA-65 function is proved equivalent to the one of the same name
without the prefix `mldsa65_` (`*_65`). The vector functions of both sets are equivalent to one loop with the length as an
argument (`VG`); k = 8, l = 7 and k = 6, l = 5.

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `montgomery_reduce` | `mont_h`, `mont_zq` | r ≡ a·R⁻¹, −q < r < q | \|a\| ≤ 2^62; for the range −2^31·q ≤ a < 2^31·q |
| `reduce32` | `reduce32_h`, `reduce32_zq` | r ≡ a, −6283009 ≤ r ≤ 6283008 | |
| `caddq` | `caddq_h`, `caddq_zq` | r = a mod q in [0, q) | for the range −q ≤ a < q |
| `freeze` | `freeze_h`, `freeze_zq` | r = a mod q in [0, q) | |
| `ntt`, `poly_ntt` | `uagl_ntt_ph`, `poly_ntt_h` | a = `ntt`(a), \|a[i]\| ≤ B + 8q | \|a[i]\| ≤ B, B + 8q < 2^31 |
| `invntt_tomont`, `poly_invntt_tomont` | `uagl_invntt_ph`, `poly_invntt_h` | a = `invntt`(a)·R, \|a[i]\| ≤ 4211197 | \|a[i]\| < 2^23 |
| `poly_zero`, `poly_copy` | `poly_zero_h`, `poly_copy_h` | p = 0, c = a | |
| `poly_add`, `poly_sub` | `poly_add_h`, `poly_sub_h`, `add_lift`, `sub_lift` | c = a ± b in the ring | for the ring: the bounds of a and b add up to less than 2^31 |
| `poly_shiftl` | `poly_shiftl_h`, `shl_lift` | a = 2^13·a | for Z_q: \|a[i]\| < 2^18 |
| `poly_reduce` | `poly_reduce_h`, `red_lift` | the same element of Z_q, \|a[i]\| ≤ 6283009 | |
| `poly_caddq` | `poly_caddq_h`, `cadd_lift` | the representatives in [0, q) | −q ≤ a[i] < q |
| `poly_pointwise_montgomery` | `poly_pointwise_h`, `pw_lift` | c = `basemul`(a, b)·R⁻¹, \|c[i]\| < q | the bounds of a and b multiply to less than 2^31·q |
| `polyveck_add`, `_sub`, `_reduce`, `_caddq`, `_shiftl`, `_ntt`, `_invntt_tomont`; `polyvecl_add`, `_reduce`, `_ntt`, `_invntt_tomont` | `polyveck_*_87`, `polyveck_*_65`, `polyvecl_*_87`, `polyvecl_*_65` | the function above on each of the k or l polynomials | the one of the function above, for each polynomial |
| `polyvecl_pointwise_acc_montgomery` | `polyvecl_acc_87`, `polyvecl_acc_65` | c = Σ_i `basemul`(u_i, v_i)·R⁻¹, \|c[j]\| ≤ l(q − 1) | the same product bound; c disjoint from u and v; frame 1072 |

| Composition | Theorem | Result | Precondition |
|---|---|---|---|
| `poly_ntt a`; `poly_ntt b`; `poly_pointwise_montgomery c a b`; `poly_invntt_tomont c` | `mul_ring_ph`, `mul_ring_65_ph` | c = a `&*` b, \|c[i]\| ≤ 4211197 | \|a[i]\|, \|b[i]\| ≤ q |

### ML-DSA: rounding and hints

γ2 = (q − 1)/32 = 261888 and d = 13 in both parameter sets. The operators come from `Decompose.ec` (`Decompose`, `HighBits`,
`LowBits`, `MakeHint`, `UseHint` and their polynomial forms), from `GFq.ec` and `Rq.ec` (`Power2Round`, `infnorm_lt`). They
are used in the two instances of the complete FIPS 204 specification, `MLDSA87` (`Spec87.ec`) and `MLDSA65` (`Spec65.ec`).

In both parameter sets `decompose` and `make_hint` compute with a mask, without a branch, and each function has a proof of its own.
The theorem of ML-DSA-65 has the ending `_65`, or `_65_ph` where `_65` names the equivalence with
ML-DSA-87.

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `power2round` | `power2round_87` | (*a1, *a0) = `Power2Round`(a), 0 ≤ *a1 < 2^10, −2^12 < *a0 ≤ 2^12 | 0 ≤ a < q |
| `decompose` | `decompose_87`, `decompose_87_h` | (*a1, *a0) = `Decompose`(a), 0 ≤ *a1 ≤ 15, \|*a0\| ≤ γ2; *a1 = `HighBits`(a) on the wider range | 0 ≤ a < q; for *a1 −γ2 ≤ a < q + γ2 |
| `make_hint` | `make_hint_87` | `MakeHint`(z, r) as 0 or 1 | r and r + z in [−γ2, q + γ2); \|z\| ≤ 2^30; frame 64 |
| `use_hint` | `use_hint_87` | `UseHint`(hint ≠ 0, a) in [0, 15] | 0 ≤ a < q; frame 48 |
| `poly_power2round`, `poly_decompose` | `poly_power2round_87`, `poly_decompose_87` | the function above on 256 coefficients: `poly_Power2Round`; `poly_HighBits`, `poly_LowBits` | 0 ≤ a[i] < q; a1 and a0 disjoint; frame 64 |
| `poly_make_hint` | `poly_make_hint_87` | h = `poly_MakeHint`(a0, a1); returns the number of ones | the one of `make_hint` for each pair; frame 128 |
| `poly_use_hint` | `poly_use_hint_87` | b = `poly_UseHint`(h, a) | 0 ≤ a[i] < q, \|h[i]\| < q; frame 112 |
| `poly_chknorm` | `poly_chknorm_87` | 0 if `infnorm_lt`(a, B), else 1; memory unchanged | \|a[i]\| ≤ q − (q − 1)/8, B ≤ (q − 1)/8 |
| `polyveck_decompose` | `polyveck_decompose_87` | `poly_HighBits` and `poly_LowBits` of each of the k polynomials | 0 ≤ a[i] < q; v1 and v0 disjoint; frame 112 |
| `polyveck_make_hint` | `polyveck_make_hint_87` | `poly_MakeHint` of each pair of polynomials; returns the number of ones in all k | the one of `make_hint` for each pair; frame 192 |
| `polyveck_use_hint` | `polyveck_use_hint_87` | `poly_UseHint` of each pair of polynomials | the one of `poly_use_hint`; frame 160 |
| `polyveck_chknorm`, `polyvecl_chknorm` | `polyveck_chknorm_87`, `polyvecl_chknorm_87` | 0 if `infnorm_lt` holds for each of the k or l polynomials, else 1; memory unchanged | the one of `poly_chknorm` |

For B > (q − 1)/8, `poly_chknorm` returns 1 (`poly_chknorm_h`). The bound on a[i] admits every output of `reduce32` and
`caddq`. The range of `make_hint` covers its use in signing: with w − c·s2 in [0, q) and \|c·t0\| < γ2, which the norm check
before it establishes, z = −c·t0 and r = w − c·s2 + c·t0 satisfy the precondition (`sign_rng`).

### ML-DSA: bit packing

The operators come from `Conversion.ec` (`SimpleBitPack`, `BitPack`, `SimpleBitUnpack`, `BitUnpack`; `HintBitPack` and
`HintBitUnpack` as the procedures of `HintPackUnpack`) and `Serialization.ec` (`w1Encode`). For ML-DSA-87 η = 2 and
(k, ω) = (8, 75), for ML-DSA-65 η = 4 and (k, ω) = (6, 55); γ1 = 2^19 for both. The theorem names below are those of
ML-DSA-87; the theorem of ML-DSA-65 has the ending `_65`.

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `polyt1_pack` | `polyt1_pack_87` | r = `SimpleBitPack`(a, 2^10 − 1), 320 bytes | 0 ≤ a[i] < 2^10 |
| `polyt0_pack` | `polyt0_pack_87` | r = `BitPack`(a, 2^12 − 1, 2^12), 416 bytes | −2^12 < a[i] ≤ 2^12 |
| `polyeta_pack` | `polyeta_pack_87` | r = `BitPack`(a, η, η), 96 or 128 bytes | \|a[i]\| ≤ η |
| `polyz_pack` | `polyz_pack_87` | r = `BitPack`(a, γ1 − 1, γ1), 640 bytes | −γ1 < a[i] ≤ γ1 |
| `polyw1_pack` | `polyw1_pack_87` | r = `SimpleBitPack`(a, 15), 128 bytes | 0 ≤ a[i] ≤ 15 |
| `polyt1_unpack` | `polyt1_unpack_87` | r = `SimpleBitUnpack`(a, 2^10 − 1), 0 ≤ r[i] < 2^10 | |
| `polyt0_unpack` | `polyt0_unpack_87` | r = `BitUnpack`(a, 2^12 − 1, 2^12), −2^12 < r[i] ≤ 2^12 | |
| `polyeta_unpack` | `polyeta_unpack_87` | r = `BitUnpack`(a, η, η), −5 ≤ r[i] ≤ 2 for η = 2, −11 ≤ r[i] ≤ 4 for η = 4 | |
| `polyz_unpack` | `polyz_unpack_87` | r = `BitUnpack`(a, γ1 − 1, γ1), −γ1 < r[i] ≤ γ1 | |
| `polyveck_pack_w1` | `polyveck_pack_w1_87` | r = `w1Encode`(w1), 1024 or 768 bytes | coefficients in [0, 15] |
| `pack_h` | `pack_h_87` | r = `HintBitPack`(h), 83 or 61 bytes | coefficients 0 or 1, at most ω ones |
| `_vfy_unpack_h` | `unpack_h_87` | returns 0 and h = `HintBitUnpack`(src), or returns −1 and `HintBitUnpack`(src) = ⊥ | |

The unpacking functions have no precondition on the bytes. `_vfy_unpack_h` returns −1 for exactly the strings that the standard
rejects: a counter that decreases or exceeds ω, positions in a row that do not increase, and nonzero bytes after the last
position. The theorems for `pack_h` and `_vfy_unpack_h` are of the form `equiv`.

`polyeta_pack` and `polyeta_unpack` have different code in the two sets, `pack_h`, `_vfy_unpack_h` and `polyveck_pack_w1`
different lengths; these five are proved separately for each set. The other functions of ML-DSA-65 are proved equivalent to those of ML-DSA-87.

### ML-DSA: sampling

The operators come from `Sampling.ec` (`rejNTTPoly`, `rejBoundedPoly`, `sampleInBall`: Algorithms 30, 31 and 29 of FIPS 204 as
functions of the SHAKE output) and `Symmetric.ec` (`H_v`: SHAKE256 with 640 bytes of output). s ‖ n is the seed followed by
the nonce in two bytes, low byte first, which is `IntegerToBytes`(n, 2) (`nonce2_i2b_87`). For ML-DSA-87 η = 2, τ = 60 and the
seed of `poly_challenge` has 64 bytes; for ML-DSA-65 η = 4, τ = 49 and 48 bytes. The theorem of ML-DSA-65 has the ending `_65`.

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `stream128_init` | `stream128_87` | the state of SHAKE128 after s ‖ n, 32 seed bytes; the next block squeezed is block 0 | n < 2^16; frame 48 |
| `stream256_init` | `stream256_87` | the same with SHAKE256 and seedlen seed bytes | n < 2^16, seedlen < 2^32; frame 64 |
| `rej_uniform` | `rej_uniform_87` | returns r = min(len, m), m the number of 23-bit candidates below q in the groups of 3 bytes of buf; a[0], …, a[r − 1] are the first r of them | len ≤ 256, buflen ≤ 2^16; a and buf disjoint |
| `rej_eta` | `rej_eta_87` | the same for half bytes, low half first: t < 15 gives 2 − (t mod 5) for η = 2, t < 9 gives 4 − t for η = 4 | same |
| `poly_uniform` | `poly_uniform_87` | a = `rejNTTPoly`(s ‖ n), 0 ≤ a[i] < q | n < 2^16; frame 1360 |
| `poly_uniform_eta` | `poly_uniform_eta_87` | a = `rejBoundedPoly`(s ‖ n), \|a[i]\| ≤ η | n < 2^16; frame 624 |
| `poly_uniform_gamma1` | `poly_uniform_gamma1_87` | a = `BitUnpack`(`H_v`(s ‖ n), γ1 − 1, γ1), −γ1 < a[i] ≤ γ1 | n < 2^16; frame 1152 |
| `poly_challenge` | `poly_challenge_87` | c = `sampleInBall`(seed), c[i] ∈ {−1, 0, 1} | frame 560 |

These theorems hold with probability 1 for every seed: the rejection loops terminate. The loop variant is the number of blocks
until 256 values are accepted, or the number of bytes until an index fits. That this number is finite is proved in libjade
(`rejNTT_terminates`, `rejBounded_terminates`, `sib_terminates`): Keccak-f[1600] is a permutation, so every stream returns to a
run of zero bytes, and zero is always accepted.

The source has no separate functions for the vectors; `KeyGen`, `Sign` and `Verify` contain these loops. The entries are
linked to the operators of the specification for them, with l = 7 or 5:

| Theorem | Entry | Nonce |
|---|---|---|
| `expandA_87` | (r, s) of `expandA`(ρ) = `rejNTTPoly`(ρ ‖ n) | n = 256r + s |
| `expandS1_87`, `expandS2_87` | r of s1 and s2 in `expandS`(ρ′) = `rejBoundedPoly`(ρ′ ‖ n) | n = r and n = l + r |
| `expandMask_87` | r of `expandMask`(ρ″, κ) = `BitUnpack`(`H_v`(ρ″ ‖ n), γ1 − 1, γ1) | n = κ + r |

`rej_eta` has different code in the two sets; `poly_challenge` differs in τ and in the length of the seed. The other six
functions are the same. All sixteen theorems are proved directly. In `poly_uniform` the variable `off` is 0 in every
iteration, because 840 and 168 are multiples of 3; the copying loop for the remaining bytes never runs.

### ML-DSA: encoding of the keys

The operators come from `Serialization.ec`: `pkEncode`, `pkDecode`, `skEncode` and `skDecode`, Algorithms 22 to 25 of FIPS 204.
pk = ρ ‖ t1 has 2592 or 1952 bytes, sk = ρ ‖ K ‖ tr ‖ s1 ‖ s2 ‖ t0 has 4896 or 4032 bytes; s1, s2 and t0 start at byte 128,
800 and 1568, or 128, 768 and 1536. The theorem of ML-DSA-65 has `_65` in place of `_87`.

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `pack_pk` | `pack_pk_87`, `pack_pk_87_eq` | pk = `pkEncode`(ρ, t1) | 0 ≤ t1[i] < 2^10 |
| `unpack_pk` | `unpack_pk_87`, `unpack_pk_87_eq` | (ρ, t1) = `pkDecode`(pk), 0 ≤ t1[i] < 2^10 | |
| `pack_sk` | `pack_sk_87`, `pack_sk_87_eq` | sk = `skEncode`(ρ, K, tr, s1, s2, t0) | \|s1[i]\|, \|s2[i]\| ≤ η; −2^12 < t0[i] ≤ 2^12 |
| `unpack_sk` | `unpack_sk_87`, `unpack_sk_87_eq` | (ρ, K, tr, s1, s2, t0) = `skDecode`(sk); s1[i], s2[i] in [−5, 2] for η = 2, in [−11, 4] for η = 4; −2^12 < t0[i] ≤ 2^12 | |

The first theorem of each row states the result as a function of the input bytes and includes termination. The one with the ending
`_eq` is the `equiv` with the procedure of the specification. The unpacking functions have no precondition on the bytes, and
only their output regions change.

| Theorem | Statement | Precondition |
|---|---|---|
| `pkDE_87` | `pkDecode`(`pkEncode`(ρ, t1)) = (ρ, t1) | the range of t1 above |
| `skDE_87` | `skDecode`(`skEncode`(ρ, K, tr, s1, s2, t0)) = (ρ, K, tr, s1, s2, t0) | the ranges of s1, s2 and t0 above |

The source has no separate function for the encoding of the signature. `_mldsa87_sign_core` and `_mldsa87_verify_core` contain
it and call `polyz_pack`, `pack_h`, `polyz_unpack` and `_vfy_unpack_h`, which are proved above. `sgDE_87` below states that the decoding
inverts the encoding.

### ML-DSA: key generation

`keygen_derand` in `MLDSA.ec` is `ML-DSA.KeyGen_internal`, Algorithm 6 of FIPS 204: (ρ, ρ′, K) = H(ξ ‖ k ‖ l), Â = `ExpandA`(ρ),
(s1, s2) = `ExpandS`(ρ′), t = A·s1 + s2, (t1, t0) = `Power2Round`(t), pk = `pkEncode`(ρ, t1), tr = H(pk),
sk = `skEncode`(ρ, K, tr, s1, s2, t0). The theorem of ML-DSA-65 has `_65` in place of `_87`.

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `crypto_sign_keypair` | `crypto_sign_keypair_87`, `crypto_sign_keypair_87_eq` | (sk, pk) = `keygen_derand`(ξ) | pk and sk disjoint; frame 106240, for ML-DSA-65 67328 |
| `_dbg_keygen_step4` | `dbg_keygen_step4_87` | polynomial 0 of `_dbg_t_global` is `basemul`(`rejNTTPoly`(ρ ‖ 0), `rejBoundedPoly`(ρ′ ‖ 0))·R⁻¹, \|c[i]\| < q | the object lies outside the stack range; frame 65936, for ML-DSA-65 37264 |

The first theorem states the two keys as functions of ξ (`kpk_87`, `ksk_87`) and holds for every seed with probability 1. The one
with the ending `_eq` is the `equiv` with `keygen_derand`. ξ may overlap pk and sk.

The bounds between the steps: \|ŝ1[i]\| ≤ η + 8q after the NTT; each row of the product is at most l(q − 1) in absolute value,
`polyveck_reduce` after each row gives 6283009, which is below the limit 2^23 of the inverse NTT; the inverse NTT gives 4211197,
adding s2 keeps the sum below q, and `polyveck_caddq` then gives the representative in [0, q) that `poly_power2round` needs.

### ML-DSA: signing

`sign_derand` in `MLDSA.ec` is `ML-DSA.Sign_internal`, Algorithm 7 of FIPS 204: ρ″ = H(K ‖ rnd ‖ μ), then for κ = 0, l, 2l, …
y = `ExpandMask`(ρ″, κ), w = A·y, c~ = H(μ ‖ `w1Encode`(`HighBits`(w))), c = `SampleInBall`(c~), z = y + c·s1, the tests of
\|z\|, of \|`LowBits`(w − c·s2)\|, of \|c·t0\| and of the weight of h = `MakeHint`(−c·t0, w − c·s2 + c·t0), until an attempt
passes all four; the result is `sigEncode`(c~, z, h). libjade's procedure makes at most κ_max attempts, a parameter with
κ_max · l ≤ 2^16.

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `_mldsa87_sign_core` | `mldsa87_sign_core`, `mldsa87_sign_core_eq` | returns 0; sig = the signature of the first accepted attempt = `sign_derand`(sk, M′, rnd); every global object of the function except the matrix A is zero, the six counters included | `_sign_mu` holds μ; one of the first 9362 attempts is accepted; frame 1456 |
| `mldsa65_sign_mu` | `mldsa65_sign_mu`, `mldsa65_sign_mu_eq` | returns 0 and the signature of the first accepted attempt, or −5 if none of the first 13107 attempts is accepted | mu holds μ; frame 1472 |

In both functions μ = H(tr ‖ M′) is an input: `_mldsa87_sign_core` reads it from a global object that its callers fill, `mldsa65_sign_mu` from
its argument. The first theorem of each pair is a statement about the memory after the call and holds with probability 1. The one
with the ending `_eq` is the `equiv` with `sign_derand` for every message with that μ.

9362 and 13107 are the numbers of attempts in which κ + l − 1 stays below 2^16, the range in which FIPS 204 encodes κ + r in two
bytes. `mldsa65_sign_mu` tests κ itself and stops there; FIPS 204, Appendix C, admits any limit of at least 814. `_mldsa87_sign_core` has
no limit of its own, so its theorem has the precondition; with the 3.85 expected attempts of FIPS 204, Table 1, the probability
of 9362 rejections in a row is about 2^−4000.

sig, sk, rnd and mu may overlap each other. They are disjoint from the global objects of the function and from its stack range. No byte
outside sig, the global objects and the stack range changes.

The program is first proved equal to a sequence of steps that share its variables (`sign_split_87`), each with a theorem of its own:
`setA_87` to `setC_87` for the vectors, the matrix and ρ″, `i1_87` to `i7_87` for one attempt, `enc_87` for the encoding and `wipe_87` for
the erasing. The bounds between the steps: \|ŷ[i]\| ≤ 2^19 + 8q; each row of the product at most l(q − 1), 6283009 after `polyveck_reduce`,
4211197 after the inverse NTT, and [0, q) after `polyveck_caddq`, as `polyveck_decompose` needs; z before its reduction at most
4211197 + 2^19; every norm test sees at most 6283009, below the limit q − (q − 1)/8 of `poly_chknorm`. The function forms −c·t0 as
w − w − c·t0; the test of c·t0 before it gives the ranges that `polyveck_make_hint` needs (`hs_hrp`).

### ML-DSA: verification

`verify` in `MLDSA.ec` is `ML-DSA.Verify_internal`, Algorithm 8 of FIPS 204: (ρ, t1) = `pkDecode`(pk), (c~, z, h) = `sigDecode`(σ),
c = `SampleInBall`(c~), w′ = A·z − c·t1·2^13, w1′ = `UseHint`(h, w′). It accepts if h is well-formed, \|z\| < γ1 − β and
c~ = H(μ ‖ `w1Encode`(w1′)).

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `_mldsa87_verify_core` | `mldsa87_verify_core`, `mldsa87_verify_core_eq` | returns 0 exactly when `verify`(pk, M′, σ) accepts; else −2 for a malformed h, −3 for \|z\| ≥ γ1 − β, −1 for a different c~, tested in this order | siglen = 4627; `_vfy_mu` holds μ; frame 1456 |
| | `mldsa87_verify_core_len` | returns −1; the memory does not change | siglen ≠ 4627; nothing about the pointers |
| `mldsa65_verify_mu` | `mldsa65_verify_mu`, `mldsa65_verify_mu_eq` | the same values as above | siglen = 3309; mu holds μ; frame 1472 |
| | `mldsa65_verify_mu_len` | returns −4; the memory does not change | siglen ≠ 3309; nothing about the pointers |

The theorems hold for every byte string of the given length as signature and as public key, with probability 1. siglen is compared as a
64-bit value. sig, pk and mu may overlap each other. They are disjoint from the global objects of the function and from its stack range, and only
these two change.

`vrc_87` is the return value as a function of pk, σ and μ; `verify_87` states that `verify` accepts if and only if it is 0. The bounds
between the steps: \|ẑ[i]\| ≤ 2^19 + 8q; t1·2^13 ≤ 8380416 before its NTT; A·z − c·t1 at most (l + 1)(q − 1) in absolute value, 6283009 after
`polyveck_reduce`, 4211197 after the inverse NTT, and [0, q) after `polyveck_caddq`, as `polyveck_use_hint` needs.

A signature of the signing function is accepted:

| Theorem | Statement | Precondition |
|---|---|---|
| `sgDE_87` | `sigDecode`(`sigEncode`(c~, z, h)) = (c~, z, h) | −γ1 < z[i] ≤ γ1; the coefficients of h are 0 or 1, at most ω ones |
| `vrc_sig_87` | the return value is 0 for the public key of the seed ξ and the signature of an accepted attempt with its secret key, for every μ and rnd | |
| `mldsa87_verify_core_sig` | `_mldsa87_verify_core` returns 0 | sig is a signature that the signing function returns for sk, rnd and μ; pk and sk are the pair of `keygen_derand`(ξ); `_vfy_mu` holds the same μ |

They follow from w′ = w − c·s2 + c·t0 (`hw_gr_87`), `UseHint`(`MakeHint`(−t, x + t), x + t) = `HighBits`(x) for \|t\| < γ2 (`um_87`), and
`HighBits`(w − c·s2) = `HighBits`(w), because \|c·s2\| ≤ β and \|`LowBits`(w − c·s2)\| < γ2 − β (`hb_87`). The bound on c·s2 is `cs2_norm_bound` of
libjade. The theorems of ML-DSA-65 have `_65` in place of `_87`; the last one is `mldsa65_verify_mu_sig`.

### SHA-512

The commit of libjade used here has no EasyCrypt specification of SHA-2. `theories/SHA512_Spec.ec` is written from FIPS 180-4 for messages of whole bytes;
every definition names its section of the standard. Two files examine it without any program:

| File | Theorem | Statement |
|---|---|---|
| `Sha512Spec_Proof.ec` | `primes80P`, `K512P`, `H512P` | K₀ … K₇₉ and H⁽⁰⁾ are the first 64 bits of the fractional parts of the cube roots of the first 80 primes and of the square roots of the first 8 primes, the definition in Sections 4.2.3 and 5.3.5 |
| `Sha512Kat_Proof.ec` | `sha512_abc`, `sha512_abcdefgh` | the digests of the one-block and of the two-block example of FIPS 180-2, Appendix C; EasyCrypt recomputes every word of the schedule and every round |

| Function | Theorem | Result | Precondition |
|---|---|---|---|
| `sha512_rotr` | `rotr_ph` | `ROTR`_n(x) | 0 < n < 64 |
| `load64_be`, `store64_be` | `load64_be_h`, `store64_be_h` | load and store of 8 bytes, most significant byte first | |
| `sha512_k_init`, `sha512_init` | `k_init_h`, `init_ph` | the table `sha512_K` = K₀ … K₇₉; the state after the empty message | |
| `sha512_compress` | `compress_ph` | H⁽ⁱ⁾ = `compress`(H⁽ⁱ⁻¹⁾, block) | the table holds K₀ … K₇₉ |
| `sha512_update` | `update_ph` | state after L → state after L ‖ msg | mlen < 2^63, \|L ‖ msg\| < 2^64 |
| `sha512_final` | `final_ph` | out = `SHA512`(L) | \|L\| < 2^64; frame 352 |
| `sha512`, `sha512_oneshot` | `sha512_ph`, `sha512_oneshot_ph` | out = `SHA512`(msg) | mlen < 2^61; frame 576, 624 |

The table, 648 bytes with the flag after it, is a global object that `sha512_init` fills on every call. It is disjoint from the
state, the message, the output and the stack range; the state is disjoint from the message and from the output.

### ML-DSA: the exported functions of ML-DSA-87

libjade's `MLDSA.ec` ends with the internal algorithms. `mldsa/spec/MLDSA87_External.ec` adds Algorithms 2 to 5 of FIPS 204 as procedures
`sign`, `verify`, `hash_sign` and `hash_verify` that form M′ and call libjade's `sign_derand` and `verify`: M′ = 0 ‖ \|ctx\| ‖ ctx ‖ M, or
1 ‖ \|ctx\| ‖ ctx ‖ OID ‖ PH(M). For \|ctx\| > 255 the result is ⊥, for `hash_verify` false, as in the standard. rnd is an argument.

| Function | Theorem | Result | Frame |
|---|---|---|---|
| `_mldsa87_mu` | `mu_ph` | out = μ = H(tr ‖ hdr ‖ ctx ‖ m, 64) | |
| `_mldsa87_sha512_oidph` | `oidph_ph` | `_dsa_ph` = OID ‖ `SHA512`(m), 75 bytes | 384 |
| `mldsa87_sign_internal` | `mldsa87_sign_internal_ph`, `_eq` | returns 0; sig = `sign_derand`(sk, M′, rnd) | 1520 |
| `mldsa87_sign_mu` | `mldsa87_sign_mu_ph`, `_eq` | the same for every M′ with the given μ | 1520 |
| `mldsa87_sign_ctx` | `mldsa87_sign_ctx_ph`, `_eq` | returns 0; sig = `sign`(sk, M, ctx, rnd) | 1536 |
| `crypto_sign` | `crypto_sign_ph`, `_eq` | the same with the empty ctx | 1536 |
| `mldsa87_hash_sign_sha512` | `mldsa87_hash_sign_sha512_ph`, `_eq` | returns 0; sig = `hash_sign` for OID ‖ `SHA512`(M) | 1536 |
| `mldsa87_prehash_sign` | `mldsa87_prehash_sign_ph`, `_eq` | returns 0; sig = `hash_sign` for the given OID ‖ PH(M) | 1536 |
| `mldsa87_verify_internal` | `mldsa87_verify_internal_ph`, `_eq` | returns 0 exactly when `verify`(pk, M′, σ) of `MLDSA.ec` accepts | 1520 |
| `mldsa87_verify_mu` | `mldsa87_verify_mu_ph`, `_eq` | the same for every M′ with the given μ | 1520 |
| `mldsa87_verify_ctx` | `mldsa87_verify_ctx_ph`, `_eq` | returns 0 exactly when `verify`(pk, M, σ, ctx) accepts | 1536 |
| `crypto_verify` | `crypto_verify_ph`, `_eq` | the same with the empty ctx | 1536 |
| `mldsa87_hash_verify_sha512` | `mldsa87_hash_verify_sha512_ph`, `_eq` | returns 0 exactly when `hash_verify` accepts for OID ‖ `SHA512`(M) | 1536 |
| `mldsa87_prehash_verify` | `mldsa87_prehash_verify_ph`, `_eq` | returns 0 exactly when `hash_verify` accepts for the given OID ‖ PH(M) | 1536 |

The first theorem of each pair is a statement about the memory after the call and holds with probability 1. The one with the ending `_eq` is the
`equiv` with the procedure of the specification. The preconditions are \|ctx\| ≤ 255, every other length below 2^32, siglen = 4627, and for signing
the one of `mldsa87_sign_core`: an attempt is accepted. The signing functions also leave the secret global objects zero. The verification
functions return the values −1, −2 and −3 of `_mldsa87_verify_core`.

| Input | Theorem | Result |
|---|---|---|
| ctxlen > 255, mlen, mplen or oidphlen ≥ 2^32, siglen ≠ 4627 | `mldsa87_*_err`, `crypto_verify_err` | returns −1; the memory does not change; nothing about the pointers |
| siglen ≠ 4627 in `mldsa87_verify_mu` | `mldsa87_verify_mu_err` | returns −1; mu is copied to `_vfy_mu` before the length is tested, nothing else changes |

| Theorem | Statement |
|---|---|
| `accept_87` | a signature that a signing function returns for the secret key of the seed ξ and the string M′ is accepted for the public key of ξ and the same M′ |
| `sign_verify_ctx` | `mldsa87_sign_ctx`, then `mldsa87_verify_ctx` on the signature with the same M and ctx: both return 0; sig disjoint from M, ctx and pk |

`crypto_sign` and `crypto_verify` declare their lengths as U32 and use the low 32 bits of the registers; the theorems state this for every
64-bit value. The inputs may overlap each other, and M, ctx, mu and oidph may overlap sig. All regions are disjoint from the global
objects and from the stack range. Only sig, these objects and the stack range change; the functions with SHA-512 also write the table `sha512_K`.

### ML-DSA: overlap, termination, tables

A destination may coincide with a source, except in `polyvecl_pointwise_acc_montgomery` and in the bit packing functions,
where the two are disjoint. In `poly_uniform`, `poly_uniform_eta`, `poly_uniform_gamma1` and `poly_challenge` the output may
overlap the seed. In `pack_pk` and `pack_sk` the key is disjoint from the inputs; in `unpack_pk` and `unpack_sk` the key and the
outputs are pairwise disjoint. All vector theorems, the theorems of the rounding, hint, packing, sampling and key functions,
of key generation, of signing and of verification in the tables above, and those with the ending `_ph` or `_zq` include termination; for the others, and for those of the form
`equiv`, it is in the lemma with the ending `_ll`.

Table: `DILITHIUM_ZETAS[m]` ≡ 1753^br8(m)·R, centered, for 1 ≤ m < 256 (`zetas_ok`); entry 0 is not read. The table of
ML-DSA-65 is the same (`zetas_65`).

The bound of `reduce32` holds for every INT32 input. Its lower end −6283009 is reached at a = −2143289344; the comment
in the source, which quotes the reference C code, gives −6283008.

## Model

| UAGL | AArch64 | EasyCrypt |
|---|---|---|
| `+` `-` `*` | `ADD` `SUB` `MUL` (X) | mod 2^64 |
| `*` on two INT32 or two U32 values | `SMULL`, `UMULL` | product of the signed or unsigned low halves, 64 bits |
| `-e` | `NEG` | mod 2^64 |
| `%` | `UDIV` + `MSUB` | unsigned remainder; the dividend if the divisor is 0 |
| `/` | `UDIV` | unsigned quotient; 0 if the divisor is 0 |
| `^` `&` `\|` `~` | `EOR` `AND` `ORR` `MVN` | 64 bits |
| `<<`, `>>` (U32, U64), `>>` (INT) | `LSLV`, `LSRV`, `ASRV` | shift amount mod 64 |
| `<`, `>`, `>=` of a loop | `CMP` + `B.GE`, `B.LE`, `B.LT` | signed |
| `╱` of a loop | `CMP` + `B.EQ` | different |
| `Φ e != 0`, `Φ e == 0` | `CBZ`, `CBNZ` | |
| `Φ e == e`, `Φ e < e`, `e <= e` | `CMP` + `B.NE`, `B.GE`, `B.GT` | `<` and `<=` signed |
| `Φ e ╱ e`, `Φ e ╱ 0` | `CMP` + `B.EQ`, `CBZ` | different |
| `(c) ∧ (c)`, `▽` | successive branches, `B` | `/\`, `else` |
| table read U32 / INT32 | `LDR W` / `LDRSW` | zero / sign extension |
| `@INT32 r`: `r[i]` | `LDRSW` / `STR W`, `[Xr, Xi, LSL #2]` | `loadW32` with sign extension / `storeW32` |
| `@U8 r`: `r[i]` | `LDRB` / `STRB`, `[Xr, Xi]` | `loadW8` with zero extension / `storeW8` |
| `&a[e]` (INT32 / U8) | `ADD Xd, Xa, Xe, LSL #2` / `ADD Xd, Xa, Xe` | a + 4e / a + e mod 2^64 |
| local `b ─ U8[N]`, `b ─ INT32[N]`, `s ─ Struct` | cleared; address `ADD Xd, X29, #o` | in memory at `u_frame v_fp o`; v_fp = sp − 16 − F, F the frame size |
| the same with N not a multiple of 8 | large N: the slot is rounded up to a multiple of 8; small N: words, then `STRB WZR` for the remaining bytes | `u_zero` with the rounded size or N |
| local `a ─ Struct[N]`, used as `&a[e]` | cleared; `ADD Xd, X29, #o`, `ADD Xd, Xd, Xe, LSL #s` | `u_leas` on `u_frame v_fp o`; a struct whose only field is `Struct[K]` is K consecutive elements |
| global `g ─ Struct`, `&g ─ △ v[e]` | `.zero` in `.data`; `ADRP`, `ADD :lo12:` | in memory at the constant `a_g`, about which nothing is assumed; its place is a precondition |
| several global objects in one function | consecutive in `.data`, aligned | the address of the first is the constant, the others lie at the offsets that the extractor computes from `.data` |
| global `b ─ U8[N]`, `&b[e]` | `.zero`; `ADRP`, `ADD :lo12:`, `ADD Xd, Xd, Xe` | in memory at `a_b` + e |
| global `n ─ U32`, `n ─ e` | 8 bytes in `.data`; `LDR X`, `STR X` | `loadW64`, `storeW64` at `a_n` |
| global `t ─ U64[N]`, `t[e]` | `.zero`; `ADRP`, `ADD :lo12:`, `[Xt, Xe, LSL #3]` | `loadW64`, `storeW64` at `a_t` + 8e |
| global objects of two extracted modules, `--at` | offsets in `.data` | the address of an object is a constant of the other module plus the offset that the extractor computes from `.data` |
| INT32 local v with `&v` as an argument | `ADD Xd, X29, #o`; read with `LDRSW`, written with `STR X` | in memory at `u_frame v_fp o`; `loadW32` with sign extension, `storeW64` |
| `Φ e != 0 ═╗ … → e ◇ ╚═══ 2 ═══╝` | `MOV X0`, `B` to the return label | the rest of the function is the `else` branch |
| the same inside a loop | the same | the rest of the loop body is the `else` branch; the flag `b_done` ends the loop and skips what follows it |
| the same inside nested `Φ` blocks and loops | the same | `b_done` skips the rest of every enclosing block and ends every enclosing loop |
| `Φ a[i] >= a[j]` | the two loads, then `CMP` | the index bounds of both elements are obligations at this point |
| local `p ─ @Struct`, `p ─ q ─ △ f[e]` | address `ADD Xd, Xq, Xe, LSL #s` in the slot of p | `u_leas`; p is then used like a pointer parameter |
| `-n` | `MOVN X0, #(n-1)` | `W64.of_int (-n)` |
| `__memcpy ○ d ─ s ─ N`, `__memset ○ d ─ b ─ N` | loops of `LDRB`/`STRB`, `STRB` | `u_memcpy`, `u_memset` |
| `s ─ △ f[i]`, `s ─ △ f ─ △ g[i]` | field offset, then the load or store of the field type | `loadW64`, `loadW8`, `loadW32` and `storeW…` at `u_fld` |

Locals are 64-bit values in the model, as in the assembly, which computes them in X registers. An INT32 or S32
local is read with `LDRSW`, the signed value of its low half (`u_ldrsw`). A scalar constant is a `.quad` in
`.rodata`; the model uses its value, and the extractor compares it with the source. `&p ─ △ v[e]` and `p ─ △ v[e]` for an
array of structs are `ADD Xd, Xp, Xe, LSL #s` (`u_leas`).

`uagl2ec.py` stops at any construct outside this subset. With `--asm` it executes the assembly of every
function symbolically. Stores, calls, branches, labels and returns become a list of events whose operands
are terms over the stack slots. The kind of each right shift and of each product is read from the assembly.
Extraction stops if this list differs from the one of the source. The values of the tables and constants and
their placement in `.rodata`, and the size of the global objects, are compared as well.

## Trusted base

- EasyCrypt, Why3, Z3 and CVC5.
- The axioms in the vendored files: the word, array and memory model of Jasmin's eclib, and `prime_q` (3329 and
  8380417 are prime) in libjade's `GFq.ec` and `Parameters.ec`. `AXIOMS.txt` lists all of them: 1339 for ML-KEM, of which
  336 are instances of the array and matrix theories for the three parameter sets (`Vec512`…, `Kem512`…), and 317 more
  for ML-DSA and SHA-512, of which 280 are instances of the array and matrix theories. `kappa_max_bnd` (0 < κ_max and κ_max · l ≤ 2^16)
  is libjade's assumption on the limit κ_max of its signing procedure; the theorems `mldsa87_sign_core_eq` and `mldsa65_sign_mu_eq` and those
  of the exported signing functions with the ending `_eq` use it.
- The specification files of libjade as a reading of FIPS 202, FIPS 203 and FIPS 204, `SHA512_Spec.ec` as a reading of FIPS 180-4, and
  `MLDSA87_External.ec` as a reading of Algorithms 2 to 5 of FIPS 204.
- The definitions of `UAGL_Sem.ec` as the meaning of the instructions.
- `uagl2ec.py`: translation and symbolic execution.
- The assembler step from the `.s` file to the object code. GNU `as` 2.42 gives the delivered object, LLVM 18.1 the
  same code, data and relocations; the library of stage 24 was also built with GNU `as` 2.47 and LLVM 23.1, with the same result.
- Disjointness of the stack range from the regions of the pointers. It is a precondition of the theorems
  for functions with locals in memory. For functions that only save registers it is an assumption.

The output of the UAGL assembler is not assumed: `uagl2ec.py` compares it with the proved programs, function by function.

## Authorship

The UAGL language, its assemblers, the source, the assembly and the library are the work of Samet Doğan, the owner. The proofs,
`uagl2ec.py`, `uaglct.py` and the documents were written with an AI system (Claude) under the owner's direction.
