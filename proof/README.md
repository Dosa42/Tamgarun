# Tamgarun: the proofs

EasyCrypt proofs that functions of `../src/primitives.uagl` are functionally correct with respect to
machine-readable specifications of FIPS 180-4, FIPS 202, FIPS 203 and FIPS 204.

- ML-KEM-512, ML-KEM-768 and ML-KEM-1024, complete: 91 functions, from Keccak-f[1600] to the 30
  functions of the exported API
- ML-DSA-87 and ML-DSA-65: 84 and 70 functions, from the modular arithmetic and the NTT to
  `ML-DSA.KeyGen_internal`, `ML-DSA.Sign_internal` and `ML-DSA.Verify_internal`, and for ML-DSA-87 the exported functions for
  `ML-DSA.Sign`, `ML-DSA.Verify`, `HashML-DSA.Sign` and `HashML-DSA.Verify`. The theorems of the two signing cores do not cover
  the range check of s1 and s2: "ML-DSA: signing"
- SHA-512: 10 functions
- 2,441 lemmas and theorems in 43,354 lines; no `admit`, no axiom of its own
- The AArch64 assembly of every function is compared with the program extracted from the source
- The library file is rebuilt from the source byte for byte, with three implementations of the assembler

`tools/uagl2ec.py` translates the UAGL source into EasyCrypt programs (`extracted/`). The files in
`proofs/` and `mldsa/proofs/` relate these programs to the specifications: those of libjade for FIPS 202, FIPS 203 and
the internal algorithms of FIPS 204, and two written here, `theories/SHA512_Spec.ec` for FIPS 180-4 and
`mldsa/spec/MLDSA87_External.ec` for Algorithms 2 to 5 of FIPS 204. `tools/uaglct.py` checks the
assembly of ML-KEM, ML-DSA and SHA-512 for branches, addresses, divisions and shift amounts that depend on a secret.

| Statement | Established by |
|---|---|
| each of the 255 programs computes the function of its standard | EasyCrypt: 206 files, 2,441 lemmas and theorems |
| 253 of these programs are the functions of the UAGL source; the other two are `_mldsa87_sign_core` and `mldsa65_sign_mu` without the statements listed under "ML-DSA: signing" | `tools/uagl2ec.py`, `check.sh` |
| the assembly of each of the 255 functions performs the same operations as the source | `tools/uagl2ec.py` |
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
EasyCrypt files one by one. For the two signing cores it prints the difference between the proved program and the source. It takes about 110 minutes on two cores. Another source and assembly can
be given as arguments: `sh check.sh SOURCE.uagl ASSEMBLY.s`.

```sh
sh ../rebuild.sh
```

rebuilds the library from the source and compares every step. The UAGL assembler in Rust, in Python and in C, each
followed by GNU `as`, gives the same `primitives.o`, which is the only member of `build/libtamgarun.a`; its hash is in
`../asm/primitives.o.sha256`. LLVM gives the same code, data and relocations.
The results therefore apply to an identified library file.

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

The theorems are about the programs in `mldsa/extracted/Mldsa87Sign_UAGL.ec` and `mldsa/extracted/Mldsa65Sign_UAGL.ec`. In the source both
functions have these statements in addition, which the theorems do not cover:

- After `skDecode`, `polyvecl_chknorm` and `polyveck_chknorm` test s1 and s2. If a coefficient is outside [−η, η], the function erases s1 and s2,
  `_mldsa87_sign_core` also `_sign_mu`, and returns −1.
- `mldsa65_sign_mu` erases its global objects except the matrix, and clears the six counters, before it returns 0.

`check.sh` compares the complete functions with the assembly and prints these statements. The exported signing functions of ML-DSA-87 return the
value of `_mldsa87_sign_core`; their theorems, further below, use `mldsa87_sign_core`.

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

The output of the UAGL assembler is not assumed: `uagl2ec.py` compares it with the programs extracted from the source, function by function.

## Authorship

The UAGL language, its assemblers, the source, the assembly and the library are the work of Samet Doğan, the owner. The proofs,
`uagl2ec.py`, `uaglct.py` and the documents were written with an AI system (Claude) under the owner's direction.


```
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ README.md ◇
║  kapsam ─ 52212 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0408bbd36798b6a82e8bf775d1c99d0d4b6a648bd9e0f8fa83c52d3ec36ee870feb107ae2ccacc9899e8baa4c27cade11dbade9b72300f85646ff93945ffea0f
║
║  f614da00958c439c13f3fb526779b4623c96b5256482fec78abd71221650574bec193046400479ca889dbba06edc15313edb134ccd8dbdec3cf1037d390beaa5
║  5f01e5cceb3af52b07d4d9a82e10f3002a9173f874a8ad2f9ec7cf3d5a8faf733512cdf1c6c617a9e8083e0c9641ceee86e5521d3f998ab76ae2f23992643691
║  3d2441fa070c27ece1ab22db5f3c1e4eeb1bf55337c490ff8007eaa33e63e589fce11357ddbe207aef3f229db2c84d932b1c7bf847836ef40ea546155cff2b40
║  1fb5f92ddba46f142bf45782dc0e4f5cb2b0a3a265e73cb08078e069ea7660287b4b261b4fb67cdf9561d3edd4649374646fd1d68ee8b6650d93bf324fe102d8
║  deddb57b54d78dc23e1b543a2b743807b679845b2b9dc240a6c98375c5aa161843b2bdfbc1a7234bbf0fdad8c493041c303a2c2b8ef397f8894ac72f80946482
║  dea6ae9a9a7fecb4f6dbdb85dff00d31646c220c34971fb582b3615b4ce28d7226384a2b9f4c14668489dbea9dcb8926370cc63b7dc1796d5e00494928b11a03
║  c3689fcc49a8d4f6511f8904effcb1b88b325a55400f76e0c286318bf0d08d9088ba997d3ec6fb19f6b210ce388d45795021cc60287107d61d11f95acb7e2c18
║  e76abd6a36fe44169b4aaefc6a955bba995023eb0e2c6fe0f73cad5a3628904c8183455ca840352859697c714e8440f2963b75d1f7c522dacb3f465feeff2f07
║  15508713a6dc9e0d3e7adf98b9151ff5c88c92565f3c35e5663bd465795dc9e4b1c397d7efde6d63f741bd739aa4c4563a5c7d0a0ea0d9b71f60fcd4ff5a3b4d
║  1aa53c5e0ef4037563f86d6522202f1667dc919e7a285ade46e02192ba0442ccf7903086bd7364517b2a273ae528d26e20f138e5596dfee5e82b63e526834a4b
║  ba70964da886dce2c47cebcf1d47d6e415e13359eafe5fffeae168a902fe079672e6fe320f805b003c19c89fdfa6274fb4dab8e9e42ce9adea13b810c9596a79
║  e1972ab9f7df8c73715e365a1d387bfbdad4df9c30b0e2a9694b93011b481f065afeea2427f32cc64c3203c6bac89a72f63615d813257c2f58ee7f56ea570a83
║  507dbf858c588916ec1e552d54a8c0ed32153f7b23df7f6a7fbfe13bb2f78546c20bba912ff924ac2b321a3d9a408396fc0ac33f8b439b5ae7a9c6a11df6fc2b
║  97bf363e64d9d3ff0735784c5c8263cf4b801d949ca50f741c6fd89abc09aadcb98d82143a2daf529ef050d9a7aec2c6a42f8abb83668584196f09003d55027c
║  1226682a5f79090f9540653247af62aaa70b80b6ce3105e5a761a231bdda032c75d3a93cb374d7e0645c9f78a392752b2f05e35817152dea3234029a10670368
║  64f63562fde80f29e98ed213595b30e4a5ffa48172b63a92a1706f64f6a411f3f90094f6e844f10e571ba566a9025f493817589c014a844c82e882e61b7727ce
║  993374b764621cc862e344c8044677d58056f466ed441241864d064d11e2887f53f9fc285e8686407441d96f25316cafbbb72960e2df20e0d9c111f003a4903e
║  7fa2636042e9286af8c1857c82ea8a9481dbc517351e327ab8563a8b7d6b451f1bf38425dadaf842a559e56fb389aa698536bd5dbd94e74a71290af663472748
║  22bca13107b411bbdd92dbb12de093fb19d6a074d628b8ebecdcb0eb297193fe19c36a4fe7508d23e02a0afe5b8fa8d3664c6401e3ad6f26db908caad4f5aec3
║  42c2cf25bddb80ae1730ba55e08dd2a1864ba1b816a53d83d1148c17c805764aa55cb85ff990f7d89637e00cc2f9b6878bf261ad54feb78013d78b24cadfbc75
║  b0e62f444806e0b3b0e863d95b9b7fc190f89f59664f155a2dd1d15d718d5e44e72219e7b7f9b686ddd20b17f3499dbbff0119a344a91db36a0c3b99150a4028
║  8838f6d49289ed3c5dffc8af8d042f3c5aea61a8ba66ab3db7446b8819aa11b0d00f1f53f2e2f7f2c24779599dd6632511adaa1bc71dd5e35c5f9e392db5aa8b
║  db8bfd3bbc7990b7b179b5bfe82a8ae180b78efb18c93688a524e2f7fe7dad860f01f727310094ae99432da88ecc736ad18face2ecff8b9a8da7ec65f11cdc38
║  b8898bda519d125f7239defde25af32a7c7326fe72dae39062dc316900bec66ff86c777300b61dbb89ed9811794b7574aaa02f7b5ff9498f5fcb1db2ae11c5e9
║  e894e4118c1a982ab11e74a0d418c3c1b18aa947597f0c23ef2aee8a4661836f5233c11ad5179d5bd4990db7782dfd5f324f26939405e75d218b9adb4baa7865
║  df74ceb78967eb2a5186e7006f1e60089ef1b4f4e5888b4ec9ca9053388be2bfe6066070c80860b23a4e74ad15d85712b9879e121b636d79d169c7e3f8dbfe7f
║  32d3adc5a3425e721c6842f873fb5f9bcc0ed1f468ca3d1f89df147f71cc4ba3a9f731c3c847097f7ca0bd992ef650d4c69e1b24e69d9112de7452fa5f46ff12
║  dee7b8d64166e01ccce78660bc4be0c0a0015ca4f7676483510e4d17d3a0bf07267f2c0a220d3a17a0440f4e378223e7ed60b860714141fa1c9ff207731a945c
║  0255c177d3466652b85d7de3cc9ac43100d5b91eb9928b93cdda301584e2e6af358720a2473b14b41701fbddc227031021098563290cda6a74791b9dd54b3634
║  3f725659b9895d0af1837ae2c7f5a8a1a53863a5ab4cb31a615dafa528dae65aaa25e84e3f7df303a8afa879d6fd6026f192a0164ec7c29592c6fc00fa085a60
║  85f3e8100b28bb19d500745876e31027119ef66ee8ff4c4506bc955161b60c774928070b6750ac426b36fedf7b2ec2dbe0c6258afda5ec91fb05964a1e101dcf
║  70fdc1c281e2bf7f2f8c76dc20a5acfd019cd32763d035753c62dd001fdd6f2d12439150ef5c83d6053badfd45cdbb712c50f32f2614917ec4e50d8cb2a18bce
║  fd6b176a0574ff4987d8d22022587e6e38fe4f0f61431c06691d774ab2126691b62a315e22620e84899a429a2543d35cc3739209189713e1826024f64f962461
║  4edf7a942182047e060ba087b345f7d7a8122c6b56f30e2b3a7e0b750c5c3dcec4be35fe890307f2336fbb4ec5c3ec2d9842aad323a4a5d2cb87975317c2d143
║  874a07650a228d00d394ebaadaea9447c4fa628ae87051a6d93ea31e4cbcceaf39559b8bc8abd2117aed49284b630062a01e8b257bbadb0df24d81a3abc3c4eb
║  b0f66bb58dedf0839ef678adf2c92b173ee3851a7ad69087f00d05b76c6804ccbcc69304171288787aac410a2965dae6fc680437ef07bef7e16c7384b35f4c28
║  4d13b7646a296ceaf1fa057a10e5cd0111b1753abe01ed8b3ec65a50ef3552f6a4ab3f7d2d2d326dda4b623c292ed1be89efa0e6f72b664ba5ec00f8f72d3fdd
║  a285e30059561bf732d27996b605930d56959c69cc068ec03516edac2653eb69803786296411f29df31328803f5bda4ccb0b91cb7c210d4958267e26b95c95c8
║  c1a909e9a7c4147a51240de1a74439bd6e994b88bd99144bf25abe9f99ed2fdde39fcd352309740ee92d0dec488b9bac2385d33aab4156d3ff83fc86151931a6
║  1ad6fd79d3e2f2a0d02b7f5fb369201fcbbe444c631f05fa44c165f325cd18e12712ddc76715d91fe534e3fbb04b5ff3b3e49fe2809680977fca61dd3af43ed0
║  69aaad5e6f9d96a20d7fc42742f9d65eb12a865777b0d5bf822b5585aa041b1011e9ede51a69e089a9f97e9c5dbcac6f5bf013826c812cd5b0a9652e3d54eede
║  fe4aa0dd391668dfdbd05fac0e2cb00d97b17a1f36f9b2eb324f57636c00bc8aaef3a6c83934021a7e2bd1d8891889ca5f634d6dd86883274a4864de676d95e3
║  ef850a4b43d74f26eec7d00b13bfeb59dcaffcdcd4676296b927ec059100e267c6980eec419ab6ac223c8abb74f66f4c5c3673d5859ba0d5b8addd7262f52755
║  a1ce8d7086a672da5a44aea4518b049ac01d3d5067023b37ce150bd96a778fe6faf26c0dd04fe69df4ecaa41211646479d99ba0991aa96c6b4861985328994f1
║  ab584a5795fa3399d7320b5782abf06cb254edec3203e9f56d59528b07185c2ecf4a573eac12ed0c48807b779244485ba4c180811ad2c48d65aa8a701805319e
║  a3b0c8a88dfeecfe05c6829f602c367ca36934463c7d2b45c2d1713beff039e27b0fc8c0b30d5648cdb8c5c8fbeaf41a0e9a5f8a6cfce1e0de0d11caa91f8c29
║  ce9f749939dd8114113e53c1c60af909fce2c8f4e26a3ec1cfa8f8af12311f917086103784f4aa5d5f793da4c6952eca78780f56886dc33bd3effd2baed31145
║  8bd025b818bd87fd643e3f86b4c615b192847cbe84e0053d382871abf1a8660c160f15214db84d3b3c9c6f0baa4dd73535ea503464bee70b8dbee62369f8f968
║  5ea0898399b9474c5eaa5afb385880e3d4bd40bb2647d7f81e951e6af496c202e65c8d6cbc1b07abc9bbc9145b00a698f3acc03900397348a847c27427f02aa5
║  d2314138bc3687efbb1d34dd2424edb7447675c67ba58472ac42377653e1969aa9b33ab4895ce27e58f8e0800693fc7c9eaca0e21ab58db2227373cd3c2b0f10
║  dba816ca2606a23c057877a272aed35d26a48fe1f117b47759ce0ac4f50d48052bd2c226ef76c7ac780597b1afe869c380e0246cec11a50f5b47422c0ad7b261
║  431c45f434672a324bae5f25e83264cde77ebba307f53df1cf63489ca8995da0706c407e56a5a0943c1b13c916398f7c4fb05288cd497c0c5cf16b5e2bf785a6
║  49d38d3262b1d5cd1d90ece9c6abff2c09eac0b4961b2493ff8d4be20477d39662e65ecdc2f4211d93d65a42945d43df2224729f23414b65ce1ded87e43f7bed
║  dcdcb65497f5b21d0b2a6d874d8b0b3293b05ca09b524f507b5c4c03c77178470538aea621b390d4ab7ea49e85f0be89258da245fee801d7c68bb0649ed5c1d4
║  70e24ecdad2d5e06cb649ec22c5bc568f4efdfa55ea3e7b477293c5e70d67e1f05ed31b1e018ff8c8524ded5a747be051a057c75b15bcb01c0ea0a9e2dda1a22
║  0695070ccc130bd32ffb084eddd36e844c6b38bd7f0199b10cb16f805e3b90023220635f7871b1a2b2353ca7fea5b0e788b102a453938a572712ad2977ad02f1
║  fbf3d37f4b72e1e0fc70205a0db72e5bb91c2cb4b6d83da2e70fdac53fddc04d69ecfc20a9949386c9569a6180a049fc3aa362b5dfbbe4c265b3534cc64c8ad9
║  b2d177bc4f2d1076de1ab03dc0e32c61940db5f597a782ac9fc9fd8f6c242379db3f6daa1e4acad4257760542ac54adb28b0fc2593ab1e77733f4e9e6514d7df
║  f627634edf517760eb7310f05ecee6b2cdb18ddec7f979d8649576c57934470ef8d16bf3f86fc8c308c918ea564e2e0d2c5b6bc1400d916b1a08e2eff80eef31
║  c7d5cab167f11c76e60ac7570351515275dbddd3213edc3ba8576cc0d1a4ac1ab7dc48b37febfc06b1d6e9ef01df850dc2ae8de83141122ada6603d1e95c971d
║  f0f71e51b54aaacdd77c4f3cc469dc4a1be36039844d2c498e56ba68139e557177a13d2a649c4322d69eafe5db9cda89b105e5a2712f01db26376dea8e2a0dba
║  6ef6f6174e097b6258c6ab8d0a38096e6f755767822d65c83bb5c39f6b6c7bbde7a8d3458c2d0dfd72139abc1db54cb2bc54fbc124c1c59c20c81ce318d1d4a4
║  7dd1345dc7882b51c3d00c70312bbb6a77805041c85f39eda4abf4fa860eeca2db2e14b06b1e24ce859b3e016fa7916032f3c5421ec753d0e07435f6bb39f0b5
║  c05cfd2e9de3238191a7206775353f5d3f1e9d53d99c694377007c016466e59ee18cf55e033ded1fcdb708561bf3e5611e61eadb38450178e30edc2aa3b7dae3
║  da0db19253ac2810fac36036cc27c5504330adffbd27777c35072c9fb8ed44f533197e588ac850630b631cd254db2f1c428a40c516e99efb9231073fee9ee144
║  235f104a912903c0e1ae5800fbc1577c6b4656f5dd47af436d55c1602c15a09f64c299d38dedc4925abe6e74265533ce675bed40aa98295cb52362ebae23a979
║  214685b355e55cfdcc7fb4d77793cc8aa4edca5e648b66d5b6345508b875669b7e5ee8d27444d728a54cea5f5d329afa68871571d7caf683a99592283847b0b3
║  bd33b20517edbe7c93f28a70862a506a7180663b6d44778fac136f8566478267deee2155116f6e1f012d7419e0016135e029fc2fd0685608bf4c6680fc556a54
║  ff88826573e546e8dd91276b85c0b01c76f72664cc5a41c032161426cf72998c4cfd353aa74d0ffa3a69080719bd8ec707f7b93d7a245d046e945c2fd02ede8e
║  df3fd027226a90b1710648467cbcaf93fade3be5a221ccc35b4335fe28be078fa2ba701bf70c98445d045c18172c3a06aa64e40aa5840408343ce7ad14ab58f0
║  c81d05d336a97a8e9510a03d1f191da51c6437da30518cb21410069571d5883aa2c6709b671cba7eaaf173b16871e610848d4584fcd8d5a29e656bee377998e2
║  032e353c3e748f93c3d1e11421324764868faaf048565d62666ed4d8dcec062f4478a7b1c3fdfe608fdfe67583b3cde9fa19253f4885c8f5fa0a262f354a6469
║  6c8188b0cdd400000000000b141e272b313946
╚═══ 1 ═══╝
```
