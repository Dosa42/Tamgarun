# Status, 28 December 2026

Scope: `../src/primitives.uagl`, 361 functions. Proved: 255 functions, which are the 91 Keccak, SHA-3, SHAKE and ML-KEM
functions, the 154 ML-DSA functions and the 10 SHA-512 functions. With them every function of the
source for FIPS 202, FIPS 203 and FIPS 204 is proved.

## Proved: ML-KEM, SHA-3, SHAKE

| Layer | Functions | Result |
|---|---|---|
| Keccak-f[1600] | 2 | equal to the FIPS 202 permutation |
| SHA-3 and SHAKE sponge | 20 | `SHA3_256`, `SHA3_512`, `SHAKE128`, `SHAKE256` on byte strings, incremental and one-shot |
| Modular arithmetic and NTT | 11 | Montgomery and Barrett reduction, NTT, inverse NTT, products in Z_q[X]/(X^256 + 1) |
| Vectors, encoding, compression, noise | 16 | matrix and vector products, `ByteEncode`, `ByteDecode`, `Compress`, `Decompress`, `SamplePolyCBD` |
| Matrix and noise sampling | 2 | `SampleNTT` over the SHAKE128 stream, `SamplePolyCBD` over `PRF` |
| K-PKE | 3 | `KeyGen`, `Encrypt`, `Decrypt` |
| ML-KEM | 7 | key checks, `KeyGen`, `Encaps`, `Decaps` with implicit rejection |
| Exported API | 30 | the five operations for 512, 768 and 1024, under both naming schemes |

The theorems hold for all inputs that satisfy the preconditions in `README.md`. They include index bounds,
framing, and the outputs in the failure cases. The programs are extracted from
`../src/primitives.uagl` (`EVIDENCE.md`, Inputs).

## Proved: ML-DSA and SHA-512, stages 14 to 24

| Layer | Functions, 87 and 65 | Result |
|---|---|---|
| Modular arithmetic | 4 and 4 | `montgomery_reduce`, `reduce32`, `caddq`, `freeze`: value and exact range |
| NTT and inverse NTT | 2 and 2 | equal to `ntt` and `invntt` of the FIPS 204 specification |
| Polynomials | 10 and 10 | the ring operations; NTT, pointwise product and inverse NTT give the product in Z_q[X]/(X^256 + 1) |
| Vectors | 12 and 12 | the polynomial operations on k or l elements, and the accumulated product Σ u_i · v_i |
| Rounding and hints | 14 and 14 | `Power2Round`, `Decompose`, `MakeHint`, `UseHint` and the infinity-norm check, on coefficients, polynomials and vectors |
| Bit packing | 12 and 12 | `SimpleBitPack`, `BitPack` and their inverses for t1, t0, s, z and w1; `HintBitPack`; `HintBitUnpack` with every rejection |
| Sampling | 8 and 8 | the entries of `ExpandA`, `ExpandS` and `ExpandMask`, and `SampleInBall`, for every seed, with termination |
| Encoding of the keys | 4 and 4 | `pkEncode`, `pkDecode`, `skEncode`, `skDecode`; decoding inverts encoding |
| Key generation | 2 and 2 | `ML-DSA.KeyGen_internal` for every seed, with termination; one debug function |
| Signing | 1 and 1 | `ML-DSA.Sign_internal` from μ on: the rejection loop, the encoding of the signature, and for ML-DSA-87 the erasing of the global objects |
| Verification | 1 and 1 | `ML-DSA.Verify_internal` from μ on, with the decoding of the signature; the return value for every input; signatures of the signing function are accepted |
| Exported functions of ML-DSA-87 | 14 and 0 | `ML-DSA.Sign`, `ML-DSA.Verify`, `HashML-DSA.Sign`, `HashML-DSA.Verify` (Algorithms 2 to 5), the internal algorithms and the variants with external μ; every length out of range |
| SHA-512 | 10 | `SHA512` of FIPS 180-4 on byte strings, incremental and one-shot |

In stages 14 to 16 ML-DSA-65 needed no second proof: each function is proved equivalent to the ML-DSA-87 function, or to the
same loop at its own length. In stage 17 `decompose` and `make_hint` have one proof in each set, and so have the packing of s
and of the hint in stage 18. In stages 19 to 23 every function has its own proof in both
sets; the SHAKE theorems are those of ML-KEM.

The outer functions of ML-DSA-65 are `mldsa65_crypto_sign_keypair`, `mldsa65_sign_mu` and `mldsa65_verify_mu`, proved in stages 21 to 23. For this set the source has
no functions that take M and ctx.

The two specifications written for stage 24 are short: `SHA512_Spec.ec` has 95 lines, `MLDSA87_External.ec` 63. That the first one describes
SHA-512 is examined by proofs without a program: its constants are the roots that FIPS 180-4 defines, and it gives the digests of the two
examples of FIPS 180-2 (`Sha512Spec_Proof.ec`, `Sha512Kat_Proof.ec`).

## Scope beside libjade `c9d8d29`

Both developments prove their code against the same EasyCrypt specifications of FIPS 202, 203 and 204. No speed was compared.
The last column names the place: in the first table in this repository, in the second in the libjade tree.

| Only in the UAGL development | Where |
|---|---|
| AArch64 code | `../asm/primitives.s`; the libjade tree has `src/*/avx2` and `src/fips202/ref`, no file for AArch64 |
| SHA-512, with a theorem | `proofs/Sha512_UAGL_Proof.ec`; no SHA-2 in `src/` and `proofs/` of libjade |
| `HashML-DSA.Sign`, `HashML-DSA.Verify`, and signing and verification with external μ, with theorems | `mldsa/proofs/`; `src/include/mldsa*.h` of libjade has `keygen`, `sign` and `verify` |
| the assembly of every proved function compared by a tool with the proved program | `tools/uagl2ec.py --asm` |
| the delivered library rebuilt from the source byte for byte; the same code from three implementations of the assembler | `../rebuild.sh` |

| Only in libjade | Where |
|---|---|
| AVX2 code, ML-DSA-44 | `src/mlkem/avx2`, `src/mldsa/avx2` |
| a compiler with a correctness proof in Rocq | `docs/assurance.md` |
| security theorems for ML-DSA and, for 768 and 1024, ML-KEM | `proofs/mldsa/security`, `proofs/mlkem/security` |
| constant time and speculative constant time by a type system | `jasmin-ct`, `docs/assurance.md` |

## Next

The library on AArch64 hardware: the remaining test vectors for the proved functions, and timing. Results so far: next section.

## Checked by tools

| Property | Means | Result |
|---|---|---|
| The assembly implements the proved program | symbolic execution of all 255 functions, `tools/uagl2ec.py --asm` | equal |
| Secret-dependent branches and addresses in the assembly of ML-KEM, of ML-DSA with its exported functions and of SHA-512 | information-flow analysis of 52 entry points, `tools/uaglct.py` | none; declassified values: see the next section |
| No division and no shift amount with a secret operand | same | 0 sites |
| Library `7ed3d6a9d072…`, Galaxy S23 Ultra, 28 December 2026 | official vectors, random inputs against RustCrypto and dalek, `EVIDENCE.md` | 361 of 361 functions, 871,088,126 calls, no wrong result |
| Object `ccdf94651d10…` on Cortex-A53 and Cortex-A73, Galaxy A8, 27 December 2026 | NIST vectors and random keys, `EVIDENCE.md` | 2,683 of 2,683 tests passed, each on both cores; the run was stopped by hand, 289 tests had not run |
| Object `828929f7…` on Cortex-A53 and Cortex-A73, 3 December 2026 | record of the owner, TAMGARUN, `EVIDENCE.md` | official vectors 4,887 of 4,887 on each core; 79,859 differential and hosted tests, 0 failed; Wycheproof and CCTV 2,990 of 3,001. The other 11: 9 X25519 vectors, which pass in this repository, and 2 ML-DSA-87 vectors with a private key out of range, for which FIPS 204 has no test |
| Ed25519, 130 inputs that a strict RFC 8032 verifier rejects | the same record | accepted by UAGL: 0; by OpenSSL: 12 |
| Official test vectors, object `eb9bde0f6bec…`, AArch64 emulation | NIST ACVP, RFC vectors, Wycheproof, CCTV; `EVIDENCE.md` | SHA-256, HMAC, HKDF, X25519, Ed25519, AES-256-GCM, ChaCha20-Poly1305: 4,083 of 4,083; ML-KEM 4,452 of 4,452, SHA-3 and SHAKE 997 of 997, SHA-512 1,025 of 1,025, ML-DSA 1,103 of 1,107; the other 4 have a private key out of range, for which FIPS 204 has no test |
| Official test vectors, object `ccdf94651d10…`, x86-64 translation | NIST ACVP and CAVP, Wycheproof, CCTV; `EVIDENCE.md` | ML-KEM 4,635 of 4,635, SHA-3 and SHAKE 4,589 of 4,589, SHA-512 1,282 of 1,282, ML-DSA-87 631 of 633, ML-DSA-65 598 of 600; the other 4 are the same vectors |
| The emitter of the assembler, modelled and proved: no conditional branch for an expression, no `MUL` for a 64-bit product of two narrower operands | theorems of the owner on rules K05 and K03 in Coq, HOL4, Isabelle and Lean, `EVIDENCE.md` | 8 capsules, 24 of 24 passed |
| Frames balanced, scratch registers restored, sub-word values extended | rules K01, K02 and K04 of the owner's `ufa_baremetal` checker | hold in the 91 ML-KEM, SHA-3 and SHAKE functions |
| The delivered library is exactly what the source builds to | every step repeated, `../rebuild.sh` | `primitives.s` and `primitives.o` identical byte for byte |
| The machine code does not depend on one tool | UAGL assembler in Rust, Python and C; GNU `as` 2.42, LLVM 18.1 | same code, data and 2,457 relocations |

## Constant time in ML-DSA

In the exported signing functions sk, rnd, the message, ctx and mu are labelled secret, in SHA-512 the message. Lengths and all inputs of verification
are public.

Declassified values, each with its reason:

| Value | Reason |
|---|---|
| ρ | part of pk |
| which half bytes `ExpandS` rejects: 15 for η = 2, 9 and above for η = 4 | Algorithm 31 samples until 256 values are accepted. A rejection says nothing about the accepted half bytes, whose values stay secret. 4 branches in `rej_eta` |
| c~ of every attempt | `SampleInBall` branches on its hash |
| the coefficient at which a norm test fails | `poly_chknorm` returns there and the attempt is discarded. The absolute value is taken without a branch, so the sign stays secret. 1 branch in each set |
| the comparison of the weight of h with ω | rejection by the fourth test. 2 branches in each set |
| h of the accepted attempt | part of the signature; `pack_h` branches on it |

## Next, ML-KEM

| Item | State |
|---|---|
| Constant time as a theorem | in progress: extraction with a leakage trace |
| Test vectors on the Galaxy A8, object `ccdf94651d10…` | 240 of 240 passed on 27 December 2026; the larger set, with Wycheproof and CCTV, is next |
| Timing on Cortex-A53 and Cortex-A73 | the test program is built; the run is next |
| Speculative constant time | needs a speculative model of the assembly |
| Timing of `MUL` | 7 multiplications in 5 functions of ML-KEM have a secret operand; the latency is a property of the processor |
| IND-CCA security, decryption failure probability | for 768 and 1024 libjade has the theorem for the same specification |
| Source and assembly equal, as a theorem | compared by `tools/uagl2ec.py --asm`; needs an EasyCrypt model of whole assembly programs |
| Corrections to FIPS 203 announced by NIST | to be compared with the specification files |

The functions take the random bytes as input. The termination of matrix sampling depends on the output of SHAKE128, as in FIPS 203.
The memory model is the one of the libjade proofs: one program and its memory. Hardware faults, power and electromagnetic
emission are outside it, there and here.

## Stack and global objects after return

`python3 tools/uaglct.py ../src/primitives.uagl ../asm/primitives.s --stack` reports the stack
of each entry point and an upper bound for the bytes that depend on a secret at return.

| ML-KEM | Stack, bytes | Values before encoding | Temporaries |
|---|---|---|---|
| `keypair_derand` | 30,464 | 4,096: `mlkem_indcpa_keypair.pkpv`, the public key vector | 1,024 |
| `enc_derand` | 37,728 | 5,120: `mlkem_indcpa_enc.bp` and `.vp`, the ciphertext before compression | 600 |
| `dec` | 39,296 | 6,688: the same two, and `mlkem_dec_internal.ctc`, the recomputed ciphertext | 1,000 |

The source erases the secret vectors, the noise, the message polynomials, the key-derivation buffers, the buffers of the
sampling functions and the SHA-3 and SHAKE states. The temporaries are the arrays `B`, `C`, `D` of `keccak_f1600`, about 300 bytes
of scalars and, in key generation, the 32 bytes of `mlkem_indcpa_keypair.inb`, a copy of the seed d.

| ML-DSA | Stack, bytes that depend on a secret | Global objects |
|---|---|---|
| `crypto_sign_keypair`, 87 | 48,232: ξ, ρ′, K, s1, NTT(s1), s2, t, t0, tr | none |
| `mldsa65_crypto_sign_keypair` | 35,944: the same | none |
| `_mldsa87_sign_core` | 1,144 of 2,064 | erased: zero by the theorem |
| `mldsa65_sign_mu` | 1,200 of 2,080 | 109,424 with the matrix, until the next call: ŝ1, ŝ2, t̂0, K, ρ″, y, z and the other intermediate values |
| exported signing functions of ML-DSA-87 | 1,160 of 2,144; with SHA-512 1,344 | erased by `_mldsa87_sign_core` |
