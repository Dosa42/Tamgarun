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


```
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ STATUS.md ◇
║  kapsam ─ 12353 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  99d16fe9e5309fc0c6f6438125722b7282ca478fa2ae76a032f6d13e3637e269f48035537ac24cffdc6cccfb48ef335157b9fe46cb14b38807adfc61d2095b0b
║
║  bfeb8eee551a69f10d64ef292cc1682073ea377770aa8c22963f932aa012d776f14c6963f3edf051b79dbb4050fc01521be18b3cb793be6b53564c44dc42ce42
║  0ee8c5b5fec6b1990cf43ce38d8a6077138444656f88c8c535f3871c10dcd1db206775c23475ce551c7c137ae87a89af1e106d2fe869e26c2a94e093e2d37c0b
║  eb823a5b747d68409cef6c028e6f8c4a495e9c5016f10295c9cca246c8a1d6fadb7dc052571d198005a124dd0374902c830e023f6c40040e46f6b671bbf310e3
║  873f628caed4912bd3530665392dee57baf228ca41ce30aab67accc0feb7e091794dba1e10ad407c7c6d4b52f922ac0774e783a0f35e11e7d1a3946a71f787ff
║  7c5b3924b4867a6e1464629587cd3eb7fa0145f33ac0b9f4c153d85b03a614db11ffa0c7fb9c466e7e953218ab011bcbbb387071a06250d0b1feddf5d0accd79
║  e0b6db794375c7ca74c868707c32b49629cf9b59de9feedcf4e452cc82c108d413ac6df6587947517e7fe23ccfae33b563cb569a359fd6bb46a882e2dd835242
║  32cdbab3605bd93c35467336fc713867e72f628f2d3b2ff2f3f447c8b3c82cb85f7503292ee6a6590dc37aef3f95b6ff9337792c14134d5c020ea8f3d6e07309
║  08c9a2242111c041642ec4e2ba7cded5c182d09fb4ccd3f8821a437c5e082469d7161d7003e03301c0f793f6b5e64add6d4529ee856545c4e4c7bd22002d53f8
║  13cb54fe01824cb30f4fbf66da857edda0ee8cb409168ab97c7f41d1a67fd8e8a999138b5aa972b19fabb0becb498bd3da4864544aa46b8981a1d7517ef38aeb
║  ab20a4a3c50fe8c9a043fa4437547e06856c8b128c1a677f3cf92eaea08e2026dda5858f8170ace18f392aed362b5f1f5d13d623844eaef81fcef068760045b8
║  46f2550ad3c47b0197c80e4d4c8547fdc559036456a0ffab104d0add4f17ddf50b8fa3259a177288d788e66b174c41c95ea12873b7a06f06f7455b6253bfbe40
║  413934483e5afe59b256a373bf616a6059145e3da406c846c490a2fe584860896eb0daa0aeeb12708782b31863506baf1fda36cd3f7c919cebc99da55dae6d7b
║  441ab44d19d9c82929d58c41ef7004510694a563ca1048acc25fef0c7cd0b5a362763b5e0e1e7abe7606fac3a83923608138b176469a9f5a3569d342763d7f7f
║  0d0ad8c13ecb7317ebd15545af25bb9b44cb30d7d5ba51e26ab13328707ed23b942deaac2c370a06f520d065cc73be2d34bd97265a2a1a3bc9fb69b656abba52
║  86d39e5d3aceceec9c1e42b49adf84e063960d8add2bf0f3ba6c24ba276c3d3674e8ff41572dd28967bda0cfd64f3204c5ac55e86f5ae4168ee40f056e206fe4
║  284d7ce17bb10dd43a23bef975f8214e2205dab3fe40beff11c1f92c17b4adce926233a3122e187e71c6e9bdd34a488cf69a69091bb04fb563b63af3363aa7c5
║  46d82218fc484269d4977aad24f0f75e27595da9a9d0e2857112e257959390f6ae84577bc4f63837253ea78e3aba8cb752d096824886d625d237da54a2e70b5f
║  c943ede15e16b653d1eebd07623fca444ee52dde4fc2104617c31a06c288f666a0c4604077df05037c2115febbfe204d899346b9eedce8e6144da72c355e0476
║  8c85e8338b9275e372a3904a869f4e5d61815c524ab0f483d3a759525ca6bd919f2ee717f8fa16f65d98566d1e11d46b8e8f35a217fcad162d83b0a8ae995e44
║  cebece4f6e1a5055e30d5de22511b6898cb13d176bd1fa27eb7c69280fb4a2a747cb76f404b48526a846cc4f5def7cf562beaa5c09f4f898fa6ee337203775a5
║  bdc13e265fecfe61fcb4a46e2eac88f99884db353ddd32c920baba2aa7053d0b73b12710c346fbaf35f39a86f23c0ed8ce930a4bff5c59dc7b95f6fba8549416
║  5a8ae098aafedefdf9fa24c99b4be6e162a42b15b907d0617ce021302d50be10d9a961d6a77e734b91a2e759ab034bb69436e5d93bdfe948557922a2dac2f2ba
║  e41951833e771dedb0d060ffadb448d23bd2261ca491aa0f86d698559f790668beba8010f309bef6cc27c87fc900f5d57289515880283b1adc1b81a00cdfb09c
║  1150ede33601c75a0ce27fc6acfa428897d69cc0ede10fe5fef35780c9bbdba891afd1325513f5e3297fb4137f524e407c1d77bb008b6d734275d7664f4d0d0a
║  16f8865bad82b1b49875281b735c58c300347f435ba41f48ff23ed93049c34a976f3fbf708672f7db69b354dfe6b29f3c3cf79ae9f9952fd6f81157da0dc05fa
║  e7d8635df963839c8dddf9aaf598a67389be9158bdcd9183d4435ac84ae8e1fdeb248945e9c49a15ca30aaf1e548924a0d9997320bbe382b6178abd9d2418e0b
║  7bef17b7444fe3d4b9bd862b6d8ca9067f351b183a29157199d8f2e61d01599c1841eaf6b38494dcabe74a6b687a2f7f06047362d856a8e1b952cb4cc8d29529
║  92d0cf80cb013e54ece3e8569e7ca1899c43642b0970a4968a8d2b5b136129c6296e167d815f741aa45b105833212a7f9a5839b14f481ff6e84ae0c4605a6089
║  8d5356fcfee86acc06f12f7dc460205dfcda3b300b4f8e8aaaa4d4321efdaf1b7b9a2e2366ae08843763eb5035db3db8963eeb6ac54b838e5cd8efde96b96812
║  c92bba96d237074ec70f57cab14cd7af545e7bc496b299ccfd7e37ef148555242a9f33795c5fde0acae5309a66d8c1793040d15527d10f26980a508871b10eda
║  bcca5686667becb24714b5a70744977067b1d4af3c8f031eb9838194b63ac0a02d87b25197b1656a59edb8165f460afdcdab52a86cfb89e51acde39b101c737c
║  24f0d1dd449c79b93eeda6fac70d0848f4ebc8a572f0d83a946cc9d5f86391fd36cb2a8598a9a3cda5d82620893f5edc69731c08011918c3a7ecade1771c6523
║  0c6845ef2387c731e9462edb72bdb3d074b06af84915d0c783e62f9ac288f1ed928c85eaba29441585ed07e085d50e091f98b3682f700d490ebce3f23cb92360
║  98236bff3c6d12b982f59affd01905188bf22a1599932119d921920da84a09db3f8dd7945a846ed2c0b49eca7ea3c2e1d952344d646b8255e3210c7162e410b6
║  aecddc1f8ff2061f0c37bcec16391715642e69c0976b4c4add209dddddc91549a4e4d1db0614ca573fb03e9c48dfda0d1d8a7738a3af7a742107ca7b63b753e6
║  b4a4f16071d1f869eb93664c0283fddedb624d2475d45eb34439492860baa8b977f993bf0128e9e7c05894084bedcbbbfdf5d6746973ed0d5e920daa1d66e410
║  b41e6ba272f5a7ae2fb837eeab539a37aa8614c913187a50cac6389dc371eae13ce504f1abc52760108db67d6f8b3a21d42fa36abc97ef06e6c429a8c0f8149b
║  18cf7371c5861e9ab04070b8f8688caa77fd2c848a75ff339c4f43f7d52e0480829c6072a54e84e18b9b5b1c69b6155d781400b28561542123973c38d701c3ac
║  a49587ed0428f7454ee4872ce3dce4251025efa8d9b2ebd30af8734a888e68d2bc1b4774adea65f3c89b0f57ae5550f412032895092a30bce4e8353994b70582
║  0879340f9da15ab0c26d9f844c5d7373ab805909836c1302c1352a86c2cdcc1fa1bc861fd651d9468c21fc2e38853dafeb6595d889091373c7994c825c153bc3
║  bc0c592b195f797684c48865d21378038a2b9dda58524a6729c66581c4f21bdd838e5822d49012032c6b180e6503c5f7454d6d55265cf142bf2c20e797e42e5d
║  61e2365d49856ec20dd215d2a651f5f3b37947082536c202a7e6d0fcef5cd53fc3658e384a0606e57fd254084fe327d81eee0b403b5a007e0d378b11f1af3988
║  2928bc13c4e20601828ceba04e2b2e184e0fe9f9827563a1d31e4f31760dc85b50c77b432d9ca8b8d448bd8df37fb784d343349759bd963d778cc991e4ad5177
║  aeb78265fdb79d05fdec0650a6482bbc2f762cfa192aa1c9f084c11cb1bc33faba601f343f74c72779212459f0c9a1af34864122dd824836901a8d1aa60c9cfa
║  88051aba4884aa7f961318da2817def3d6bad142a7e56c7fd97101e97dd3b5454804c4ba8704b830cefb8f6eff84f97c8ab51e137ef44e8d062d4b36cd034836
║  a8610d7b76f22c2fbbdff564610caad9d0c9946168ecfc72a2cbf0da14a7dd03673eac261d4955bcc9bb128ce0bc93c3bf2dfa23274907f7babd4425a1e75918
║  a7a16c38f1984af2ebf7a46d531c3aed3e80bf8c2f1874cd838e647b362a9178466e4b301eab49dfe1139314f01ddd979e688c954487bfb61c9d5e2bca6af0bc
║  0f5dfc67b63bf23230084d785b5cca9e6cf371bc7d07666f8bee1e10eefde21b3bf4d530a47adcf1932b77abc1502659f152a1582460215502540a325b829909
║  a0cc8f4a88ccab2a9e075a0a13766a63e7bf4921426881095b6126919baa8a52c7b03f8bb91d1ef520547be71caba9a24c7e84afbc57abbf5ad3207ef4f46604
║  098e6d18e4d9889f891bef2ce23eaa3422b028eb02454c25edaf629bf013f9bd33d759c9cf8e32a7d443bc6981746abe85d24b61498a792d7c76630ccf3d9708
║  8eb2f7eeb277c805fb9842ae40da4e2c22c2f9111f84e1a098763acaa1b356f9ef7c88e3a3caa794368930d07b7b6b5ba692f9c5bf27b9e537a8e4fcfc5267f6
║  dd31575619a1555501cec334bc8274641900feeee611ea87f0014bf385fb0321ad2601731a26eb51ae77c84d0acbc19856be3ebb2d2fd6d9013b6ea37f1d7769
║  bb661141e3c5c8b2cf564a9f1eaafb76fe99869312b11219d14505860eeaf483109b527eb17875d80442a4b2a7afa535672b03fc4249ff5d4e93b9fbc7357854
║  854e56a3fba5ca6f171e4c03f0bed1276db622632530a7554953daf9ac651ff7ab494ca10f58e857455b04d749df5fc75905b862777721936207811f816432ee
║  edf6d8adb9af7489b348db6746cef1f78b3ff79cc31be2ed766b8f76c7472301ea9995400a2190dbacfcfd980c35256fe50a21bba5f591d27b3f1172cee3eb34
║  43fedd811460d0406282bdb6d09d6ab77e892ebba92f4bb985229e705c6b594be1a9e7687af884159e5c28c7d3e73400401ac96a87c364f327e354a46f86bcce
║  13644b6b0d1f00ed4cc5c20356c340977feac7dbcd44212851cdc5f63e4756a71e5f82d15a4416125db6f07005a42cc2fff8abf0a59dda559370f4298e5c55a5
║  6c377d4b8821f435a1646ef94d39ec5c3bdc1014d7169b2bcd3efbf148ea78e91ff770bb341118d5709594991a4dad9e232f7eaaf480970b28994fad172db976
║  ca80b16d105d699486f5e8a08ef47dc1364338b614d2441431bef10f08aa78a8aa337d0bab4f96a715006591ec36dde7beef4bbe488397584302d0eeedd9b542
║  029f150811f142f276f4719722042fb3b37da269cb6d44ff84b85bc2c9fa1ef0bdc15b859834057a61ee20ccb6a88488cf2ff498917dec374108cb5082811fe9
║  328ca610436a32d44bdda4186b7e2c83da81c06bb919971d5d7a6c69cfd10017d3169c24c692bec19e0d1369cd29a2bcbbced3a35eb4f7ab7318d29192231351
║  2c0f8df1e311df769bde5532104efc0171b7be472a537bf0211152734cc0dc0f37ba5424de53301c90da71c940ecc00fb7ad2461d61252427fe3b6d19a05535d
║  85c9566b28cf2f169f5b2af1a40de53bb5d11998aad3a576f1c68bebbfe11691dcd6add725d93d97669178dfb09862da4de0c8b51e4796dca5e8a1e181ac07b0
║  6a4122ad080817ee8e740fa592056070599b3629a047aa8c222d8d143833d03444a7b6d4973e2e4921979fb767706ead5e5cf0b8ce7a9f74977b777fc79ce32c
║  9d4ebdda726c5cc51d216e45d48db1bb6627aeae5821807f7ffeda1d48688584dc300c1a6bdaf4c5852ea627b38be4eefc37a86575f3d716339a66e324a532f8
║  8f8e17220bffde6dff1a85a6cee0a09b2bfb3168edb0b210b71fc2dc0a03a646da7b59abcd346d96bb81958e1e86a40f6d1a957d4a183352a5f398bbaeec9efe
║  5609b2316bf644b48157aa7d2e06997dd306be03a57868bb1ac98addbd4949b1088fa4ad11c244fb7fc159cb94e95015e688cbf67550fe11a78f787610eb04c6
║  fd7f953bfe5af75a0d8468d21c0231a30a7f1f7aafb2b074cfbed79049ff9134883c2860cc15ea087da28ea0788583346444a4f409f3ca20275c6fc4f385e06d
║  8d5b1dc686586bd810fd6d5787f7da3fc034703f5b266d4460207e90afc063e4a701299eed553b39890ffd0c2c41f98b9203c62b8aa16a2f9178913d2e498c87
║  5a4f8ac99dba2dd483538722dd7bade24270cb52060ee04af1f83e458eb1d37201fd651fc7938906fdb22e81f0696b2c500637755838b7e72269a04511d5eaa1
║  89fd1a0235bd2693e23e8a9a17e22b8377e2f9c14b1690309340f6c3cbdace5e16e7427b808900338101973cf06afb69566c9ac56897f552a2781bafb9bab733
║  212951656fa6d4fb1a415f74a0c5da426bb0c8d1e40b1a50767794b6d4e6e7f9203127c9cadd2461b9c6cbe52b2d4b5c72d0d9e0000000000000000000000000
║  0000000000000000000000080f152022262c34
╚═══ 1 ═══╝
```
