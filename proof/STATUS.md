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
same loop at its own length. In stage 17 `decompose` and `make_hint` differ between the two sets and have one proof each. The
same holds in stage 18 for the packing of s and of the hint. In stages 19 to 23 every function has its own proof in both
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
| Secret-dependent branches and addresses in the assembly of ML-KEM, of ML-DSA with its exported functions and of SHA-512 | information-flow analysis of 52 entry points, `tools/uaglct.py` | none in ML-KEM and in ML-DSA-87; ML-DSA-65: no address, 2 branches, in `mldsa65_decompose` and `mldsa65_make_hint`; declassified values and the two branches: see the next section |
| No division and no shift amount with a secret operand | same | 0 sites |
| Object `ccdf94651d10…` on Cortex-A53 and Cortex-A73, Galaxy A8, 27 December 2026 | NIST vectors and random keys, `EVIDENCE.md` | 2,683 of 2,683 tests passed, each on both cores; the run was stopped by hand, 289 tests had not run |
| Object `828929f7…` on Cortex-A53 and Cortex-A73, 3 December 2026 | record of the owner, TAMGARUN, `EVIDENCE.md` | official vectors 4,887 of 4,887 on each core; 79,859 differential and hosted tests, 0 failed; Wycheproof and CCTV 2,990 of 3,001; the other 11 are listed in `EVIDENCE.md` |
| Ed25519, 130 inputs that a strict RFC 8032 verifier rejects | the same record, object `828929f7…` | accepted by UAGL: 0; by OpenSSL: 12 |
| Official test vectors, object `ccdf94651d10…`, x86-64 translation | NIST ACVP and CAVP, Wycheproof, CCTV; `EVIDENCE.md` | ML-KEM 4,635 of 4,635, SHA-3 and SHAKE 4,589 of 4,589, SHA-512 1,282 of 1,282, ML-DSA-87 631 of 633, ML-DSA-65 598 of 600; the other 4 have a private key out of range, for which FIPS 204 has no test |
| The emitter of the assembler, modelled and proved: no conditional branch for an expression, no `MUL` for a 64-bit product of two narrower operands | theorems of the owner on rules K05 and K03 in Coq, HOL4, Isabelle and Lean, `EVIDENCE.md` | 8 capsules, 24 of 24 passed |
| Frames balanced, scratch registers restored, sub-word values extended | rules K01, K02 and K04 of the owner's `ufa_baremetal` checker | hold in the 91 ML-KEM, SHA-3 and SHAKE functions |
| The delivered library is exactly what the source builds to | every step repeated, `../rebuild.sh` | `primitives.s` and `primitives.o` identical byte for byte |
| The machine code does not depend on one tool | UAGL assembler in Rust, Python and C; GNU `as` 2.42 and 2.47, LLVM 18.1 and 23.1 | same code, data and 2,456 relocations |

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
| the comparison of the weight of h with ω | rejection by the fourth test. 2 branches in `_mldsa87_sign_core` |
| h of the accepted attempt | part of the signature; `pack_h` branches on it |

The two branches of ML-DSA-65 that the tool lists:

| Function | Condition of the branch |
|---|---|
| `mldsa65_decompose` | low part of the argument above (q − 1)/2, which holds for the arguments from q − γ2 to q − 1 |
| `mldsa65_make_hint` | the hint bit |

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
| `mldsa65_sign_mu` | 1,184 of 2,080 | 109,424 with the matrix, until the next call: ŝ1, ŝ2, t̂0, K, ρ″, y, z and the other intermediate values |
| exported signing functions of ML-DSA-87 | 1,160 of 2,144; with SHA-512 1,344 | erased by `_mldsa87_sign_core` |


```
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ STATUS.md ◇
║  kapsam ─ 12174 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  a919d1cbc922c6c1c2126da107e350da762db5ab6dec65a1360354717da054db75a383b1c907c7038094e22e8de4a97dd6f1984ec790ef8e8ddb80525c4f900a
║
║  e845f35827a230750cbe1dd3b0e4d14a061bc1d11d49b4729742f6a997a14ac3428a4eb73ce1583fcc2fe448d1d4a5b92c88a7e49c683c70fe6e1ead5d2a1a5c
║  dec738cd7ec76260708e273f60cb704d08969311a395488c3266dbb5e87b98c892c7d28a6457209cb9ff7144232b6089f0c8e972a63210e3f5a8a5d1ab0bdc2a
║  1bbf931be8185a50ebc2490f50ca29ad13fa743cdb9776ff359cf71132d9322129d9836b6a0bcf40c2dfb35baff550e3d919fb82992d0ce51765059df3871f07
║  e803e55e2632f0e258089d3dddcd97fc2ae785cdae370466d33ffde10ae2c6e405283126212df02e0ff01e4ea810919a1d9d715c34af7f1c5aed1e6f52c07c25
║  d9d738fc6b80594ff94a299b4aa954bd9ed8e6162350712f56535768fc750b4e5e73f7599f2ecf65e192610dce89f95b501c71ec5b2c534d9f0c2fc342c567ed
║  afdf9a682e4218aaf7a971548bb13c31fea2024632e7311186369f4184c9456e9918f03542bae015e08e79c15704e4058b8294cf6058b1166433843d7158f937
║  45c6609e68a3a8227a4ba832e2ce3b63f890afc8f4b1a1a537ff4158adc209839de9703db5c6cbbd5c42b9c6162741fc12e7da77343a5ab22d2930c456a9f509
║  b62a6c6a8f303a94db3e85e8307c78628907cf71e19fc91c03f32cb58c778ed534b4993fba7a756405adcb8664e27abf15716cb7156ba294530f10a04490c74e
║  c3b8cdf4c43a45474a53e0a0d3d666a7199126482c9496c3c8d9e673d489c1586f715d492d500f7f30e4ec3d634c5ba0d6419b4d6109bc4734af044e1689d5a7
║  b24a0af102775e5457ea3751d82f8ce14a2047efb1581682b3e7885704225b0306457f7c425e0b629411b8330c27b5bbd99c5f2b27de2b8ff58bf4a1af4c1c7b
║  26988f2a7247e2ffde70adaa413f0f3e3a11d2b7bd374453b0e90834d4764a4ae1fa484d99585ae31dea78e7fa01a42f0c67b1d13b16c67624700fffe341a68a
║  dbda099c4834f634da30c8b9d5735c8f491c065ba3220299f41c5c8f8ecf2936e7a0aa888858072de494bcfade184668c9deb5fdf06d500ae46ff34a6047fc66
║  857b8f56759d11dc19a1aaccb8c8680a5e1048574e0d0feac22d02474b13dfd968a4e43ecc21bb442857ccbcd329a4247d6d29d1df462524aef3e828a0ba42ae
║  f402785ee3e403867c33700c4a48650444bfd3e9ff846d7318880a15f50a8ac20a416b3f87c5203e6803ccd1d6dd524b3d0a24385be80e1310caa4300f4a7d00
║  00cefb114db07a56a76d68ff9058ec73d3ba1c7863902d8215053970c451f21e38b31ee6cec81cc08550352a0bf0f086b3bcc569412835c8e39405fc72c3c8f9
║  3ecba812e7e19a43f6ebc5295dab1ea66298f741225b145833dca33733f842199a160cf6e7b91562dcd8cf5b8ead8668c92a09e4a22a88d87a819d1c0ba39b11
║  32403f7adaac0cc1806ebed75d93a09ad1bd3d589d53d33944d7d71141c46a64ff408cc14ce858b85f469a389445ee7fe7cfee6d6c1fa8e7c28381e400fa28d2
║  93c91431bc002b7aaaf1109d7e5d610bd2b485a3956a10c7709d2beb709bd75882b410594bafaec3306821384644036f1e15108f91a86071a846a8992f523c78
║  6ce0004ca6508b62a3c86e27ae71bf6a2f02e1f5a896211ebb620c41f0ff3b2ebcc3b7e0830dcabd0aeec0fa242179a66d16b43f714bc562dfaaedf7cc7f9e9a
║  6c5e1adbdb48e23102ee0efb1c6e8e9b7fc62fda7d7d679fe8bc457f528252a24fbde7e462518ab11b37f6172e97b775047074df9a693d43d57800cb9435b5bd
║  d925805814355be82ff76f14fe2723998d4e6bf5bdb12366a48fbd7e0f705b420ea61baa2de5d7c337a119beb46fa7170f9cca8b0875249684a7f13b12cfd884
║  a58375a802c73653248ef12ddf37b9c63fbdbddca91a83670594466428671122273f3f079eaba9ba6e475b8ae94b1d737d5a1fc921a37edec7bac962b908e9cc
║  af855ccddf89fec7680f828e0ff00f34648edde710273756e59338fc02f22b6014c6c7c3c781cd850bdb7087ba0b7428d463a45e0f8ac358e909f780acf64fd1
║  ae70abe8ad0c2dfb03b4022a74e8f9df807f5f5c449e23bde8725b30641de2c9575b01fa8000c8578dea816ea48b109bfa9f086e8f735ba5cedc32ff13fbe451
║  c3aa85d3a36771647c2eecdccd13db841b64b6f7a599d0a6a8917fe400f32c023b7a88e0196a9d244c76f9da6a9ad0e7dba8059619c9dfee50beb186733094fc
║  cf079991cc002f8dcc4805080c6113b2915c0b72ae24c7915065c840fd34012cec2f05634280a99172d6711d26df60daa44b6d3dc2d55c2c211744e396946e0c
║  a57a3e97fdb3ca12b7a36007c72b9571d1a6fd5cc88426dfdf9d3dcb6dfeb34e37bafae3746ef9ac1ea0de2fc02b7404ed56b42fa21bedb4c3e331a5dd824262
║  363aafcc3104c69bdccef5b5f730e46df835bf102705f911118ae32dd73e71bff6105e19629936574c48b194321953aa33fef7cdaafd90d85c2ce9fd113b0ca6
║  8a931f8e0028ea3088233a80547db142ef719f0f48243f5a04ce1cad6f500bf0d191af708554188de80222c1b7204304732562b94d16a4cce89b2eaf3404660d
║  98c1b70749dcab6cb877198557a63ec0f0916bf45a024e693352dfab86d8fd485886956326a677129adf1d940febb37aa786952185737e9409309b3805e3f9e7
║  054691e3df0253507e80d307f8357dc3e3a544d3716b8646bad67ffdfb23d25bf8c09100349f5dfbbc643c020cb7537d2fa3851f53e4fab34f997330761cd43e
║  634b234052189b5bf4c623ce4fe0837a862837ad4859afb42aea8313940803b962e4488425ecdd714023f4f53746892f19f598eade4026a1b99794f60575d616
║  8ec0edc9e648b875129a5b98f8b8b07ff85038b8f1d3d7fcdbd4deaf3ea6c6ccb450afc1fedd7483f2982e90f97b2c98f343311b212ff067a49637d6127411d6
║  faaa6779128db6fd56081c19dc4fc5944c239a5b02023b250364284db7e6d59507d57d47e50ba31599667ba4f2a59f784121fb4a4c524ac8fcf7982989d22abc
║  f9abcfddbed48c6bcaa9dec6b6c9f196d4f8892476e84023ee72628c845a6c8c118ab53b7776ac1d07865032e2e783fd0f6b316bf290f03fee3dcb4037130f26
║  38702d6f6178a8440982db0471decde61ac2ac13f66ece7c0a0619cc95397ca5e7952c4cc16ed3d5c3b61fa3a387bb6738fdfeec7c6043712c16d9381aab6559
║  b647d950b09a4ce8eb45228acf8d2d83911db9ad440ed8b28dac917eae19dcc2a97e0482aa66ab3a4a3824a62da9a42adaed9ab0d2f2d8b226ed98a1ff29970b
║  2ec5d67bc2afb5dc1eb192a1a10acb68e79ee41c96451db521a626f0ed0ea0a034d57d7f3880e14831100ddc2001d462049dcbb328c5d7434532e5eb2f1d126b
║  d8b632673f4f34fc1a6eb41e21248e0ddaf653be7e6c7f6f5af446a8a914ae80778148ef03bda7906256a71f4926ad39d4b6883f19f67b058b1c555fd60300b4
║  b12d86976a76df67f0f20c3abb65da459f2b9154a99b04ff01ef90c4de33ca4853a53fc5e2abf3d6aa6b32df54aa5ea4145d5b34fc6ece7335154b11c8374b8e
║  9ba4e4d8334f12088f5029ecd82f812984264ad032edb903d16f186698d141a928a6c2660daf270c5d1a534c89a969f79418ea83f52c4a734fa7f670d276cc30
║  25791f816641760839a64a88ae8cf5eba08cdb6bd75f127136796f4b0efb8e4b8d2478f6a37dbba6c7019c50f6803d431d03f027d0a09a3575b7a0356010c971
║  987752ec2bed2e61760ff98cdc43a00df21b778f7fe7a686667aa3a5aa096a57645854e8ab2cc2879540178ef61947201d810199f1c9d66523b6a0222bbe6e17
║  93d344fa7f68ce394126c08d4235c9c2340a22fe6c32ff3e403ad79b7012dcc5ad5196bc389e297353a5427fdc26534974bdd71fde115a2fe3d43254378a2c80
║  8292f2772d68715a3dcb7c14cb0ce0ed51f7f95ed81faacc52687aa9fd400ef06953c021c4bde194697d6d540ec8d575f3eb6f86fa4e19de6446143c903e0b07
║  a7f31f4b85151af98614b1d795c1781a2f517f02466b2ac4ca75c66447e5b737158c9fe8fbbeb134f6fbcc295511f115b7c21ccef7fadc9593b2833c041de615
║  dc2c7a9e0081c6e593176e9ba8a41b99a916e15802c59ad8ee9389228d7b2ce9e7f7b7913855e7b716f465365839cef68930df76127d3f9a7c3863835400f3e7
║  4c6710fc6db110d4b87209deda95e030fe3cf3601733e52709a9396639c5d45c74e95d71049e74d1672e3e24b0f555d7416acc77e3bcfbc73c043a3606eaa05d
║  8785a52228bb84670e843784cd388949a2a15f0e76676c3db67bf810490cad832fd27075660719593808fda2041a1976de2678dfda02c0e2e65ed92bfe283608
║  13770053fb7ed0a3516c1ef87ad7e7edbfd83dae50c456b3760d55ebef4496f5aed915fb465ab7f060c9c6ce4c62d0969a00acbb9a762d74189ba8ac5cf6d508
║  e06234eec22de874dba29f64b1d771516b583501d688366322e1bdfd7bf03750b8691deff4a5854fa0976f2eb8b9af99729562e5ff46300f5c36a5beebdab708
║  71962b09078e9f20fddbd06e3a3caddc28374892fcee3ed27f66da72d4127ad3e728c1a3b6a15a153b2284dd8dd772401c62aaed4d231dc6b48d73c6aa89d139
║  ad5b7325f6bf6bc391d323b43ee6dae79dc7a9b07a516385caf900f79f0e707eee7206b8cd2958f7cfd66749d958fdb6cce911e117bcbb49b7fa64f078aac3d5
║  52f67f3711cca170e2f8fefcbfddaf342ef0ba781e89b14eacd18a283f5e6619978873f0fc6d632fd10ca1ad3c2a7f4d0db09028c5511cfe6f432b9725929b57
║  0b39de868110d5f9013ee0c25580997a8cf544501ffd0a0078d994a28f8c0e9803a0123b701fed65b9d02ad547ddbfca95a6c53baa42f9b3ade33230e53733f6
║  e0839aba2a14b267474c8f3fb8b9687744fc7d50442cb7d7b213413faf74d6846fa988bd0aa720b02c8b337386bea9257b85221bcc4d33616f8638b8ccec906c
║  901969d5f6ca01b101fcdb63ae3c3fe1c0ddae707705157f5d12713bfc8b7994b5a070569535d15bfd16ad3e7cbd010c9d85d1035ca322d423a61d03f3bf16c9
║  7d3a1bf76e9488524803729242ff73c27eeec683c4db818de0d3d5268ac26c25cf847433c705b9f8dbc70a038848d12c8ec74db8b892b422097ea5e576716819
║  88f0e158dc46a2ba331aeb1340d0f32a0d3d7da8233872231332759f86395b2b77c927e3d757749814e2f8453d685ec6aca70d687d8e93715b8f369665a63156
║  e4d19dd9fc126cc342b49437d75c7915394a965c11c3bbb8b8f4371f7e2726576d6285cfd621149aa8236db24c5c6fcd5fb2ba599933815e942e68f8540702a2
║  3c6e9ccbdf867eaa46ffed9cf6a8a3cecffb5a2394c8dbd1907a76e36df5cdf97d618952f22ceb0459066d6974fa6781e67988a106fbbeadb1c3e9d87c9e08a7
║  ed258c1bcfd4f1b570f653872492246f57b20c5dac205b7febe2db60da20948ac6458e25d14568b417bf34d58854096c3e9a319ec8e21bdf059ddaefc08b15fa
║  25dc5623641620f3760050d826979fffaa34ffe66578429415148b8ffd6a04cf5d0eacb474fa3b41a85527a011206df833e175a4426928048b8183c6beb44a70
║  3a8898dc4e4a0ca8cfdd3225718928d779da7a9e65d7ad64eae8d21337c378ec892d1894c26a4f11b8484680edad2aa08c7177e4ca301209f3e01cdd453323af
║  1e9884dc004dd5fe115e47d4db4b72b14d6a74ab432fb7198b72ce3a117833b093c381dbe6fcd47ffc9afbfd2d26d5ac8d8e99d03fb615fdbacf3fdec1b805e5
║  0ab3d7063254a595993619144bb816dcab4211063ae47e4a04fcf0baafdfe0df43e0c002b70ab61ae8678711af892c626fd85c3375913ad1421ef9622061578d
║  9128c294a421a19c36e5ac3af1008ba11d953af62f7e67222a8bac8f487a0ad76fe3871781683d4095858d2d6e2076aa9ccdfab40eed75f1e9a3b554481f6bd5
║  421bddc6dd0f02b8e416e2f0b221d50d8e8181c1b6ca46cccd44a87e2fdd2689eb32b5bed2dfb327343f9f316e9e6f25860b2ef2c43d03b576870565a360d3e8
║  62e4dfd43d5ba3d58b15da7b57cc9a32ef93ede02141c1cab9b565d6ba944bf4d85d1e442535495524eed0e87fb27375923ef94e760f8db2c316c34df68efa42
║  392ec2ebf7b5e106d450e6accf26d73a53802bab9df9a295aa459dbaba0d4915f3f445aeeb438b4dd0f0e01c55dcfb51af2d4191e2a52d54201320db06eeacb0
║  82018075c068bb050ce441a9cf6250c1d01455d9c7c565de14c16e25db4226a67e4a74917932801211a58d4560c9738e131b97030d923ee8a7282bf9f1f71693
║  0e283c589ba0a3a4c3cbe60c57adb70c0e313c5b6f82e3365c777c80d20e205b687a8ac6e4f0fc6a82071d4379aae4ecfb59a5c9000000000000000000000000
║  00000000000000000000000b0f171d27293134
╚═══ 1 ═══╝
```
