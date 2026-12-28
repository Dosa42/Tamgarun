# Status, 28 December 2026

Scope: `../src/primitives.uagl`, 361 functions. Proved: 255 functions, which are the 91 Keccak, SHA-3, SHAKE and ML-KEM
functions, the 154 ML-DSA functions and the 10 SHA-512 functions: every function of the
source for FIPS 202, FIPS 203 and FIPS 204.

For 253 of the 255 functions the proved program is the code in this source. `_mldsa87_sign_core` and `mldsa65_sign_mu` test the
range of s1 and s2, and `mldsa65_sign_mu` erases its global objects; their theorems are about the code without these statements
(`README.md`, "ML-DSA: signing"). The theorems of `crypto_sign`, `mldsa87_sign_internal`, `mldsa87_sign_ctx`, `mldsa87_sign_mu`,
`mldsa87_hash_sign_sha512` and `mldsa87_prehash_sign` use the one of `_mldsa87_sign_core`.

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
| Signing | 1 and 1 | `ML-DSA.Sign_internal` from μ on: the rejection loop, the encoding of the signature, and for ML-DSA-87 the erasing of the global objects; without the range check of s1 and s2 |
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
| the assembly of every function in scope compared by a tool with the program extracted from the source | `tools/uagl2ec.py --asm` |
| the delivered library rebuilt from the source byte for byte; the same code from three implementations of the assembler | `../rebuild.sh` |

| Only in libjade | Where |
|---|---|
| AVX2 code, ML-DSA-44 | `src/mlkem/avx2`, `src/mldsa/avx2` |
| a compiler with a correctness proof in Rocq | `docs/assurance.md` |
| security theorems for ML-DSA and, for 768 and 1024, ML-KEM | `proofs/mldsa/security`, `proofs/mlkem/security` |
| constant time and speculative constant time by a type system | `jasmin-ct`, `docs/assurance.md` |

## Next

The proofs of `_mldsa87_sign_core` and `mldsa65_sign_mu` with the range check of s1 and s2 and the erasing. The library on AArch64 hardware: timing. Results so far: next section.

## Checked by tools

| Property | Means | Result |
|---|---|---|
| The assembly implements the program extracted from the source | symbolic execution of all 255 functions, `tools/uagl2ec.py --asm` | equal |
| Secret-dependent branches and addresses in the assembly of ML-KEM, of ML-DSA with its exported functions and of SHA-512 | information-flow analysis of 52 entry points, `tools/uaglct.py` | none; declassified values: see the next section |
| No division and no shift amount with a secret operand | same | 0 sites |
| Library `7ed3d6a9d072…`, the machine code of this repository in all 361 functions, Galaxy S23 Ultra, 28 December 2026 | official vectors, random inputs against RustCrypto and dalek, `EVIDENCE.md` | 361 of 361 functions, 871,088,126 calls, no wrong result |
| Object `ccdf94651d10…` on Cortex-A53 and Cortex-A73, Galaxy A8, 27 December 2026 | NIST vectors and random keys, `EVIDENCE.md` | 2,683 of 2,683 tests passed, each on both cores; the run was stopped by hand, 289 tests had not run |
| Object `828929f7…` on Cortex-A53 and Cortex-A73, 3 December 2026 | record of the owner, TAMGARUN, `EVIDENCE.md` | official vectors 4,887 of 4,887 on each core; 79,859 differential and hosted tests, 0 failed; Wycheproof and CCTV 2,990 of 3,001. The other 11: 9 X25519 vectors, which pass in this repository, and 2 ML-DSA-87 vectors with a private key out of range, which this repository refuses |
| Ed25519, 130 inputs that a strict RFC 8032 verifier rejects | the same record | accepted by UAGL: 0; by OpenSSL: 12 |
| Official test vectors, object `5fdc0bc86779…`, AArch64 emulation | NIST ACVP, RFC vectors, Wycheproof, CCTV; `EVIDENCE.md` | SHA-256, HMAC, HKDF, X25519, Ed25519, AES-256-GCM, ChaCha20-Poly1305: 4,083 of 4,083; ML-KEM 4,452 of 4,452, SHA-3 and SHAKE 997 of 997, SHA-512 1,025 of 1,025, ML-DSA 1,107 of 1,107 |
| Official test vectors, object `ccdf94651d10…`, x86-64 translation | NIST ACVP and CAVP, Wycheproof, CCTV; `EVIDENCE.md` | ML-KEM 4,635 of 4,635, SHA-3 and SHAKE 4,589 of 4,589, SHA-512 1,282 of 1,282, ML-DSA-87 631 of 633, ML-DSA-65 598 of 600; the other 4 have a private key out of range, which this object signs with |
| The emitter of the assembler, modelled and proved: no conditional branch for an expression, no `MUL` for a 64-bit product of two narrower operands | theorems of the owner on rules K05 and K03 in Coq, HOL4, Isabelle and Lean, `EVIDENCE.md` | 8 capsules, 24 of 24 passed |
| Frames balanced, scratch registers restored, sub-word values extended | rules K01, K02 and K04 of the owner's `ufa_baremetal` checker | hold in the 91 ML-KEM, SHA-3 and SHAKE functions |
| The delivered library is exactly what the source builds to | every step repeated, `../rebuild.sh` | `primitives.s` and `primitives.o` identical byte for byte |
| The machine code does not depend on one tool | UAGL assembler in Rust, Python and C; GNU `as` 2.42, LLVM 18.1 | same code, data and 2,529 relocations |

## Constant time in ML-DSA

In the exported signing functions sk, rnd, the message, ctx and mu are labelled secret, in SHA-512 the message. Lengths and all inputs of verification
are public.

Declassified values, each with its reason:

| Value | Reason |
|---|---|
| ρ | part of pk |
| which half bytes `ExpandS` rejects: 15 for η = 2, 9 and above for η = 4 | Algorithm 31 samples until 256 values are accepted. A rejection says nothing about the accepted half bytes, whose values stay secret. 4 branches in `rej_eta` |
| c~ of every attempt | `SampleInBall` branches on its hash |
| the coefficient at which a norm test fails | `poly_chknorm` returns there and the attempt is discarded, or, in the test of s1 and s2, the private key is refused. The absolute value is taken without a branch, so the sign stays secret. 1 branch in each set |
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
| `_mldsa87_sign_core` | 1,152 of 2,064 | erased, except the matrix |
| `mldsa65_sign_mu` | 1,200 of 2,080 | erased, except the matrix, when it returns 0 or −1 |
| exported signing functions of ML-DSA-87 | 1,248 of 2,144; with SHA-512 1,504 | erased by `_mldsa87_sign_core` |


```
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ STATUS.md ◇
║  kapsam ─ 12958 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f1a23e303a1b8797579e455280cef63cb838b5d4777698710134598c3f340c30694fee3bb2894f41fad917670831f23759b42d1cb093feab6f8713564c505000
║
║  f0ed9d5539c099567306e66b6850c9bb6b65fbc645b6f4060a429d986303de893441f45a81807a30427c71ce4a78684b345db67e39de14a8f013d86fe8cd18b0
║  3abfd0556e1f0033235d936424f12bf3293ff0c952b5877e32e4858ed3570270fbf7a794bd3e65508f7990d9904b44ca5e8c8d4570db1349fd89f7b2b20210e8
║  acd2ef3ee79dfa3ec9d25081f1019a425c8d745c1f6b13f692770c54688b753469786a7ebb7db5544faf19e8b07d58999b57990d124fa86f1c24e7ffb4326f5d
║  053b7277feaba1699f08937964e62462939b7cd50e73f7bce18d90efd07d429246169e726f02e2e1c504ebfc7b71a672940b03fe85534cc815e3d6ba2ead36e2
║  45d393b3bae375c5ae1527ab642c922208f4e588c337430f83dec635f04cdb608ac4e44ab07ee5ff15667cacdf8439d719fbabadf82bfd73553a7961dde2b8cf
║  1b28722db5e1e6ec7ffd35c9aa5992749a56f50d298987abdb334c80ca63fd272f9879f2db1e855b364b46bf0ebec9264a0e8ebb4588ad51879df4a2be39c9d0
║  001a56236b942ad1a1f516ecd697509c1337c4604404b6ca8b90fc0b51b2129d03d632d40cf670460bf6e5bef412360ea6c43bfcb2b34be1ab76dd8b2d0a7d37
║  687c29dd248373cbd703b7f741451b96518c52493dc2582e82c25e04c2bde73e3b52710a42bb955697bffbd5382e41708399dc241a2d9ddd63ee18d3d2b99463
║  69f3eea8c15e2452160eb5ca862b7ba2780ce7bcb1825029dc88b14942ec124cd2e03a4df2413964406997f1185a6b46ef571e16171b27ce61bfd422a8a013e3
║  02fad2f2d2f5af7775eabe834efb077b7ddcf467e592b58e2f2984adcc758319fd84ae8fb903cabf896c7b4f0c83c219d2def7f2239da0872a373c01b9377227
║  9536efe5d990b7a64472a4c8729c249514da5e1b124bcd7cb20707041ebf1e7efb6ec0c9e291f67dc268d88c2ebca5232f53c39874495dd16d284f43ebeba1c4
║  49cccab0bbe20b6305ac202936f42f4fd19f16810831883bce07f1c3e0b73c72b65a5407ab0929d379fcd60603f44f9dc30d2a61c808fbbb352b9e21ec6e033d
║  bab5ff8e10b3471da99087a67ada2b016c851864a592d81114985c4442427a0dd998560e89b59e0a519451f5a59cf7e1b175c13d5466f4e16c4f2261e26eedbf
║  c2855153333a5d321c5cc9fb3337c697122afcdbaf557e09ca4798f2ac2fe0a75590b6614bb7198785b1714e4b60c0f1ed1ba71c676aad409fe6f148ff59c490
║  c3c632d99d3261045e17c21b3f8611ff2dc1c1821cb96ae88806b894b5a8831914e879034a7979718c9f1113c9a51bf7718ece6461f08f25c7237bb7f17f4e62
║  b78e16600feed90b00e4ee5526032c8ca3ae98e0f5eaa9f519c5a88ccfbea1e8f04ccc589b067b94e35d645ace47a66282a1598f197261bcf1c00a6943f54a98
║  0b60faea2e1b4567cceb03672e0dc5dc4b89d89415ac44136074888b94b53af5d75c70e4e37760cdddbe98b4670b865dfb7cc876d3c5235ca3a4b80058fe0dda
║  9050e6857a313a983f76ea52529bad33e779c477350b9f118827cf76be801d92ffd5556e8132507d42858f5c3e7425d3e2f054f09515bb140344e2db7d601eb5
║  91e1e4ec3a8f48986d9d0fb7b6f8626d6105b5d9836b4d7cdf50b8b1f688863a45eca46d7278ddf3ef14e8f7d4609bb076f5e1b87ef7bb423f22136f9719e812
║  6e80695f5b381e2720dee1250ef12bbdf4fca6ef3fa0294d2270567797b85b39d687f198692c2eb9802bcf937836de1b30e7a15352b2ef81ce0cee73711465c5
║  8419b1bab23c96af204d49aa02a80dd48008d110a7f5f345e57f191bb3dc29c08d79c1ff99f7f840b3b37b0b53861752f6820649de081c120c2cc41f331ae111
║  5e0ecc22b475f23dd3e0f67791a12b4083ce86c4b89b0b432bbbd2806d7dbfa7e1597c0cecdd05bd41f3ffcbb4829e0e90ab171ec274485da70957e219bae828
║  4ca3b254a92362b11fb9443f1fd7621bad80d56bf8530b9e37a42fb4ace3d06076d7b5e9eb3e29d5030e3e6447f2e38caaf2f9e41fa31003726e5fc1714993a2
║  e858bf9695f8756f0422427393d968f81e1a69ac2e91a0c28136951872f215d05a00fb873b1928398d2e3f63c581380191b68b319fe8a0927c504261e87dfecd
║  9ccc85dd8bd10c43bf720e3bb87d930fee9566cc6938cf124d30eb3be0f00da52e491eb5b97cbfa34816acb9447b6f2641d0d8767c36a19f3c61044698700c04
║  92779095a42392fcfcb7b118725bd1747569fff1018edcfeeba042529203b39824f97aa3afabf6b8886deffc71b2024dc0071fe74ec9acdd9fe4dfadefac3264
║  2ced236f95bbb86eec4c0360e879831299f8580b847c30390a61fbddab3d2a4902d7525bf42e5cc38d7ec172806dfe8c1cb35b97d547f0f6a0c3dbcb399c0ac5
║  d175a30101fbc88b174185e34b21c00f4835b76e3cb9374e059f86bda68aa34a7a8245890a1566e254668dd5f09ae1a7d8997553582934b56bc1314318a54833
║  34ce0f2745aff3f1e11d1cb1dd710f1cc7328ba9b6a94bb8375e25c553452f4ed69b1fd881848420b7868f25cf7a00f6d50714ff71169eff5a23a9f117050743
║  1ad94d2e289af9d1e8c887cbf490569a74697131af734999c4c65e02ac7fd3e743fcaada9f9d4f5228bffef5a7ebd8b97558777df73bee4e880179dc3995fd79
║  01e24105228444ef8d95d037b58e0ea44dae8c6027cbdcd360ae71be52702d394337d1662f2030c5745a3036fb3f977b7b62567f2928fe82f79d71ebbc23a5c2
║  e04474d9890bc0ead665e150724da0b4d4d222fa0f0d22589d2c80f8bfb7c9e5c8feaf897c833fbc2d5f3e366940b28c626e8603b615e76316748fdd4062b8f2
║  5eb6771f1cc0c0cbc6ae51a7cf799c6d01316a6c14788a9e6f3cc81555a4c8f7583612768b4d6288a42482c7d01cb59fdc4ef9240dc65e6332de9ad7dcefb4e6
║  d90ad4b27f16e730ff2c9b637f5f653b5f1752371619792d0ce7263590c4518510f6bf8cb413d0188b4005b2dd7163ccfbb9da68186b5f0ca46f1d57434ff976
║  e38c28cf547ce19d4470533ef1a544805fca03952f2fb56e813d193b0d83c394d509a595204b9fe2de5a2196b0a150f4d9986082dd8c67d8161c9c578e389616
║  306dcc0b544eede6a2a0d624a39a80a58583047c857f2da337e0b5509cd5f3a960398004890186a44a8a89ae9ddd1f330737d86238964025681d34d819d30855
║  fbd5e0857da71b4ed7c1292e5206a9b454dd9d855bf90b5e56b46f16989fe39d4b0bf206802b95159fe42b9900f5eccd026be4a6b557f8037ee00f7e24f22fab
║  176b2faee1eeab38600c812f158d20378dec726b7758c46607d3af2565597f17adf0b7950abe8425039ed7e7ff9266c8ad0720aa4cf85080e4177cc32fe273dd
║  ee007ab42af18a27299f900d4cc0dfa2ffa4c3819fdaf4f7cd6bc26272192460490d03fba8e23f0a3cb715527eedb95dbbff45c2408537ddc190a6e90a17ceec
║  8feb4c310af30092c064d2d9243c62a1ecfd13eb669fbd2b988a1147a5d838b4a2fd706f1a30ac2aea2a4f7ce967705344cd259638fe081a88e4a62c4497ab6b
║  a001aac870bed3d5ab0139f6ecfed5febb9eb54701cd2766328116616e066d10f051d7f499fd2f2b4de8be2506992e95a662ad6c0795c4aee845cf62ec2736b0
║  bed3033018af0a8dd60f6bc427a98fbbf972314a59d3c0c5f9f603c9111aec0d462608ccff833c0b8dd43d3b75aecdf9012bcfa644c78a09b17bf6fbf03e71ee
║  ea294d7b7c519885390cbac8f84abde63d14dc3a57a84d4202f300c40d4faf6c32a02980d20f4bfbae3319dd2ea4516e0011a159c6d0915efea0c6eaab0be180
║  ed355d50bff384440f0855b42298c5c943a150ca2155a62aa40193f32f64ab4c671302c4cfe686a949a3d116cd5bd8286b4385c2ec24fa81e571531920d429d9
║  3dd0e2ae61807b6895322a05ccf4cb13707a45310814a72b8866ea46ff3ef39136e8606d28ca464d48ef159d1dde91047e85d14e6c5826a8e44103b608462b61
║  87d9c9bf7c03f64e165f66504d5afc047d46dd21d8f19cfff2bbde951fb657dab329d2f212536c950c747c2380def5d353c8d73ac5c7c0dd3e2dc105d6a37030
║  17e9db83738d1293ae08df6c9100d47b342e3e67b8dc5ccbb21e6748fb57516ae7e445035b3a8f7910848f1ba13306d089fcc7c1a668d5c99d5a1305b9f56ae2
║  794c2b887701bf8c898311429bde1993fe3c3024dbb7aa51ffcbebc46c2e300c70fd5083449076959bd44059e3a8de248324394308b8ad0974e0c8a45c10ffca
║  70f9aac5b81f127a5c921a64698bdddeaaa714d35fff3cae38db9c426978d85d0370a3f879eb684b080297e0abaa1cad7aecc39b1be580c985366d767dd0b456
║  fae9f2821e7641a4dd181b4a6eb761089e88d31e461a9bd49b3493542f28ff577d23b79cc49dd6cc60ea211dcda79a9f2be4909b9313f0ed242cdd93811e55b8
║  a5c7a8909fff289daf02095b177e4d02de48c5acc6ffd876647c9268e61875352748d55318e7b6421e80800b56a08b3161b3e9612712ed2ad12b0e377bc426ee
║  c6127586928e3d53e77b6c61a37fc706332016edae7f41bae27dee0c3005f22439e4d29f20cbb85e6e5a0b85bae90c1f1312d23ef8403a31c7cb13c178ed201b
║  8ec9ef22313d4870fef8330de545037a3c599192cf7b3cf9827977401f8b8aea746258e2f693ee8f589568366d6431a723dcd3530b715ff151aef897cb280701
║  ed1439a1c58f5f34b6027f940e3403572cd7519bee2c8c1ee33a08c0804e4e7e0156022345dac8e1070fab532ce46f9a708d952ca329309346786d49969b11f6
║  c2627275c9b1873393190d98fd14e3ae92d6136268b38715fc595c162878d16af60a17e1dc8cb63a5f31e51526a79c5a28d290c2c76b175f745ec0d6ded626a3
║  37517eec7ea48b6cc25d084597fca1dc1773113faa31e23ceeb305862563001ae96fb31938d016db5c24a4551ed5c11c2b3c93494f470691e1c1a14d0454ec6b
║  69b05a8881080464a9ccadcfb5e8d5ddf2373037f91224ea1cea20ec08f49cdcf89ce67333cdb0e1e16a099afc617cb9bd0a67e4764905646d0267dcc71e95eb
║  ad6142d3e7948d362a118fa32a94fd1f8b7f467295dd390ae73d9eaa88d3aed7fffb1d96f2ce87361d073518a7e0d76f2cd2cec1790d55371f3c59537b5ad9f4
║  3bef2e02c5ec294a3b508b89d1fd848c74f14b7c67b85fd8e96fb7d61d7def27fe8a6be7220f76df40752c0eafbf8d7694b8e8a91fef0cdba032522d0b3d2d24
║  e9b396428caf48bec6adf3a39db2a2d30bf96ad02262d5071d01ac506ac8e66a2494ea4e2a2cb0d2f920d25b10404f5e4a20433c5453d685925eb14e0317036a
║  bcd49f92489bc09b05bf6c6796ecb1fa2a10e1f693d402a01db02cf254b84ff0e03b02056b9b395511772c862aeb6ff818fcae3883f91aa3cd1ebaefe19895f6
║  fdf630055af8e7da65978b91d1b0a06c1b77d5cfadb515898372b457d24749a25fdbb7aa895e54279f6beef5631c99e9247d2562655eb1b72ac50628525b8af7
║  313d865818d6be2ef3246ed41f105280b19aab26f6d995abc0708459a9d09c464c3ca7de0d4b02eee9cc3b15e0e02f22ec70f0b968b0a8b646f822607da8516f
║  4244d357a256dd8ce62cc43e6046288ba656f065973d702a37e05ba42ff399c1424ff4c4da610ab487c71b82fa79a2bcf3e91b50af9c3e69c800f072606200ff
║  b00ce85ec0e8f438b307170d8a89ef517e095ecdb3f6afd928c0b24e0026c93ba4f8cac0f6262d9ae8aad7830e6e5035d7ed8eb9864bff5171c2917d058c2a65
║  2ae4b243bc74e53a84a243757b3d8f6bf5cd9f1a4b39e3522f5229ba3bfdfc6a421f3de337375cd1c78e3f8f541f873234b66c4f34d35515bef270c63834831f
║  d5f458b025f0a1f80a29bc0e376e152dc6c0637f57933585dd3aaa606923a067646c7fc4e1efea4201c286843126bd103f1318f5ae5607944283075395f78698
║  9054c805c43e1adea1ebf08b43b6db83624a6ff58b63c36b8f12fd7a002d4f371f0d38c2c8638060fc999e4384da1199af21c83a3c8bc899e92726ebb4e82237
║  0d318b1ac8216449df8b86e8c603b85b22d7a7f13a477591345908fdae3cfb1828b7bafdc55aef244a57ff16cca8017c18a0ced4a26de0a6d2e1726b7d82b269
║  52d01c13c0855be40ac70ca817ef15be1ff286d8e8a200c245a696b6f70fbea7a80bf962dbd57d281614941c48eeae692a5dd21166f503bcff4a1553df8392e1
║  a7c25184ce0a1b2412336bdb01949363fb117d674e1f60fd21125c75833e618fc614fb32227190a596fedfdfb44042cd38cdf7acf5f50382775b30371744d9ca
║  13152f3b9295359e133b5e646581d7ea599b032c3e41510b7986bd0f2531416caab9f51c32344852676cc9dd0000000000000000000000000000000000000000
║  000000000000000000000006081012171b232c
╚═══ 1 ═══╝
```
