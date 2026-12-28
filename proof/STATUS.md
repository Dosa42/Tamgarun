# Status, 28 December 2026

Scope: `../src/primitives.uagl`, 361 functions. Proved: 255 functions, which are the 91 Keccak, SHA-3, SHAKE and ML-KEM
functions, the 154 ML-DSA functions and the 10 SHA-512 functions: every function of the
source for FIPS 202, FIPS 203 and FIPS 204.

For 247 of the 255 functions the theorems are about the code in this source. `_mldsa87_sign_core` and `mldsa65_sign_mu` test the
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
║  kapsam ─ 12959 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f3c3e68bfcac1ab3a0ac65611f8d75f8af97169d92163b35dd1ca050e2ff16cb407063c2f6abf12989add6d540fc59ba6fe75dfd72aeb20f482b2f3bca068c0c
║
║  99e4d1cb943cfc13b0623f42c7d67118237a0bfd839eca33864e1fd3374449df9803cdac22506afcd0b31abe3a81770c45fb0a9eeecb5e51ef5f299e81a32fa5
║  e905d14e76952b1e3aa1f267c86eabbe5675bf931d70ed9aae63fc8507c19c1ffb987f5ba3be31b80c7d3ca2896f68c8f79144654f789045198b58194119ef7b
║  658c1bbd613a2a44f0cb57e7c9ac449d8ea4141c88ec69567c140e9d49cd0fdfb90b7f5a1a6f64d4376f215472c26a30be85c2b80cbad174303215ae6976a34f
║  935fada72a849d1409616dcec6a5cc1d33614c213d8d3249a206e157fab28873ae3e8643e5f72ccca8339e9b39201d7c5eae79fa3866ccaf35f443622d2296e0
║  8f63f23c1666d893603a4153ad1d71b3f41b0f7fb9d31df9f7065425934e86651879097318ed1bb4d0cdb2eaecb33d1ee38b5447db7d118652fbcc257c03b60a
║  bc9ece3ddaac7c108341ae3bf1e4e029f73fc39ca3e0c27454458e33d7aed8eb8c910a5ce739946ad67933cff1e507d13efd020fccf43fc43584b94c3f0edb10
║  c650292bf425969e2d7034a17edbf1639c9243f703c55fdb8df479859ae23cd27a3ad1e3910261c40ddd87f6e8d4b18c2769abf85688ce1ffae502409833a5f8
║  cf9cfcb31169a1de8a0ab727c613d744f6e642b4bb038ac6aa8a91c4c74b240b2bffc3187f2c940c37d80b54ca2e8ea42edf1b8e02c0dbfc7b04a56057db8077
║  439d4244d223d8c7aa03ca60b2220585ee3724bbbc2bb013fb9da6d59ffe8f49168db141d818d1077baadafd1ffe7b015a44579b32b7153c3e49b87314bb8a4a
║  d212e820b06567a32b849cf0cfb09830245b9ccb9e276370ffdd0714266b8a39a3bfe2734afe60b47ed38a2de50f606519d43756176715cdc7d4e92536bae623
║  8fc137c643c26731b88d3c27ea90d111a68fa6d3dca998fe6c3dadb70ff8f3de6e43290da31f76382620f30dfe6dd27296f69084a9683dfc4588a342577abbc9
║  85c4764e10a61de363078cd6897280ed4c33cc66cfce01e2d66aa7ff78250a30c90638193a87407deae0779a4d313d9e96c6405368ba44824cccf8aaab234cb2
║  e0e08a8660768db7ca20e0f9bfa46fca8746506b3eff59229427a94414bff49041af67ceb07b3d7ecb1b738b6db33c7dcebfa8adbb4465db2c04c47e5e4df803
║  d79ae89b9a69b3fc13ff14ee0a0490a74eb2e3b4ebad2e1b0cc976051d08d555ea0dbb7636dac09a5e56e7ce8c15b6356dc66a91a9811d9640f12bfa4d8bbc29
║  c10944eca04846492fe5b58140b47004a7fa8eb477ee429ab82f279b48cf253776396896296dd043fd831919c3d479d1d4103f00598f5df4e2ff5326d741f44f
║  39d341843f919715f798dac4da3de22f537344bd33db0be67189afd31d2dfdd2b83bc251c18cc3c42bc207e633891d4d15c8a1287ea0c41f1d5e69c9838be34e
║  43dd4b61abd6120aa9e4874ebb5dd4111bb240f573f3017f2eac7a29f2e04e101df60ae2c2db9707f5aba4dfa187a7bfb36ffbc90fb3de3c60678dbc84b72199
║  65f4997eb8d289e5b24965baa38b70f69ca645daade92be76eaa12db306d998cf66a1686b38cd589eba7b35003e41ffe4aa072102a7e17f5e33d82b78432c3a2
║  26ea57868cb98dcc30ac19cfea5a9d128a7d3655618c36ca4e3a7d1b63267dd49a71d59363f8a223e2181cbdc2a360c6ea2b665df0bb805a60a9bc0572ca10ff
║  762e52cad93225bc9204950b44dbadcd8aa92ad019a8c7fcfc2b874f28e63fc0309838a79d6958dff8d2af21c90c094defda85057f61811a2c4e9f7220631110
║  5e397e3e1ebc7577414da092410159a679cb812162e0956042d4c8edce12bd83576559a32fabf67ad1d37141d10219539d22b005137cc308f62a2686220ea5af
║  5223b78647358cc58cbe846b69fec9119ea1e86ab9250ab8942d52c4a4860a5b8756525fbb37698a54f649adc1394e6d042e1852decd74f2211c129f6601d467
║  f8af409987d2fb3dbee1ec44c4763eebe0938d410318404e21f7fcf0ec9d8466536e3a6859ea63e5d946a50f318af9aa44db7dde088c2da698cb85e7fa4b128a
║  8ec9ecff22da514e347108addbf24187dff0f0683bb53bc90fdfa068bae30fa6dc8212e6e5bbe2466ae91369a02c81c62d09596936664545938d6bcaac47baf4
║  68197e3f6958d9bc9ea63e387fca870c1689dac93ea45e5e9afb48441b3bb69f50fd6ea01420cf87643860c83701b4294c09526335c6fd10e3497ab7a40185a2
║  f6ea3c9ce5beb89c35fab7f3ea63fff93bb3e80bb2be34774b083cd2caee399c1c85bb91ada3ca0e246043e7b51937e351d57f1f3918309ce99aecca69b2c043
║  b31c83e137af12be1b9ab1ee405ff0fd03886de073c6565c07d0f93401c85f1ff5aea12b18f87a37df3444513dcabd5e5be99f312bfd91b534ef7d862416a03f
║  5b9fb4ad84c29194effc6dd20bedbe6bc7b63034448c4c2d5cad434ed26ba379e4aa02c34acca845fc5b6aa11105edd58221de08637d20de26762970b7ccbd89
║  6819f126a122b61a8ae1d6dccdb1aea73c516350bb66409f4f77d645245b52c87b6aaa438603cc1c48e3b4dd9566aa0f4b91ccb43071390669c9240817ce0c01
║  791db83e2898c6d769e7b44b2cfe48b234a425720e9a93b3f451e49f2848af377f37edf3fbb2067f307e3ea615caec78d742f02a7f5862902cf21b0b57f4840c
║  be8961db466cedb46c958196972fb2f297e29ae2e2e68e4c6a3f502d441a458e7dd66ec3fc4d86c855f6772d70b5cdcb4d41e3cebc3f7d6f64a2700e71ead3eb
║  3f6092cd2217540f5111d067e531eac94a43d074d7aa10aac45717b58adc4af137b6b4c64da0e814b822c54b068b160fb6488b7e501ccd3e4902aacdb31d77d6
║  a5ca522d5146f6ccd93d6450b7fa553e865bbdb995585d68b2172903be647d129dfed3f6581c97dd7be2d58a89b02c66c77e0d5f57193d5e90329376500fce1b
║  d8e7f0cca7d2a4e47022dd0bbb6148f52ff8723dc8abf4f3280dd48798dffd167cf493fe47076d2bdb96d225f85d55ca81b4bb92db5c1fba2560bce76dc6a196
║  ead6d053b4725836680bfb62faebfee6a7d9739c5ab4e45f6c2188e3d2e460e09fca819871fd90f60f2025d2438e6d40fe87c277a2403f07f7343a13be39d714
║  2ba08631c3e3e3174866bd1d5196f8eb54c434b32578f427206323e08655da5289f7c6ee2cccfb055e62b6a02c6409dc74ca4e440b787100baecb3d4f85b224c
║  155d61bcc024ab326823f71e74312615e3448345c6364a30bf81a38a1d44dbd93dc961ff8b08a152b4f73f95fc5b005c701bcf2d041107eb9e927b85f22dd1ba
║  d88982041feaaa37f1a31067d7de8163355bda00eb19ca5dcc8642b779d24e22e07c7f3f9afc34f865c7c9a61b31a2296bcc1140ec1d4d6bc42fb8e496b4e4ba
║  40a11c059558d8c8f01bbe479e4a8b7e7f0c8a04be9a367db984192f6e7f53773ca255d37b0079aa9ab30aa3646bf860774ea1c676948501940a3cc6bf01eec6
║  293778798fac2fb61abf98b496b0b7713b5781e3be2f6656e3d81029179877f4e47afcaba3bd84893030a54054f2b31108524493921e197a5be15b5d9c71d80c
║  39a9aa7363b10c29e23493056bdaf99aee614edebdb3ff52a70405de41dd1f634e186ec45692c2b12be8fb827d9e0bf7248a1969f7fc9fc090e789ec1ebda946
║  2cd28cd11c5a3d033d7f6610b0071bce16a825734a44c68b0f2156cd694803f50aa36ef2de803b29d39513f10c10f21bdf547f99d29ba8626b0ed893616d4eea
║  ed6c2ceec8e2fc5d90e542a356455ff7e4d100272c009ba86ef006318066a4481fdfc37afc88d43468f311328a5b46981bb7f007938840011f40de1ffc73e1b1
║  f25dc7a771eb6fe110811c9a17d73e6351876e0531d85a5f28b8094cafea3e2baeac6269c0ea983e51797a2be18ebabcda75dd3e09f4c432d9f2d7e8c38a7130
║  2c33002d7e3d123a602262b7f89bb45dc91a4012eb997e12d258527d8891fd26a6a7670dfaa75723b6a2c2af9189deb199e90b24bcdf9977c77ee31bc0d3bf8d
║  86b084df01f6200eaa8aac84345ee2826a6c24feaa5f30db9b5917b0db1ef62b954edc86ab72a608c952a0c0b0c456958c6c916fa17fd1ec5200aaafc65af162
║  8e9ca21963c1ed03ef66e62ebbee12925788aee7677d256fe4b4319c9617abf9f75ab3d9f91dd740a8c426dcddab1f4df32938d1930ccc17209d5a1a12219947
║  7d369ced04ebc6fd5dbdcc1e11edad8d3e4ac305daa4df579dc4ce65cbc08b83c25448545df48c77849a761136f98b9a1279e8a37fc231bce7a3c00cc4a59678
║  e27a69a2819d40dc59637c1dc5903377b82ccd338501b7c31063eba8064722eb30bad247acacb09b18901e3b7d9c5c5c204cc06ece6f2c563ff05641a00290c2
║  aa27032acb044b7323c66a56c0aa8dd68fa2b696ed360bdf535f0949defea91056d7c2d7062c857a1184c75eb96728376713f6830925ffe3010dc2c70c478eb3
║  a3524d3a3ebf675523a88108a171a93be7ed9c3f52c91ecb0285c7364457724481323e8800a1bbc5b9791a01c34ffceade0be64fb6a4b08bb994a8f596930182
║  a7042f7df6c23a2daa6fa523713253af23f103cd7e8f06fb362f9dc0ccbb2c3dba5dce18f6c7323ab3d8fac6d65518fd16d54eaa5ba45a8003e88fc1c20b9c49
║  ba1eb591ebcdb59fe1aacb83e79cc854bfce9bcb1d610399bf83ad022024f77151b21eaf1346cb69a9ee88cef4729eabdac396b1798927b8ff33d1f3e29109f0
║  b46f6f7bd4eb53645b902beae77e95d930b20d6d31c89d73b543a86e05c0bcc374ad1f83cf9bb0c0812b380d33741af26bd5268bf4ca781fc202c5e321fc038b
║  1794284fca4d53f830d833ada4dc24386d1371045f594724c9ae87ce578bc72ba6d2c0bd0c6b44fcd23648e1abf7ffd00b931afac00c33728b7617e7674abfd7
║  adcd84641abdbcde2eeae68d095619fedaed6859dd21a93b17749de9e1cb07e1233f23d2b94edf6fbefd622acf4b938d39c072676aa758d8b55171b02e084205
║  9a41153d68524ab9e478a9b514b0f4631660984911cf43452e21b2f0a1ed1c0b58b703ff0a5bcb623e651c2d1beef72a506e3ab5a152dc003afe6836927634a3
║  f96e2ad32d9a2c870f037932d83139e810e0e75ae30ea01aac79a003a3ca8e1e767a33bea8c580a8b743d0ccda580fe9fa9794d1a8e60ffc99e3b3141c86f664
║  f758c198f5b815ceb5a323114f8e810dbf68ff9838088801807d6fb3a73588052f504eb7b966641e004844bb340a45bd430b4298dc0daa0c52f7bc58f59be0bd
║  4a07912669c81e535d17e266b424f2da0b898207e55edffd2b12465b35f70948509d0a46c02257476be5c70bd2610f0995b5f313f6f7dbaa3d75050923964771
║  5c7f8699e200a089e9a597d99bc06586f0c253889c862bc4e972a0caa7ba497e33f2b02f1548a30731384dd97266ec012d76fcd7662b512396258cf3962926c7
║  6520f4e92a7279dcd0c6003c40f0613e3215c5e2bd04d325f9c30bb222500153f3cbdf70cb8f3cc076e81d380028f31a39be16da5c265cb809f63eccc016610a
║  259ccb9187cef7865e614d088273788aa2c0ecda8b35d0eb5205d76721a5ad31bad6f88d322bb07fb3cf83b9f376c0e093208ea0aa76f8e12508e6f5859318aa
║  3c0bb60b1b3f78b7275e654d768dcc589b25cdec6ac6fe524fa654883bb2c739a7217c09419610025be347284493ff22495ddc866dffcb107caff2ad294b8628
║  1f0e7b8aa533a7c57092ce94c00eb9ae6607190dbd175065ebbbfafe4df1f40eb8f5c42f9ce046d848970aa07f6a825e9c911decf8d74d89a0920602134b92a4
║  669d80d91ef74f3e50400058a26a1376ea654a1f30698b0cf71ddfeb3f7890aa9110758d56205b6d45df2b5a8045785a39a5ea316b5abcb0389c1e1445d6e915
║  88c645435d090a0e35221fc904bc204841c8fbf4ca94c29a7dd0e312686596e94489b50925fe7556b255db6350cdec3eda553db529cf45f6e1e4e06f6e9dda40
║  e50fa6ebaf7f487b7b802b422883b10b2c2cdd6d4d0661f878d5300d46aedddb6f875aaf5fc1ec3d3e2670f9f363990ef9962fdb9c4f2e48e6b4fa6eece1f6a9
║  b5ed4560b262ef22414d1ef77f9872365116b4041414fc9aa117a7d19913094a93b768903b6347c617c721ecc3f9ddd9463432ab0dd3cc7d4a544446e7075cc9
║  eaf24427a0d11bbe9ed23f89501b1d8129a780b60ee0b87cc894daa8945eb7346265036d4cac226b2905294d97838d3bbcdfbeb9708b4441baf5c8d70d783716
║  a659034e8690df1977bab0c0bddd6d7d6251f2d53168c2b78317b3e4207928584ac918e0f6443da5feeced15645ea7ec97e9f8b353ad6bab14aed93111a5e6a4
║  0220265c768993a8accd0a3a42161b4c63667d9fbac1fa057da0dbe9093540484b6c86898aa4d68fea030623778388f70c194455595af2fd0000000000000000
║  00000000000000000000000a0d171c27293038
╚═══ 1 ═══╝
```
