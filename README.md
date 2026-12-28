# Tamgarun

Tamgarun is a cryptographic library for AArch64, written in UAGL, a language with its own assembler. It implements ML-KEM, ML-DSA, SHA-3, SHAKE, SHA-2, HMAC, HKDF, X25519, Ed25519, AES-256-GCM and ChaCha20-Poly1305.

All ML-KEM, ML-DSA, SHA-3, SHAKE and SHA-512 functions are proved in EasyCrypt to compute what FIPS 203, FIPS 204, FIPS 202 and FIPS 180-4 specify. The assembly of each proved function is compared with the program in the proof, and the object file is reproducible from the source.

## Algorithms

| Standard | Algorithms | Functions | Proved |
|---|---|---|---|
| FIPS 203 | ML-KEM-512, ML-KEM-768, ML-KEM-1024 | 69 | key generation, encapsulation, decapsulation with implicit rejection, both key checks |
| FIPS 204 | ML-DSA-65, ML-DSA-87 | 154 | key generation, signing and verification with external μ; for ML-DSA-87 also with message and context, and HashML-DSA |
| FIPS 202 | SHA3-256, SHA3-512, SHAKE128, SHAKE256 | 22 | one-shot and incremental |
| FIPS 180-4 | SHA-512 | 10 | one-shot and incremental |

The other 106 functions of the source are SHA-256, HMAC, HKDF, X25519, Ed25519, AES-256-GCM and ChaCha20-Poly1305. They are tested with the vectors of NIST, the RFCs, Wycheproof and CCTV: 4,083 of 4,083 pass. Ed25519 verification is strict: it rejects S ≥ L, non-canonical public keys, and x = 0 with the sign bit set.

## Verification

| Step | Checked by | Result |
|---|---|---|
| FIPS 180-4, 202, 203, 204 to UAGL source | EasyCrypt: 2,441 lemmas and theorems, no `admit`, no axiom of its own | 255 of 255 functions |
| UAGL source to AArch64 assembly | `proof/tools/uagl2ec.py`: symbolic execution of the assembly, compared with the proved program | 255 of 255 functions |
| Assembly to object file | `rebuild.sh`: UAGL assemblers in Rust, Python and C, then GNU `as` | identical, SHA-256 `eb9bde0f6bec…` |
| Machine code on hardware | test runs on a Galaxy S23 Ultra and a Galaxy A8 | 361 of 361 functions |

The theorems hold for all inputs that satisfy the stated preconditions. They cover the return value for rejected inputs, array bounds, and that no memory is written outside the output, the stack range and the global objects of the function. The theorems, their preconditions and the trusted base are listed in [`proof/README.md`](proof/README.md).

Hardware runs: Galaxy S23 Ultra, 28 December 2026, 871,088,126 calls, no wrong result; Galaxy A8, 27 December 2026, 2,683 tests on each of Cortex-A53 and Cortex-A73, all passed. The object file and the results of each run are in [`proof/EVIDENCE.md`](proof/EVIDENCE.md#objects).

### Constant time

`proof/tools/uaglct.py` tracks secret data through the assembly from 52 entry points of ML-KEM, ML-DSA, SHAKE256 and SHA-512. No branch, memory address, division or shift amount depends on a secret. The values of ML-DSA that are treated as public are listed in [`proof/STATUS.md`](proof/STATUS.md) with the reason for each. The tool detects all 36 leaks planted to test it.

### Mutation testing

1,054 single changes to the source or the assembly, such as a wrong shift, a wrong constant or a missing reduction, are all rejected by the proofs or the tools. [`proof/EVIDENCE.md`](proof/EVIDENCE.md) lists them with the statement or the tool that rejects each one.

### Example

`mlkem_verify` compares the two ciphertexts in ML-KEM decapsulation:

```
△ mlkem_verify ○ a ─ @U8 ─ b ─ @U8 ─ n ─ U64 ─ U64 ═╗
║  · i ─ U64 ─ 0 ◇
║  · h ─ U64 ─ 0 ◇
║  · x ─ U64 ─ 0 ◇
║  · y ─ U64 ─ 0 ◇
║  · r ─ U64 ─ 0 ◇
║  ⁿ i < n ═╗
║  ║  x ─ a[i] ◇
║  ║  y ─ b[i] ◇
║  ║  h ─ h | (x ^ y) ◇
║  ║  i ─ i + 1 ◇
║  ╚═══ 2 ═══╝
║  r ─ (0 - h) >> 63 ◇
║  → r ◇
╚═══ 1 ═══╝
```

The theorem about it, in EasyCrypt:

```
phoare verify_ph (a b n : int) (m : global_mem_t) :
  [ UMlkemKem.f_mlkem_verify :
    to_uint v_a = a /\ to_uint v_b = b /\ v_n = W64.of_int n /\ 0 <= n < 4294967296 /\
    a + n <= W64.modulus /\ b + n <= W64.modulus /\ Glob.mem = m /\ UGhost.safe
    ==> res = (if mbytes m a n = mbytes m b n then W64.zero else W64.one) /\ Glob.mem = m /\
    UGhost.safe ] = 1%r.
```

The function returns 0 if and only if the two byte strings are equal. It terminates, reads only inside the two buffers and leaves memory unchanged.

## Building

```sh
git clone https://github.com/Dosa42/Tamgarun
cd Tamgarun
sh rebuild.sh
```

`rebuild.sh` assembles the source with each of the three assemblers, compares the object files and writes `build/libtamgarun.a`. It needs `cargo`, `python3`, `cc` and binutils for AArch64, and takes less than a minute.

## Usage

```c
#include "tamgarun.h"

uint8_t ek[1184], dk[2400], ct[1088], k1[32], k2[32];

mlkem768_keypair_derand(ek, dk, d_z);    /* d_z: 64 random bytes */
mlkem768_enc_derand(ct, k1, ek, m);      /* m: 32 random bytes; returns -1 if ek is not a valid key */
mlkem768_dec(k2, ct, dk);                /* k1 and k2 are equal */
```

The caller supplies the random bytes. [`examples/mlkem768.c`](examples/mlkem768.c) is a complete program:

```sh
aarch64-linux-gnu-gcc -O2 -Iinclude -static -o build/mlkem768 examples/mlkem768.c build/libtamgarun.a
```

## Checking the proofs

```sh
sh proof/check.sh
```

This extracts the programs from `src/primitives.uagl`, compares them with `asm/primitives.s`, runs the constant-time check and compiles the 206 EasyCrypt files. The full run takes about two hours on two cores. The comparison and the constant-time check need only `python3` and take two to three minutes. The versions of EasyCrypt and the provers are in [`proof/README.md`](proof/README.md#check).

`SHA256SUMS` holds the hash of every file and is signed with Ed25519 and ML-DSA-87:

```sh
python3 tools/verify_seal.py SHA256SUMS samet-dogan.acik && sha256sum -c SHA256SUMS
```

## Repository structure

| Path | Content |
|---|---|
| `src/primitives.uagl` | UAGL source of the library |
| `asm/primitives.s` | assembly generated from it |
| `include/tamgarun.h` | C interface |
| `assembler/` | UAGL assembler in Rust, Python and C |
| `proof/` | specifications, extracted programs, proofs, tools, logs |
| `examples/` | example programs |
| `tools/verify_seal.py` | signature check for `SHA256SUMS` |

## Security

See [`SECURITY.md`](SECURITY.md) for how to report a vulnerability.

## License

PolyForm Noncommercial License 1.0.0. Commercial use requires a commercial license. [`LICENSING.md`](LICENSING.md) lists the license of each path, including the third-party files in `proof/vendor/` and `proof/mldsa/vendor/`.

Copyright 2026 Samet Doğan. Authorship: [`proof/README.md`](proof/README.md#authorship).


```
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ README.md ◇
║  kapsam ─ 6721 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  57eb38adeca8fa6e35e36613a55c471e204c4b55b2bd7133459094870c530a608456092e71a1b27004990426e3d5c34f52a334e34b5f3f7ab6de9b9bb6d8ed02
║
║  e0cfa1a76863ca7033bc2a5b4d73efc4ff3214f16bf3d958e405193f4d6ee11527c31af15dde07cb301a9afbaee9d8a2448858b27fb898f3d7dbab6b24acfc7f
║  a5428197e510424a7927d2b252f7af0f1c8ba5ca175e1b6dc9b802798c2b83077698faf626f06009a12704803c6d5c600a0b00d13ad72ce83afe9cba098bf223
║  ce93b45e40f21a2479f9af3c7a766977aeda0168a990f13eb453cd217442ffab5ae2337c17934666897a9bf4b2475b7567b5e2e0cfe50a662baf9c3b2076e0ab
║  9834afa0d00612dc1b40145d3cd5cf1fd2edea9e5f6aea3cc832f4ca6629ed1d8e10f94b86b14b4c8b851e6298c1d60c166611489ffabe50b4b9a2c80d0a7570
║  e55df9e5e2334ebdd76d788e6c3220260b53b4b9382ef9b854fed4a0b560694a66fba8e160753b9beb35b0c1f36c7ec57bd484792a7f5d40abf82138577c0e10
║  1a04ffb2af12c3aa982f4dcde16d69bb51d98c542f50c3ff7db638bec5971fb040206b29d473708c51604cd2bf08da02d72cebe4b2d374d5759af8807da18eb2
║  d44f242404bb2594555d66869727b2eba0a311d029caa84eedf18e51ecceff877409ce1a0836d7b1f2923850497932e2f7b9dea7abb12ed20003e60572d7d179
║  e060ecfedf5565acd10f74805575e78b592337266d9a65ff6953235835c3cb0214efbd5551ff25b37b5835158616d30f1badf16208dc047295f3952296383178
║  7e5bea26c0030b88cfe90438929e08810d0f472fdb67d758cc6ab7a962b3cdd58d34cb07fa4cb89a555394a8b1d77ae762e42fdd10c771a8fb3f71fcdbfc8c3c
║  5a47670cc1b38bdf04519ffbda49397a544b1f39154d0003ec6d9e52be1c1d02f6ffa632d75a8103d0fc63b99f702efeb4a90fc44c8a8607c79e86dea5f9200f
║  3ca5b842e14d1f008d44725f9efda5949eb5d8b3141da051733d6b44972b60acd4799053514f6d482caf85baa826cbc7aec710b8b669c248780089445e54fedb
║  31274a572f452718b3821998b62fc63d99690bf77a0c004fa20c6c715128faf69eebd9eb9180f001e9678e65aced56ac9cfa2d2cc0ab6cbf0b722dc0c20119e2
║  86df748991329af7f053687438139c1e61e54066a5a54b9af5386ea3bc92174c7ecfd2909c1ea3a5c907d90495ea1cff1f7f2161dbb023070f93f639b805515b
║  808357d171e78879764002a2ae3ba2d04761266a158eb4bdad59987d63aa3d93d93faf57e0931d100884a28bbc5da48c78e33a94114f3de24285928a0390021e
║  a3e90296dcbcdc7c478e9fe6d54b6cc9bd91213c23d7909230edb76a3529e16ae1e00f96e59ca22f1dd4d9da080b4e37dd35f34cb76cc90a0dd997603a12f99a
║  a1d292387952375995d9dfebd2f34522f73628766d4bb960b6013b98c57d9e72194b329bea668ac51123922e24363dda90223033c54ecf5aa131d84ad37f5290
║  78e7fa9eabbc5dbf650273c20427452f2fa37c4302ad4fea19f08dcc41f4c2eacc276032b4b2cfffa6cec988389dca06e25fc6743caae8fb120a3e314b192469
║  c4770ecafb4d73c3900628211a6fea82900c8ab133031067fce815b96c480b64694cbc77a291eabd1d983c0777c9367ae6c6e6b9882f2de1dfec71caaca5ae13
║  86a063a7afa1d3fc66bace5a5c868cc79f474314174e970cabf6d930fc12af600264d8eeb31f0db811db31a49b5021b8fabba4624f2c1c4317e051f8861d4f25
║  f989569bbd7ecd33dc71c17c07a5dff894a5c9757c32c1dcb0826129177756af5de270255e65efb84feb19730aef6a3c0d75c20118a911e2594e46ae2d1f18f9
║  b8ae47cde6c659cefe6cacd4b6f755622c7b5a16b8de6f85af2dee8dc206a6adf1492fc28d03a02ed17031fe8cfc0b639b54a5998fc66062ef9b820bdabcdabc
║  dc4c2e22e319d3244887a04165e412a60eeb232d51fcfdc1a525ea961b1a75421e2e26c5c2b3d9bd09e99ed62db0029f791e7cfe6b4df92485cfb25cb2fb0334
║  c7504573fbb2baac453b3bc393a9483913c5250c6492a45245bd9eba2c13c8bf5f18f83eed18df658349c545ecd7d00e5586dd3a0e9671efcd0eba094022a154
║  4f9a22c87036a7e551e450e0cbfafaaf91970e92a790fac5aeed8cbefa7ea0326be12c7e46ec9bf679a0aba6c0222e3ffc26c0f5d6026699d06f204a4eba7681
║  7ec6a9a05b4d2cd801adb8d1ed3f7e1da55c4713d5b0136bc59afd8135aaf18791865ae8cfc458120713e944365f06c63f6c424c2ea8a81922b4c4d88ffc6608
║  fd7d796bf98a33d8702ae0855c6fdd4e1cfafd7f5f2765ddba0512bc6bd214a9e654cb4ae2cb7ced995e315406b15dc3f7048dd754e4e80f9cf152c7baddeccc
║  30e2b2fc677390970390704c396e0bf295d19591d78ae14beb342488a4b9d8570dc6df54d06e9bba54b818ab1ee1e7970f24c945b710382aa9ec79db4a6e82db
║  9458963e3d69f979818761ba57cee902309a780e2dc35a845f259740876334e9ae95a338b0d83b4d52076310bff73d50cbeb4523b9f05a24f90d657be8dee959
║  0b6f6bd96b273974c4eb213658040302ad0f605d659ede75c820fd77b2cdade6b2afae892231808f556b6314e68d9d9e94a5a46539fcc2225f55a717e15f21c3
║  5c119441621465da44b53dd28a2c05f56b8f553da9d130702a3869959a855a4e48033ab8f80a619396b3d0432d9f542fa8780e188318e07d22c4b9da1b45f0de
║  3adc21903877c4667667140d38757b6ee7a459e57fc041c86a46725d1499d0eb5c71c729e76ed1fe41dbf2c91ee6e3a98644d2f58873292c6b55acff2daa1ca1
║  489f82fb0946f024af36da29b7bf8fa1df68f5042140ec5fa770203df87cd43ec7f23164aa453df8ac1650197a34e1631c6332a337f6292dfe27fc9e6059de6c
║  5af2e8fceb0523d1a4d38e59826f1beaeb9590bbd353ff5bc9a37c709ecabd182a50d0492f4de1fb29bffbb2036993b35d85b8f4237def1047f7c29949a2d044
║  0dd1e947c08afa934f61c5a3f30273c03ecd714dbec8247eec8d09c80e362291bb901326f6f5a94dc3a98fcf111b15f97e677e0ac79770aa8375b74c8b244a7a
║  989694595891fefba2a36e1d092e2737df57cafb4ed7fa3cd5ed3fbe3c313c2e34bf788a3669cced8372b76163ac5dd6591f3ddfdb4549f6acde82d2c66734d3
║  d1b9f036150cd8cdd6f01f4f7a2ecdccab96cff3965eeefb4c600b0302d0f5dbefa1f65bc54b383ffcf3fec228582f52f7c4009b9429e6393b34cbff905184e8
║  dc15a2a5ac38a18693d652502b58d7fe4dd17706171e427e936aa4748df7c1a2b12965748860bc7152aa0c96425ff2624c7c013b0e70ca610b758a8bd48c3850
║  a4d0c9b0a78e72ffc1c3eff5d90a3b21e49005a65bc257d15cbf88251ac16eaff65d4f14bedfe3757539e1827deb1205571a10c29351733430b65c9334c34839
║  23ff70e7afdabec7b4e95d10f4731034023288b2894592be76f7b4915b25d7b22f93420b87c75ffb5fcdb23dc65de48a4b2f316b9c61735d0d33ac46694f26e1
║  75d276e6d7b4bda9eb9f70ce3358fb7a80009c8351af0efb94d8bb400f79b5bd09139c1643e454e1b8cb085b8aa291042d727b16abc2a74bccc9d1b8500cc8d4
║  e61e9945a22ab45691b4f5a45c70b50f1ca806ab59e123f4e25f48e148dc5c4e9a896fffbfc0ee78ee7915c044793750fda4a6d24ab4a28538ffe412ddf6917f
║  307d470e1d52d3f4dc27f0673b6a94b9ab0018b6a576a6f4dd57b681a43c497b57c2802df22ffb6c90149497230c4d7705ecb8795ac057ed776514688e78abeb
║  811d1237b84724cd70e1dc8f242c7c4416b0692031a0747ab9f187bcb988873bda1ca666c8d53c5dae87366883bfb2573bc2dda095406fabdb66b48a330d77c3
║  3e266b47efd47a3c5bc00307e1ddd3628178778921d3a4ae36a311bb3ff9c6d06863e70cd21cb3d0a9eba03b6300a894657aa0014b9128966b8f1c3f2ca1c3c0
║  2ae4d0ef97e6ccc134385d38429d7b215ad194c4c87b972fe229bd25628f424ce3ec021be3518b28c0ca7c76a16390a54c337b51063ffe160298e83c4aa6038b
║  6f768ee49cc3dd74aace5154735397c077ced01fd840cb15c5338e88a17048d82912000f9626857981b087f140896cc61557d5ed60eb6603b304e434afcd22d2
║  e409424c64508a02c3089fc953eb60913b5fe28d5e4fb36d7a24114bc2a821fa217b7a6ac028c12a21d67acf04b12934a765cf74a49cd0592d5ad35abc385da6
║  2475be9354888f34f80ec86779fa9505d97b36575583090167fc75f822f8e7b94cf315133ddb42dd33710c317e7955992f6adc5235e8b201f1e4ddd8358df4d3
║  b934bb850629b0aebb8e44e7e7b29569b46eac7d591c46f3838bdecb91afa7689a56a23f06799bf25a202e34ae64f1b6341f230b57ae7873e0d5f74f4f225802
║  db98a40bbffe4400b971180ee8e5721b8ada687207ad7dcbd2fe4c70be54b104fcf601e2bb5e88f8e94798d909fa70e34b81b8c3f2783fff9af6bcdab1f3e7b8
║  723fe6b15eb4f81bfa3026cb37f0e9f13c0ebbc363fcbb738b263c44aa63a8efbea3c9d64b9ae637bea9dfa2ac1cf456d2baa69c49297b03e7d9c2f108712932
║  960683deb70aab430f642f2fc7042a46cae85d513b5c7609b18501c49635c17058369c79e753abb2495d0129f18eac9596a53bbd6cd164e8dd6727f98960f448
║  40aebb05a2c64b45eb2c776e32eebc47bf706db050e7ed8ffec3e6d87fc97d71ea61bd7a6b4111c77268791720ac344d3f9be41fa5b4820a6a57af9503167629
║  634bc4f38dd890ee5b9e8e5bb1bd70e464c6e3aeaee50e5f10c881d632c667844080fb9fe515397b2da4cbc0f1789eac00b4c5940c51e1e71e2352de2374c7b4
║  a51a37ae4963c9a685682f249c6eb39f63a9284da48704007e76f5802cc05d2d6b41cda44b90aed92eb612eafe6c1cd28162310e184d4f4a22406d2d80d41694
║  a8e709e6b10be2e83174b5dcaba9192bd7be3cfc1547038efd134b0ba8c4a170d74adc1cca77bcc9bbb442771c9d8900d72a7ba1f4e45202190ee4c62022bbc0
║  44cda67bde5f87a394e46adcb02834d2667bb3db22b828b4ae9e7d35a354fd40ce347fddf1b85ee8989e061976ccf371bbf23249a0e95962bc3213070e6505d9
║  935a2c38cdf2ee4ec24070b437a39406379c322a3d974d914eef7541317a6df4abaf63574cb9e0f4b68f1cd11427bf5ef063850ce69c680195fcd24f9b53aef3
║  4e0923a5094d841e0bf758d1ccd29f0463720f5e92be18ea74f5df79e3a8fdeda570ce984b0c96f2919d6ec7cb63b9562147b24865dbcff73253f9a52a5a47db
║  700cd9cad13a83bcc14587af590eac53f8340ee2ed23ba25acc76942f6473646f39ec48b67e361d11810dbd2e32cc476b7b75856092012b39655b25166a125de
║  fc99bddcc19dfcf4926d1976bbeaf7ef464556464417d6c4cc964f1db065ff2fc477fe0b490167309ff0aa4dd5b5a0b29c92be5261549b55814f7ce29a3a6335
║  d78d3815b9051c87fe8fd2a6e7922b9417bd484da0c7f8cf5c3acf4f3d859553b75db405eaa91b7a97ab9bf1b215020757d097e57a6a4145f294a57856393260
║  14a92385f0c10821f61958c04f5bbfeca075292c9ddb3aa7f50b6b2716197d24a5a436ba179e8482e7a0ff9cc5361c19ffc19df20adb1894c22cacfe5ccb696b
║  62397d9e89d94274cb6d6bbd9da5e2c5b6f70197949496d5d23c3176802e09e69d9d431e09879447dc97aba00d55aa9503d62f223d7920948f4b017a70294db0
║  6e901f5b56001be122c16d3f12cbdac996180e3842f1a936be7583b5d61296fc2657047f1c50f9a463db2182a33ff8840f0509f6990bddc8f78cf75ed5045ef6
║  511a51c03afdf9970851f2101359192cd25b28b8d4ea1a8d9430d747437357f14bf76b68e3d824b0838c10b4d775621258145e114d32cb582e2697120876b1ec
║  e516723286f83f795b79ecc754477af129fbad4abe66818660502ea7d382c04753b9b64280abd2da0f06ed3233754c47f0742a356337db4786380891b10198f6
║  8388d5e607e455a5fe7c01e13a76a0975a232df1f5d6f2ceb09874a7299f66ea90f95836ca58d298c0007d574db62d6d0a6bfd4cbda498c6727c31e9de8a9b38
║  5043ca34ebde8985d6773c4479a6cd62bfe8557ccc49c25c19780639dd2d1d5ae35b37bc068f6f7dcf3258ab08e152ed7b55d912b7538e56d2a3aac1599e8025
║  5afd699a5282b45d964766f4e4829c0e1e562405fd0f74d4d3c3d59a18f1147afe0dc201080bd0188cb0b75970845f71996f6422633f2249799420eec1db28c9
║  439aae1c77a8412a5263aedbfa1145b6682fd26ba6c3a1fbe5d0e21821df58e5aff6d13565870cd999d232f6280480304862dcb1c15ee47f2f0cd20e02bbbcea
║  537782beeaeb579d7791bae600506e8587eefb40778c929ec1e5fa2437386577a3adf83b3c42609698f655585f9fc20000000000000000000000000000000000
║  000000000000000000000006080c131b232a2f
╚═══ 1 ═══╝
```
