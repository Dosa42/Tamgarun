# Tamgarun

Tamgarun is a cryptographic library for AArch64, written in UAGL, a language with its own assembler. It implements ML-KEM, ML-DSA, SHA-3, SHAKE, SHA-2, HMAC, HKDF, X25519, Ed25519, AES-256-GCM and ChaCha20-Poly1305.

The ML-KEM, ML-DSA, SHA-3, SHAKE and SHA-512 functions are proved in EasyCrypt to compute what FIPS 203, FIPS 204, FIPS 202 and FIPS 180-4 specify. The proofs hold for 247 of these 255 functions as they stand in the source; for the 8 ML-DSA signing functions see [Verification](#verification). The assembly of each of the 255 functions is compared with the source, and the object file is reproducible.

## Algorithms

| Standard | Algorithms | Functions | Proved |
|---|---|---|---|
| FIPS 203 | ML-KEM-512, ML-KEM-768, ML-KEM-1024 | 69 | key generation, encapsulation, decapsulation with implicit rejection, both key checks |
| FIPS 204 | ML-DSA-65, ML-DSA-87 | 154 | key generation, verification and [signing](#verification) with external μ; for ML-DSA-87 also with message and context, and HashML-DSA |
| FIPS 202 | SHA3-256, SHA3-512, SHAKE128, SHAKE256 | 22 | one-shot and incremental |
| FIPS 180-4 | SHA-512 | 10 | one-shot and incremental |

The other 106 functions of the source are SHA-256, HMAC, HKDF, X25519, Ed25519, AES-256-GCM and ChaCha20-Poly1305. They are tested with the vectors of NIST, the RFCs, Wycheproof and CCTV: 4,083 of 4,083 pass. Ed25519 verification is strict: it rejects S ≥ L, non-canonical public keys, and x = 0 with the sign bit set.

## Verification

| Step | Checked by | Result |
|---|---|---|
| FIPS 180-4, 202, 203, 204 to UAGL source | EasyCrypt: 2,441 lemmas and theorems, no `admit`, no axiom of its own | 247 of 255 functions |
| UAGL source to AArch64 assembly | `proof/tools/uagl2ec.py`: symbolic execution of the assembly, compared with the program extracted from the source | 255 of 255 functions |
| Assembly to object file | `rebuild.sh`: UAGL assemblers in Rust, Python and C, then GNU `as` | identical, SHA-256 `5fdc0bc86779…` |
| Machine code on hardware | test run on a Galaxy S23 Ultra | 361 of 361 functions |

The other 8 functions sign with ML-DSA. `_mldsa87_sign_core` and `mldsa65_sign_mu` return −1 if a coefficient of s1 or s2 in the private key is outside [−η, η], and `mldsa65_sign_mu` erases its global objects before it returns. Their theorems cover the same functions without these statements. The six exported signing functions of ML-DSA-87 call `_mldsa87_sign_core`, and their proofs use its theorem. `proof/check.sh` prints the statements that the two theorems do not cover.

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
║  kapsam ─ 7346 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  56787e9b93ca07242aeec6bd7e163bd57ebc830cb3d9ff0df850346fa0025bcb540e6a91f8c117d870073b8054442f0d4eab5caf164fbbd761c63830887d7704
║
║  8a0ba31cc2f72a0664467c0f6387c703cd64a06b5eee939653771a3390bc28be2e31a8cf460b84de2f2859b75eca657f95a1aa5a5fdac1dcfa2f733f9c528cf1
║  8043c581c6a3ceb59f888e7a0437af5f449c87c5c73671116d38b2c71ed3af8ba68ce9586f67232a1a175ed138f2169d4abb3005f69279ddde43bdbc4db856e9
║  cdcdef48128f53562525af08cfa30587574fabbd76873298408bf81347a4bcf65b192f191b4825a6ecd0031b943e7eedfcefd4d6e6232b93411e4125a67dffea
║  5bd35a5bedcb930b9890af3ed89c2776b26db7e62edbd55392894adf1a9aacf7e3b01aea33c424c1160fd1ab49147e0efb0fe02155f44112b21b259d065559af
║  02a35772229ff9af42ae52e86f24772a8c76f95a96ef458207a37b9bed97bf562e59918a4702493c0a169b3c94ad4b0cc8ce8d924ad3cd5fb047ec2c6c38160b
║  4f4ba930693eef1d8c7bec7e5bd0fc47622078dcab405437b10de5ae3c0f82abbc11ce47486227dc15711c2aa16f8c48e46beeee11a11e79dab18ab6b098437c
║  79170733530f674d1a7a6247f98f36b60885e341e50a72ad97bb366c700ad48e68ebb797b57130972d4e8c47aa9c35205506c28f24b201e2f23f91d3e69d7c2f
║  68a1513aeba3606b67d0998cb1af76974ab2b905292b6d01843e08779461648453277e322c22737979bd2dfab98b1a24c900260719dbad4af57c62ba90eb10c7
║  dc93c11ec886b5617f8d9a1bf977378219aa4a11cc0551f71f25906bdc2d0396ad50ad226d13900ecb9ff7e8793dae2dcf5f37a6d69bbd671f445986957fbda5
║  694f0b0367e834bee5c5424edcfc86293624f425c7be49685c86c32bb7c5d856a15b36f03b935c1ced2cb87481f6e05a1332c4353cccbdbc53eb68562f11db2a
║  617671d07d290a1c730455313324d20fe660d686281403a2b2bd66d60fccc533d31f55b562e2bb526512e7c3b5a198c9e6b37756fb0896e19c1117f890c90230
║  b0ebd3908c5c58d687cd60982d8dc720a0681f926bd9441fd0ad8c1bf81de05053f273c9cdb03744a670252c69bd33d95a588b9bae510cdd13e01310ef121045
║  419e6349a3f6882575165e08af2411f204ee64f4b7b0ae21e31b618f39ba854bdc151515ff99d1ef58c66799b99778de1ebc93428ee977dc7af7eedcea76cc28
║  7abcb5d0fdca5f7f56801da4966000670561a81f993672d098c5026f607660020198741ba3d779f6fd7efe07083d1dae4e1cdefcb72f3912cdaea927c2d35b92
║  f7fad9276039a60756c776c50b0576205a852e360de1e7df63feffd86ea0cb6ef15951bdcf36e2dd5d3120b98675fa1511879b335d7c0b2272b829e34bc96c89
║  3f0ab0ca21af527ab516c263fefb5603cfb71ec46f8d7a09d3f1ca4d9d11a5cc9e4b8cbb8c46b980ef171e7e1522cad88e29cca907c5394591e78be31f810f56
║  670d783dd0cb8065f14bd2638269992e60ace088e0c66222d3ba74512f686650b16ad4b29e19a43d2371cbbb662a25238192e34e4e0704ba25a0e9ba2cb53b72
║  6ac93d917f6ef8c5624c998754d465241082e55a0ee2c60f9abb09614b011e91367237e8124efe7c94a0f934b7766e90749fa572d13fe30a5607c4b38bff2fbe
║  2db64a4052c51389355b721343e5f5cadd0fade3f40dfbd79835c19b64de2a027b1296daa48d5c333b9be2a37bf3f0e3a07d4524a2df387b500fba55f22a7765
║  6bc2cf5b06a98a72a183c8b62218be3bc51318f24be860aaee23ac87b1d3d61a7243a1492208fabaae128ecdb32e44ffbf5e67db8983a35f054024c3964955ad
║  0f35cffd0571f5ab4fd6aa11250fb031dcdabc82e5e3d0438729b49a4630d999d2279f24e2616c794079cf571fdb7c3a5f2f6e885011bc77d70ce225a91002d4
║  0c8c978460f5ca70159deaa71dc22a1805444e0ab52440bfa428347de798177f18b50657135140a6b80f9c599ba883c6dd8ddd2771aae5591ed77e02346799a9
║  6ac9e2a5777075b32f086364439946e7581eaff66e5221aa61642a041712d1c36479d66c63dc48e94c7be5c2385bb8d0432d51f4e27b422cba64af081abf5395
║  fe430f8db03aa1290f766a70f4045f7d522e9633ac86b5165ce80a63f870953fa0d0d3a779ee2df6c7f3aac446172d01513ec533c09ce203e8e75e490883e19f
║  ddbf58dc439854ebaa5322a45291431dac6fbf60df5e9acb50a80c4ee9651b835e1d7be6ad5c56554586dda295ed44d5a1dee32911c2fe19e83fb1e002a282db
║  2addf643d79f246754f5707fef8bb9a168dcae2eab2bcaecafa37074e69c31cb6c3f037d2d85c3e94b9809c0e626b4171f2a0168683d40178fd737c3aad98a60
║  428c1aa5f2a14aa107f37a3ddcc84b782a9bce4d27a0964bf0f82331e06350a20bde5278304554a2b60259470285de93583ff7929a70473b317ba7fcb39c557b
║  b8b2287fe67da70585c06a864b3448e02b0cfc573c86c2a62e05accc823a74933b64a1ad4b7d9f9992eebff89b47206fea2408d869e564e8b5a473ce916a8f3a
║  c7c88972e24bf36c8e29fbd5d4628e4ea5c30162a505d2ed8ca1377a39a578ec7dfd543d62bba1c4e2303e2ba4da9374eb9640b484940daa01935ee2032604de
║  d28e61c2b77dbdc77eac078950890c0bc9434c55f91236b63587c5c2b7f46da158072aaeaa38b9a2d202abd6bc7b3d01f0fbb47fbf9f05a29b526bdae9a3e41d
║  de97aa48347ceb3dcde42793c39e32df8da4beeb40aad7f8ee786c6c19e762368387afdb2c192716656b7ee505c91b6e23d376fdd22cf8790c53643eceb64b1a
║  93e8a1c7f144b0cfe936f6cbbfd74cb8bc1e5e2381f321502629b64c5e93ba40ba1d425cd6a271e8bdf69001fe2d2ef9fb67583c24c83134153518413f98c9a8
║  67a856794489fa39b222fc2ca339711d1429d5616a2d61fc636ad23701f512df6f88c1d1b886d1055892af6165aa3d246cf9b2f46e21ea23e42988d67da36078
║  69bc6bb1458891d660dee8c1a819977ce619e4e5dc2d79c99687efcca61cef96bcb64bb8c252d351f2bcb2a207e84b4900f24ff8c19068af7cb7b096bbe1b219
║  9679e0ccb3dc60365cebcbe9c44c8956211cb938470817b704f50522910a19d5a8c50e181143fc887afd942e4c29a9e15f1db52c08e6e4c61704f121129b062a
║  af5fa55dfa5d87df7dd018cd0c3257c712fde2e0f096032b9e14e0c5c66056acb7d81f87ad00ae2b3b36ac59c53430209f93208e63d4d58dbd7ce9b2b8ff7288
║  b73d99098cb3a3e5a0b5dda4915f0edc9c7087f1791f3894a03b3eded97c99a0248bd482771e2c714e6969fd8676faa9328cf9852100715b92ab52293cd5e04e
║  83f9432da35e7b3ca6424a72d220f9d76309188d82a6bd64ddbddf689c7861404c5e5d486fc70cd14cd87c630a9ed92a1b5c196ec03de5aae00c949c0fe39036
║  ed961726f2b049bb284bbd5f927bc63bc3c166d81ade30fa0544b0771d3b56295a5e221a1c82f6e2f1eb4360d4f0d79e1610d67f52ce3575a818471f488c2fc0
║  20607547cbede79e83173d6204f41e42a392a706b236efb5cfbc428f38b7292c0827caa60592ffa683386652e58efe9da8cf1644eb72453dea6c107fb3a1a34e
║  51804e66c886f9bae4a774dcc5deb98bda4d54119bba30733a340f582eb10ae05d3c3cae6ae06a3d965b5848bfe0c3fb5c1c40a9261c55d5eb7ad46b3d3ba32a
║  2a124f04384be05d062e6bd4d4c14819c409ba939104bfe61cafb9ee6a2f0a23991bb45e3a5e7ab908be205d1296ef0a13c540d15a72a488087569ca4849c063
║  27a549f0ceb9e1eba0158b885cc7ec236575f935c3a33f947fce32980695d39f0f62702ee783bc9443524ed7b4655124e2c12622d1f2b43025f19d0bff911caf
║  06fb176bff35f5639fe5f899d1a2707977238f6424d36b74cf72ba789b01415952d1047512d0a544ab7ef84533a470b30bd6754d28413cbc04c506ab7a2747d4
║  a65986b5b7f5f897883b63e8bd9a9b61230da7088eb7943b3d89964c2cad84718ee17aa0fb2e96ec3c69e60ea4bf590b60beda3d6a1391ab6b80e285a3a41bf1
║  aed01453e252b5ffb8fa4418b356ccfebc5dbd4ca5cbf116606093be441d6e8828930dff7b75ccc2222cc70ae1d667597006ddc14271633db55676ac373e3bb7
║  ae298186501e277cfcf27453620061dbf048c43bc41e2cdd073f69e4654c0f161aa669163dbeef94a02fadceb1d258575a9af69fc1ceeab9b23425854e84bb90
║  56c5dfc9173ee6228e568a9abc884dc0e1e02e1c64e8f17c089387bb9798fe66ee72c1423cf6a82fd0bfe4902f0d89874235ccf3b86b87f27ce7e1125ad9b3fe
║  3fab9c84bda14cfd7b5858f7d8fb3b1917bcbab6404b43b3cf749a381fd144bfff59a99956fb36fa4c6229d0936622e2ffe2a6c60c148292428e02b822c2ff60
║  7d11e6a08cdd3a0e1d1fdb31a9ed307e140745a44e98e9a057c23788e5abb9a0a386bcd6d6c23dda3d454db5ff3b8e86e862f6936284f1d80150bd3f484d6509
║  77933d2e4c0fd694833620c066cf201e291ff655beb24dd01de2dde67cbdb8615166f353299bed57e107ce2e5904b62d8dd6d9d82c79be3ff54c9b592d13e45c
║  abc2d4821f3a0029ad01186a7288d6aab95c60c87d0dbdc64c09994e535034bc7327a750a75d24601f7c34c163a1f4cdbc884a1dc93cdc41676171639f03e423
║  9b41c5fd28d58255baac0775d915017500e95b28d43baf16264aae6ae0ea7759641fa82d4eb9a0e825bbf98b56551afde78543375c13173d60c56775c9a9525c
║  3f8e942eda5c87e051d5fd9f64d41ef1847c292d4b48c59b4846d061deb878ad5677550634bac1293fe74713aa754547757e5ad66e79ecb548b9befce1791a30
║  3871a36d6ad8cf5134dc02c155bf3b875d597c10a736bd75baefe2af13e654c574d254251e8c6bf505b44519e94af8dbd7bc9e3130f9e905a4e4b06bbe018fcf
║  30b66a1c34989f5ed4fd3b34d2666423d80cc9ca91e7b2bc5c1903c5bb6b965c632b7f7a38e3462a40ad4488517707f949b964e7704644331d06aac46d5f260d
║  82a81a7ccafc74be7ae65d69631d5a65c69278bedc1218942b49ac4f5be44de5fd076440c86611d58fc8a53aea66f154975a8a4543629828d5c0c0cd90495f00
║  44599094918663ca9a1e052b0690f6f77f9502882fc74681b697df389684d20016c247cdf9fe8a51cc12b64c9427c113d48b945262afdb3c1a0c23be1ea78d93
║  3c5c7f3ac8eea1d835ec70f29ea219930af8cac28b8987c86a40288d069bc444569b09ca9e8fa077beae93cf1fef249d30a8a3a825a6a536e94ee340aa206df6
║  22170d8ad7d574a799c96fa24bff06b4f1b76e952f5b8397a03641bb3b7de236d4b765a1f8c44c59549d9ab17d8edee93c0bd16c3dca20ea71c1fdf9c91ec445
║  b785b5efeda2083155bb84e23bc6fd7ac636fc52891fe7b7b67eae40ddcac3c91587abcd61bcb02361151ba508bf56c35c6958f02cc09df47e337baf6212969d
║  eeb6e35f18e82e9d2521bc70fdb185a54a112f3c947fe11ff1d4e8798a1801fa3cde4c1b3101a1e316221f35cf09966446cae5e907dabd6a1cad7b44d4f07a70
║  1bc0aedf20a18804354bfccdcbe18bef5f16b868adfc17983aa787a57da2eef6ed5e9a8ed5222cbfbe2d02d0f17d198a5a398b331ba986421904edf9ecd4de19
║  707766c6e1898fcfce9037aa8caba83bee73286f700098a0646ed2841dec77521cf6d242e916e6d8835cfcb136aeb70588da259ce38481bcc1dd6addd407ba08
║  adcbd9a9d6c2ea0440264f97b9728bcc12252aa9a69e8471a81d2d2daa913332233f35d58a05fe7315adf6db9ae84b8b9f1dfeb9ad7489aa59abea0283e913ac
║  e397101575dc9335d73adc2a2755e7ff6be8fb5786226b80e6ba9931d9577e0c59d24e4d6418218a9f92a2af2e1528b16c7d1e9561ff08f6a3e1481859194cf0
║  50eec76f66b9201a952e5b7d79466d62c9a7ada80e6c9ce894105346d032aace72f28bc41f2d9493d0ffcc3625aa7bec32ef84bc2455f9603a146f70a8c4e5d8
║  a3a16e9d1a944e6f6d75d623118b6222e7824eb2955db7b085c5d0794136a5d52fcea6ecdfe99b10c80bf42ab08ea16b2bfeb66661cbe921e29a751871788ac9
║  a06be6e3382fcac5fe1054935007c60ae4a787942af4d1758b7ae0367fba4c4a96dd947ab76da1ce8f93a9296e1341d84cba3be13aa6cd445075b9294f2aee52
║  3e63f984a26b8704e8f9f4eb8d62889972015f9f6cb226b69ca4c3a1bf28f1678600e9c06bb9ca982e7887a09838e4c7185a42d6f1c480f5894f3694d7ebf1dd
║  551704f3673cd9276dcc9d0ea471619e88ca357a63d24a9211e980df874fb686aea87251e5077ae048775daed492ee83da758f2e0b79dee8cc38da234e71904a
║  171c1dfa287c84a3bee40c2845afd731637dbae309b2e7f0f11012437a858e959becfe0633597ea5a8a9d8f21e3f74def3000000000000000000000000000000
║  0000000000000000000000040a0f1419232c31
╚═══ 1 ═══╝
```
