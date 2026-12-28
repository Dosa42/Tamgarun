# Tamgarun

Tamgarun is a cryptographic library for AArch64, written in UAGL, a language with its own assembler. It implements ML-KEM, ML-DSA, SHA-3, SHAKE, SHA-2, HMAC, HKDF, X25519, Ed25519, AES-256-GCM and ChaCha20-Poly1305.

The ML-KEM, ML-DSA, SHA-3, SHAKE and SHA-512 functions are proved in EasyCrypt to compute what FIPS 203, FIPS 204, FIPS 202 and FIPS 180-4 specify. The code of 253 of these 255 functions is the proved program; for the 2 ML-DSA signing functions see [Verification](#verification). The assembly of each of the 255 functions is compared with the source, and the object file is reproducible.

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
| FIPS 180-4, 202, 203, 204 to UAGL source | EasyCrypt: 2,441 lemmas and theorems, no `admit`, no axiom of its own | 253 of 255 functions |
| UAGL source to AArch64 assembly | `proof/tools/uagl2ec.py`: symbolic execution of the assembly, compared with the program extracted from the source | 255 of 255 functions |
| Assembly to object file | `rebuild.sh`: UAGL assemblers in Rust, Python and C, then GNU `as` | identical, SHA-256 `5fdc0bc86779…` |
| Machine code on hardware | test run on a Galaxy S23 Ultra | 361 of 361 functions |

The other 2 functions sign with ML-DSA. `_mldsa87_sign_core` and `mldsa65_sign_mu` return −1 if a coefficient of s1 or s2 in the private key is outside [−η, η], and `mldsa65_sign_mu` erases its global objects before it returns. Their theorems cover the same functions without these statements. The six exported signing functions of ML-DSA-87 call `_mldsa87_sign_core`, and their proofs use its theorem. `proof/check.sh` prints the statements that the two theorems do not cover.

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
║  kapsam ─ 7332 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  be2e539e1d8d6a974f7fa642c4da2cb34fdd18e0690eace8a3bd05e313da2c8bfa3eb650559321aeb3e8f7dd0003254919278f1ed17bb2e5e8fd97911c05ad0f
║
║  7a84f9b7dc4895fafb236e0991b24253786af1a68623b30679ba01faeed7c06a301b29a5d971ddc77418071a633ff1eaef84bd2b06704fc6ae5e109f7bafdc20
║  a2562e66ebe0b19238656f01febb819949747ba95982fce0e5aa491fda149661be81b54b81f4926b48d261aa37524614eac3682948cb0ba597ad3359d2fdf8cc
║  bb886e821aa32961e212c6f67dd380bcfd13507fb2b9d59b3f277fc2a61632d8e3ef105a17ae0d2952ca805f409ce02e2f6b0cc64227b328b8b18881cbdac9cf
║  47b0e4df32aeffd8dff692cf44a4eb176880251057661ae8890afbb97a3e3b5b9543e9263e1f669556b2d541c2d6c25fc5b256ac46d2893e63b035c6b0ec3998
║  8bd86b7885e4c13a4330e56b371725f3a3565575babeab77df11f310566104741021ebcdaec6ffb32f3287e95813f87478a436a67bfb94b10093f14cc1622481
║  0a333e5110b3312d81af6a0b50ebbfbaa82d0a42ce190a4ec7f3597c6969e20c5addf057896ea9d3c6fce95f515861a456b69030e25551825966841dd1c75f6e
║  05efb799b94d0254157d06ccc6d2f5f4b292724df9f76f8731982a2aa7c83a211dc8d512fd40d4f9eb8e23c3975141ba54f0dc13273f1b644f8f1f8005fd5121
║  297ca6c8892901bcac43d074d95d3455020328d1f58db42f58feaa55f5c48c7b5cbbdcbdcd38a9945ae2048adb80731a87124d603021ccb5e8a441b8dc15f06e
║  9c40dc0631633b694ecca4280e910894183ec86c483a5c46cc31e239e9431f93e77b007fece5b449b9de9daefc858f22d2e8c47057559072d6730b54cdf81cbd
║  5828ee4a879072206465a87fa75f48f827dd5986757eca866f84a482a6db8aa1dd922b94119e7a213d74badd94791f859e67b8c10a753ded9aec54d54ce5ca66
║  adf1441f0eeb546b47a66f90379d5ad4e56781e47af924400b01f437764d4eb7d60eb447a71c9434796c95c2ec54448089430df3d136c8d1654bfeacd6662893
║  c952b0dbcc7863c1d576eedea497aede13ae6a747533e8ec8e2b1c6a048dec6f1041259ed35faeb5d9645fcff535102316fd12b6800f6cdd863329ba16c2fe16
║  e05a8c2178c67acb556c7d806baf33b57ab13a340e3a0f381fbbc8ea6f5d10effcfed6c8cb573959cc83347895cb1a901d7cee3dba477d5ba3e34448af7ae9f0
║  57fb55d327b9136ccc488c8d52e13cdb51f0f1c8727db2df0d583fc13ba604599ca0d5cf0a9751eb4b99a65e32934f5d84803e7a15a57e571e2543c221484daa
║  e5ae45f11a5b8898d6ec8bd431cd5f144fea34c820c963d078e9f03da65b9d346c23d38013c91b00a76a68f9fc889bb46a25158ed4b8a4a0ee9b7c81c51f265f
║  90587f8e0edad6814234550a3ff68b704b0509001d626672e2fa2f02a36b0801c80f0ce18cc8946ff5dc2b412ec311e626208c845c715718b4ee9e5c34d33703
║  1ff9e1a9d4c591204f7ff724ea6c369a89d21668a7884f839d95fbf6040757bbf186393e6a51903f1fdfd252796ea5134f6eda017a6a635f17bc219d78d62d9e
║  1c3fd437f4f2b7091315351b0205cb8d9f28cd59de5d00d6f2685f8322b1f98a2d76645e4620211a73572726e2b42d739f98316471568426f11a63182949f11a
║  77b8c8a000db349aa5fc22ff85989856b79133db1998075dcc8f1ffae8958b77c3384a59b071b575165db51b26befa24e22792d6574070c84c22e08213ee1c39
║  f87437cd584e7369569700e5931bb40f2eb768d3c8ec875f471c683684fdabb25e8e6c7701461fe60ee5df9bed2ff8a0ea863d703ef50dd2e7ef7472d2796301
║  fa660496e69708f2dcabc452756829388c4b192ef102a49ad5bd80078a35e52a9f0a8698ef3b5176050f503827611d1b715c855d2977431cc87dfbf12a8721c4
║  9534bfb4f2d1d57889ac4df5e18f362374ef7f0a506b38d8555a186768b526ded683c92a379f1f6eb176f066f9e70ef0d32fb7af8e7c9d05b96bfcf9e6669e92
║  f6f32ca8faf5d465ba622c3c1b7858d4d97ed52b0bc6fa6988c496a67ef108dade35e32c644ddef2ea7d5eab34d85021f52506fc326bf8c35664ecafb81ded87
║  f727d11178ef20f3f61e9e5c3c643be5202d0b16ba202975cd63709f690b6fdcfdb0aa63d13a0b13f818ea5bf24eb959d4c9763db975f7e84ce6b78bf120a3f3
║  44d720361e69dd37ac93ee7fb5605682e8245409dc6e92c5e8abca2caa179bb223318bfb4a883d4b2298c125eedf337523caf8658c28a6c743d55ead571ca4e2
║  dcbbdac2bb19d87f33e5b09a5ecb940c50a9f8b7ebc1f01f06806dd22ca9643fc270d54b31cbbcbc2c0833c4cd4bc60b047bc2745852f4d3e382e4526940d300
║  67627481baad7d9a8d7fa4ca416ac93a39319ec9f7b612079ba170c066c576b16c5a664f95dd0ff6ca082e171d15ca0b6095298acbfbed9a156ee56af762c58c
║  f95abf6e07b2d595f73d49004f10dec797cdc722fef8c9af40aae5a20ff9dbd8f29ee9f935131e11c5e2ffbbb9e2b5d14b9dca36dd17d6564d9f571537dcd2ee
║  ad1beb898f14d3bf5bcb1edde90842130d2bdcd6ec622570ded74469e122381e109b4c8aa3ad17eb060d3071acbd19919799f2c41e82aaf4d4bb9081c64e0d49
║  5c0aabc21b3bfdda8b38ac745ec6e456e205eaf42d76bd6f409fcb8fed887a6620b9ace56c57b1cadaafed79cb40744a5beaf642bcd3f5a55da4315044d21d89
║  8543b3babce7fa2787f8415f8ddc7c7551b00c12519f0df8eeda94791d5ce383465b76506ee507af77908709305f798b724478f35909ccfdc80ebc3b9d8c145c
║  acfff4a62e12ece68e20a83ed771fdf00d9abcd5f76ef4db83872dea4e603537b4029ca1707e7e647039c4ef63be6800ae588f9e158d683ef3c2a25d6368741a
║  efba5e9be3a165613345ad027ceb73bd4a44ffa92813b021038bfd5b5edbb99e9c36d31e686c0678b7f3517d4c32d504022578dd32ed0c2cc206a16d38c0a3c8
║  0803f333d3883792e1c6ecee578e6b26214c4b5c6738385c60d83b6906ca02d848ee55b6fd5612a0fedc80362836874d62a0384ec734bf36d307e5182f338fb6
║  f8e261bffcf8b5a837ce7078898b6bff6913253e7ddd83ebf2e0a115306445de1d47923d72c268a23951463c8ad6714ccea49213d866aae0ab37755d3487500e
║  7ee8a255f05b152ed5c8cf7349cf42d1454069addc92b400e735aaf66a0876ce4fa7590ce9c1a8559438bfa967c84dbb7fcfb8aff5492633b803473811d00881
║  dfc7f619dc7ec43a7f147149f7ef8082c83eea8a6f4f2d175ce0268be562f594fa6b9607581804bca16fe53e5739af790de55223f76d975371af65a3878f3953
║  a4f5cb62cfc3e21ab6f6429ca055c6f341207adda7b7886ac15b7cc777b067a8e3e6ceab720f60b3983d11ec70c3263085fe2c3730c857d00a765fd47a874f7d
║  4daba403a0fc730a96cb7d2b507de0ac2c773d73eaff8c0b41916fbfc92309c6b72a1a328952901de6771faa3f9e4cc7a9a4452eacb3e6c553234f3e5ac25b3e
║  eb4527aa5cce50a16588f6c1a5b7abde2257ad0b03f24227b64757c0888c15b73ce9690eb6d3358aac2b2771bfd133bebfac7a83c04b8bc9e4acd5faa499fd49
║  cdfb4c0ffa8258d038ff47c0974a4c72417b5fcbd605b2d11f3b338e931afd9611f0466025089319cecca8264f20e6cc97ea42f8802ed16befe231457e5b37e0
║  8b34abbc60f1d0ac1dc4676e9b221e6842e936d9a4e7713d79879e6ffa634ea4de9b94707444355234ba66088a524811cee24583d6ffc3ee1544cfdda56850e2
║  d4b8f494454bf29bb9fc16e566e97f15790f56633c875126a38a779b0b30f99a48eb5ffaaa8be020a0cb7e25a6c43bec3d0917b39fd6efcfb215a13669ba7acd
║  736bb2c18bc353cc816dbd383a023358e250a44ffd65b85a668671668f94c0497ea8cf017533d21763f0ee5d1b1596959a6e93e264c2872e309e8c5eeb2e1d5d
║  7971369c2ac4f92d3c9bfc2ca3022499ab2c47d4c7ec926480e5b1128880e3ff38b9e724924e12b06f7734d56b008726723ad5c9b4913059a8ad6aa814f44f00
║  7913f5c9bf2ae18f26ad21c00b0db55f499b997d0ae532acf5aaf80c8f66382f7ad6ec58496564ea8192720a88eb7f175235e04496e9eb309581db41ef558873
║  2ac21b0df905a7e2658636c4c85478bae419c3f060f99c844b812cf399025c85c8321b548c8ec46e8398b6db3e00f18cb73984c0453be41306d869dc6e57df61
║  052306c3c3d351407964344389b4c90cb56bc87061771326407c8465d87e9b76fbe7cee9e9e6da5fa0d7720864a341b7b182043dbda57f4719a77f3a105b965c
║  66a0179d3a55c5ec382f153558684685efc668849e4fb7d971677899881a570cfc57f70854b4e4143264d915bf5fc61c2cd1960838f8692fb317123bacce5372
║  b8cad609926dc091f88fd1b2fb2ac4c1a451467b2c1d350eed22c7be67ed22c1c69c8667c02bfc2a7f8d34fd4f8703ee9ab9fd2ef0234d9e048c3e1c4dbfdbd6
║  816526e770a4778dd563af8b0c1d073fadb7131d57f4828d86f01035fa45d26ba7be9bf1308d960d1e8b465ac25245afa1a8aa26d7aa917182e9824475aeee1c
║  13e03022492cc34236c0b5cae9c942fe391263b1f2b67468dcafc3010d0d5e6241a8c4863b2738f0f66fc1ea24cd1bf8c73090b82cdd284e04724277a9a8b441
║  ee2245d4b132a829d48e15557f0b120e39802ee500dadf5068daacc6d56a77f2ccb196afb1b40dff0443168fab941f0f38a57e0421f3e27b4cc0e3fb6628a8da
║  33395ec16e05b4e0464b3b62ac14b7a02f97dd448bcdac3b58ba1b9f87487fd7426c30e9173d73ac182edbd13336a518d702d417bb29fb6614bba88d519886c5
║  c971a2aab82eb74deb9a2febdc32ca0400e166aa8f41c2af5e21691dcaa20f8060956f0704c8425bb415bd4eca2aa83d4a07463487fa0dbbf737154282afe6fa
║  41f76043f7585f112e258654528074b09b1c4870cbbcdd9ddca444ad20cf79c34fc576cf4bb5870f23c56e02e7eca238b8a9192fc0c1fc7e7d228544bfb4acaf
║  51ff46a9d26fedb9df878d1b817a244cdd5d3e1522131578005c7b857448fa34dede877046742a5093ff97c5fe19ed554964f6785a0dba69c2097fc8f112c5db
║  e0f6363dc23551d06e038db5abbc97e6ee70c527ede7a4b7ee3aad3016b577c52c7e6f1ff616653e753b3ac6e82a4afd89e376702909c53713f8c7685eaf49cc
║  dd194e14dc69c6c4c597e5b6899febae028b979a736702e4820aa012877b7b545cc7e33dbaf2c8adad9b3025421659458aa7b3636179f9048eb5bcb56d91eb35
║  0d22c3fe9d3e54deec10db1851c45063ae00123a16e48cc3316c0e64fb8ea51107bc2749661f3437398790429224e481bbf97bad70313d44839eb69b23640fe0
║  111ae3871692ee1d3df56d69fb3f0d3c8d71a984460266970009311f4fec96ae55a18b6922c794274ab5d27850f499d1be70734801eabb383e02bdf4ed193635
║  43da4b976eb06cbf88869d9efa99057d299988788f61fe30b15c5918d8f8a5c75f5fcb86dd47ebab1c10fa4a6a77333824d67998007d706e61f9213cd3489f08
║  59bd748deea2100ad15c76a05426cbc9d23e0e7d538768f710ad964588b271e3c7fa966a4b641b047eaa1a35c72c2d2e50e6192b9ab6c216389ff658b38f2f59
║  1f8fe16b7a517b8516fab6e0412f4b2ab054a95d825bb50f42e16bae995361da81f8eb8456b9e7d1b456798e2a3667aff0cb59d7cb1be3fc048b3a590ba3ad8c
║  2f9337e40212df23800207162e71597f85d0536ac6eead9eb609517d59355ed06ed48f18ac0393910b26209d8d39a0ae739af41ea95275ce2b38ccc8307cbbf0
║  b167c58b74f608f1fda989a17f445da22a2b9ba89f5c60aad15dc60486ed501903364a140c7772f96ef9ff37dfcaea329a2f68c09a6cd70e10c14fe4999fb2d4
║  477b9b3ed48a822125ae6b154c1b2971c5eac90c0f36cc309e6da22e350507092701472aac2d1a918fb5f873b14bf610334abfcbff94b50fe44646ad1b3a435d
║  0532b57f4973ed269dd914dc1408b2bbea378412bc7ebae8ebc5b38e414be96752d0ee2321761cd9e369b681c0b085699be086c4f3aa3f9afb08ba4c864236ab
║  ee945672ac2e5b168509ff04c7d5d17c6f7c58f7ddce7f6a59d76c883200ae8cc971fb84b3e6311c8a7008f0091a2171649eca54651a48ae1fc833feeebf9e6f
║  f46c5faaa0a57ae896e88ced2d93c7cc427e75e428bff4c05bdaf36d1cce89dc62a62c45c7ffd3e47a060b175b1706dcf32eb0e1c82364e62177610199a034af
║  dd3467925e339bf15c2a16eb5adb910092d81ab989ae4df111f04ace786e146856cca6aa5c3bcf764bcc8ddf9b2e09d3c59c0d4164205404894b3a58e02018e4
║  398bc5d4f90f528c8f9eabb7d737537683e81b2a383d428a93aac2e2001478889de6ed141d438f98a0bac6d8dae6383952586894bdc700000000000000000000
║  000000000000000000000005070d121c232e36
╚═══ 1 ═══╝
```
