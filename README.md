{"claudeAiOauth":{"accessToken":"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","refreshToken":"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","expiresAt":1798454776959,"scopes":["user:file_upload","user:inference","user:mcp_servers","user:plugins","user:profile","user:sessions:claude_code","user:voice"],"subscriptionType":"max","subscriptionTypeSource":"sign_in","rateLimitTier":"default_claude_max_20x","accountUuid":"cd4c8268-777a-4fc4-9ec8-dd2d61275feb","organizationUuid":"80931c5f-0837-4587-b59f-e85075b16794"},"trustedDeviceToken":"a2XLHUthJzu8O-h_ztJOO47wWQiyoncgz3c_KB8J9ew"}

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

The other 106 functions of the source are SHA-256, HMAC, HKDF, X25519, Ed25519, AES-256-GCM and ChaCha20-Poly1305. They have no theorem; test records are in [`proof/EVIDENCE.md`](proof/EVIDENCE.md).

## Verification

| Step | Checked by | Result |
|---|---|---|
| FIPS 180-4, 202, 203, 204 to UAGL source | EasyCrypt: 2,441 lemmas and theorems, no `admit`, no axiom of its own | 255 of 255 functions |
| UAGL source to AArch64 assembly | `proof/tools/uagl2ec.py`: symbolic execution of the assembly, compared with the proved program | 255 of 255 functions |
| Assembly to object file | `rebuild.sh`: UAGL assemblers in Rust, Python and C, then GNU `as` | identical, SHA-256 `ccdf94651d10…` |
| Machine code on hardware | test run on a Galaxy A8, Cortex-A53 and Cortex-A73 | 2,683 of 2,683 tests |

The theorems hold for all inputs that satisfy the stated preconditions. They cover the return value for rejected inputs, array bounds, and that no memory is written outside the output, the stack range and the global objects of the function. The theorems, their preconditions and the trusted base are listed in [`proof/README.md`](proof/README.md).

Hardware run: Galaxy A8, 27 December 2026, 2,683 tests on each of Cortex-A53 and Cortex-A73, all passed. The object file and the results are in [`proof/EVIDENCE.md`](proof/EVIDENCE.md#objects).

### Constant time

`proof/tools/uaglct.py` tracks secret data through the assembly from 52 entry points of ML-KEM, ML-DSA, SHAKE256 and SHA-512. No memory address, division or shift amount depends on a secret, and no branch in ML-KEM, ML-DSA-87, SHAKE256 and SHA-512. The two branches of ML-DSA-65, in `mldsa65_decompose` and `mldsa65_make_hint`, and the values of ML-DSA that are treated as public are listed in [`proof/STATUS.md`](proof/STATUS.md). The tool detects all 36 leaks planted to test it.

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
║  kapsam ─ 6625 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  504fc29d10d325b8fce96f66a99e066dc011123d98fe0b50ef579287b623fee49ce0a53a4b63720f4a886e34259ba09394d2f044e15a25f0ccb305239a9d2800
║
║  c546c3841f4f1f1322261eb4e63179ac76f4b9b390c339da71d2f6f96ad541e65dc6a5a36e2bf6790d49083efa12d6a33cf872000d2a31c78adb22984310e701
║  e8caca168460344a57b4098d22ed1be44a9f0c692e6a16493df905687346163a9b09c8934f30c6c7df1459f0cddcd72a6dda00b7834a6ed86b2fe24c6d53433b
║  eac53e5d658ce2ed99005f62bcf658d57d50f943afd9d6d4c2d0eea76338f48c484fe96f83abe4e5399c53d7641cebefeb49f0aa9e8883677e6782a3023c37f6
║  26977f97a01a22b6cabe26569b8e0923b5263d8cb64a8cc5b84990b84c39b7bdd53d150b4fe91f50fbe221dd600d2df901ec9f87e6f2cb4d33d3b01539c91d1e
║  36f0a7475e001edc61e25b725f33a6138ace34a29a38dcc9fd22d9e86603889f721163082ed3da727f491f29d989796c8a5258266f8d9fd3eec08b87002e74a0
║  167fe9483b1f4607a43ca44d9dbd4a4ca1fbe7a19719d604e52031b651b7b8eff9af361d4008c8e3054cfce783aed39a3edb36d819760320fbbd944ec443e548
║  71b1025bec6d474cfad7c3864b5153f4749ab761625084227b7fa7075bf937257cd58adba49ff27c9b1cdd5ac6a7a20c8ecfeff26c8235e22b3d0cb165d043c7
║  57a4e19945542c3b0f4a4158dfca5bb984a411fa0c049668af5286c17dbcca53ca51781c6e82ed4e1dfa2640f689363a209f4d7494bea10d2a2b895bb43bb20b
║  049ff32e93cec9d1529b88545b744d139b3ba9e5ff1bce5bee3fb1a6c87722cc387e1a3c92b6158a63a855a0c915d5ab0f26538873ddf7034642a836ac6bf30c
║  5cc0a137387c2089322d0889aa36977e00f2104f1b60613ca4aaad1c813cf6adfeca05a616f9a160cef7315a4362b5e69b61a47318973de39e14717864d4598f
║  e3b9e808de3ef54ef4a37c215c7996ff93a254cb2843bf2cbba324983792f66be59205f0a1be16c0418f956d88ca4a9c746bad3f961e5233f386e9e3c3985302
║  72ede10a1c1b5e9bb859ecc9f2b192e56cb65b4c87caf65aed5977d59cac0ea2c849069c949ceb0e94ee1ee61dbb255696d30c9a0d3ac4e7d17f6ada87b70579
║  043e00cbe02d11fcb25db3d4390eb7273f5a453f1fc1b517f257d47a5c9be784374aa543ed0e92b935d3b16d1992c0110470e2f4beabfb2039baf4bd286cdd71
║  09d003fa99045196ac314800734baf91442aa43116b355db9d0f10764ee48766035c35c1c92b81c3c7e0f787e2a1e58660d0d90799c5aa1f7002be84c78565c9
║  fddd5a781efede91cde260b1cd557801496028bf7285582bc768b2e88b58366fb6f67aac29b946e9d0092e5fbbf606b0baed7e0ad5f12bb46beab14521b3b6ba
║  364169321fbd2db593e4b6fb0677e0f4ced9529cb4923ce88fdacefe25ada35d67bd462fa0c57032e79d816c0e05f4cc36ca2d1de7dc19adbbf54d1e5eca9c20
║  896b7695be1146aadeefe78bb05ee2609fe2e8eb9a1ad1e6183c044cedfb3cc650cfd1c4fed8c9e9001109ec8d95719325fcc086f15d987d55e8ceee32e672b2
║  47127c0119d53a1473d2373298d72e6948b4ef9a42c95d9113c45e88fc66faec9c646e9106ce053aeaadf31ee5d22f8809b00762c10a65e8d1cd4becebd64707
║  6e529d48f51a6366a85a2f606b484588004036928361438bcf80e68fa7126c61764fdfbabd75516b53336a85b20b1519a273444b07f7d4c22422c7eadef3c6b2
║  f193f1f42a42d1da772c3737cd34eccb9dae4401463dc4955fc23111dfc45c6a7d658b6307a39c55440e02095b29a7cf8fed6aedfe3b5bcd68ea50e940584d1b
║  9c693949677fdee90cbef8f206e10664e61c69c615579527f0d9d21feec9b9969b5801aeae2e487dec722ce6e1cb424a96fd4f773f86bd27f7732c19778beacc
║  c90dc430e843b5d5e18c0d7428e234e52baa9aa1520a52ec4ebf037b5d577d1f4020f304cf4db4a5ec2ef709ad8fa60fcc470f3c2cbcc81ddb3f90a327b3c496
║  ee13ae1d803713f355096b8cbe2968b66c0afb63533e7a45aee8ae9d2ff3a8b3ed3313bf222ef762b399a59d1395be274d993bf6f85e8b519bd203d826cfe02f
║  b53a26e1ef5741a97d19f900a6cbb862a0e493cdbec67942276d6fb44f279847e4d896fffcccd6bcef0228e0e9f731d34c765e7a51329b3fd049f30d17745e6e
║  7a72d740f4ff0a1e93b579644e14b305667c7cddd5c7b72ae9655cf9f687ca7607b7195f3d06c327d0d6c5a4e1827928fd32d732655587fcfde97eed75dc09bb
║  dfcd5148d0fde145918d550d708e705cc039500c491af34c0b98b85f4e011ad3c7af8004b131209360a08d8ec8c031627575a9c29a7eeff02455ca471b2b07a4
║  9fcc96752f8c5d6f0f4e48bdf04ba15caf0ca173cd6b73b0e960b82b963648390806b5d0ffcd484c20bf8f0dc7bed8073be9f213f90ba031a897cfa70fd6806c
║  310ba5dbc42da875f72d8a7cee183e7e5e0fd840745325c23ef8ed7b55751dc05a4cd8c63d1d26c38416a1d8929725cd6451c6cedd541c13cae1448f89d92170
║  a18e4948970322c158d6adf7b499cc2f8a989bae0827e8bf8e53e2e2019c328095d65c20545a45320df7bfbd42437570ee070dbf1624c86f39ea96fe8576569a
║  ee4f0d53822813707bd95d6ae7f6fab3df297d45180241bc43dceb556ed35e6550c0adb059dd141d2e342dd6385c49fea03460373f4e39a3fbabda3c5aa4e3c1
║  16fbd9169c42a67d45a344e48d864940fddf478a8b5984a97c085b7456583b1e47441ee762f0307122579ee95884a2c2edf1b925c339dc4ee275c011e4842039
║  8504b064605eb319a0f39430ff7d3023f99c80044868dda451aaeacc0e76c14bb24065c6122f0d0e6bb04a3aa80748aeae60a22cac548878d65a2aad001f0d12
║  16b11ac92f72194b64b3ac8cc4803616317e1bc9d4faa314e7d4e48a68e89e8e9821a8a28d982d0e09ae13bac917dab658fe37f3fad2cd1d3464c88163db92ea
║  75a775e145c468695780c9107b6eb8e59265bcc1342bd317bb232bce9e2ac014a8609213953f038dfb93d537d24688b1fc37a050c138237707d2ada56fb97b01
║  fec008f693e1096e5192d12b279a478f299aa7919ea4174b4ac3a2e77c614dbb9ee15b1f59985b957ac9abb3efd21a711f63a870286b71125350d4ef84b6bfdd
║  951ff7dac5c1a3d729a0e73b4adf1c3b76e72c7f2654ba7d5aeb71df5075d329631bfa6c8492be80e5325ae6973e70d20014d47d9baf5bbba9f9bb827e2e63e2
║  d32c1648a519930f9a1ba40a99ae6912faaa0868531ddfc2067aca550767a36d15737b429280823c97a62007952665b191196efda853697f8aa596e212e4228f
║  b1e2ae3c208382bebf1f1a71ccd5110c2258c9c389c37454ce51c3cb7244154e35290a6735bdcccbf0630de2617ddcd5ca31abbcc15eb049d4d89c94b576bb56
║  1f460f8ce59d4b533606c68a1bf99a66edb95fafc791263c0582982a42ed9aad5124b66b24fb31981b38cb90f2fa9d7d3094572525994d84aa4db6ee398e9a88
║  d7786774f74b238e4c40eff60ab28aa701a1319603a734b611ea20a198f52f12f5688791623edc46e5d12cb3a4d3fb8c7d1112c90ef647b764ef9134eb04dc93
║  e3f660f96a4f19f56b8dce4d08c085c115f465b010ddf9bc6d21414af0c5ef876eb0e034b64e946b9aeb70749a5d447dcd09621e400f55e112faf92c1fbaf73f
║  64ea46fdb31aae3caf1f4eceed686e64c02604a583453f76b1148bea31389a5194802675f09a5a55e2b3dd814c314eabcd3b6b25345a561e163f52b0b1bb2b48
║  131fe406b5c3537ae27a397b6c802a119837d6a1e7ba8a9d2d446b91a934e032295d44dcc8f9220f5e0017ca9be5b8b8b3e41fc9009681cb0adea7a045fe8edc
║  9cb45439ceba1c03f066131fa12b0f4cc2d1939d5a77f8e84ac4da7a18c9dca041c7d86f27bdf688376da4cd9e6e01e805654a789a6be2ca46ee99a0f993002c
║  c9d9c1200eaeef6a27565ae6fa4cbac248c354e53b719f84fc059c4206e6427d705f96a93fe3154e756cea708f3bf21879854aefac4d7a2479f83263c3cc0d30
║  1f537547730606a8c15af06520e4c5578c20c27628043ab54135b18306f20843626e62f4e60762b4f9436a49ad0b805ac76421537d18b57099f0cadeb1d6ff43
║  255368b36bdf37a69bfb314645661b64338d314ce921d7f899d334d109e9d9935f598b8d48c644d891aa929fab9a290c401f2d88d9d5d37bb1c5636b6efb5817
║  6ef3c2f96b5f2d6b90a1721167d57cbc09c23be441d16f03025ea18370286c33ae88586922f5dcada23d578d4e529c9841ce0db2ae90b6acfaa9c56017fd3de0
║  02beedaced14934db468443f618ba6f785dfc3708addf9fa32de87b07f3af49ec3c726d54def7792ec27260d83aef1acd0b3d56d1a95bdc9a245e9d0e421b923
║  e6d6c272abb13de701dd0b04f45f684c4965f5af30fbac81acbceac95fe3e15c5534cd4f19d3e52ab6b9519a175ee76ebb9be84ff93f7533c03172154c65f657
║  c9eb685890d84e383608fda07e3768c90cfe123d7a5f1483c120580f2d0c24467cfb495658f9a0096ccf0283a8337b1102a6be6244673b9843b84cf425c0373b
║  18436d4bbe7397f2b9377f347bbf21c244a8bade5527eec145153356fbe03e1251612ab1c412e1e2bc98aad4d187d62a856bc379e0408e9e0dc896589a4a7905
║  8c36e768601892424e4509566486d53bd98a2f5be477e44696042075914e05802162d95c96e87bc91dd4f2ca43e14bd2ed93d97ff778c5a5558680e0c1386f88
║  ce20ca9192d0dff99a9064ee1b12d16043e1bc613f015971a3a6890494a50d89c29953b6a2b22a78b7c72cda3e2a9682a57d93fd8c243cc961853ff9b1b2b882
║  99672c32266ff1ecbf8c92d0c6085fdb71a697db5ae9114a80950be3406f8a0369da9b3e15a32c1b27661c149b526215bd8d1e1966fd2dc654575fc4c747189a
║  f426954bb9f39bc69a68bd559d5d8fd706489799947637149d5bae742196cae585d62a330bad22dcba52dc241a4629f838a5f4b39c6fc3e9d05b02546c66198f
║  f0eb194cd6777102721ac23dbbbea6e2a2daf8589cdc3bc44f6b403e7d673b7faf04d36aa0cf3eab53d8d10d41e85d20ea55d4c7a73427e2fdbefe5bf208681a
║  bc70d3ab04ff7e8d6dba5ea64ea499c7026b1898c8ee5e50a62705de11a49f150a46add873aa811958aebb312531e0e82fbad70ddc08f08feada2b22a992a6e1
║  17625d91977f29430e6e44d9ebc8f631e229b101cebae555216cfe77755e86e61306c2a37e77d4f9f8df78872d0f816d0f7e01ac18e00144a6262c4f89604f73
║  974f71c4359fc45a951d103f971101ecc4adedbdabdc67c85affd19c4f3316a3076bdd5a3cd35ec182859595eb81c8f5ac9d734796e4bb52dcaa26a088999415
║  a395f1c941ec84995daf2050202ed96a33e9b2b7602f366fc8e390271ab5027b3c251b481021532a7f1e032a9f517abe84a49d945571bc34050d1b5528aa321b
║  69f869e7fcd30d9eddf0320fa765b2063d451f26ba9688e2de9a0ef40d065116eefd655afed4b5ca7c1e93d3697d463a66a825a6a7b82eedd4af1b414370ea41
║  a7a865270ec4ede46501c05f1cd888039a2570d9626ff46ccdce34d80a86549e3181dd46d498319d84301568120a8a0b45767486eba636b44e1dace6ae4a1eac
║  2f2cd59b81e7547a1ab8a459271052f6dd93cf9a465793d784ecc27ed6997f69de25845b65f98279a5f448a84a503eb0f76b8df3fceb7e3e11e4c9804f651a4a
║  2be7ed65dfa538514214b0cb43901c9fd06b6ae640b89c890412734c717a4b3f9757f6af538f3e005ce88ea9d200b79553c784a1ecdd5d057f17ab9fe67fd0e2
║  52ee8f6efdae3c6d170bab8f2994fe0c4af979e5a735e0183fc738ffc4250784cc1473113d392df2967b2fce24670af15cbffccc91cfe7d2b34157cc4d9f5e74
║  f7dfce9f2ecce246d750bdc25355ce89718c3661938c673ff57063c3be471cd724c9d7fd0333788cb697982087515b24bb45f4df688b56578e59d539cad1773e
║  0a51e03940c90d383370f97ac96a2006e4b6ad65dfb2d22a7989cb72b7d8fff702378cf6db05cff8564b33974b331300ed7b7e0d99ef87fd1a9e0518ac2ca8bf
║  89f9add7410186a2bf81226e407f406e2465c486782fa4fff107c1d21b3113190e2723bc2457ddfe2c2fd446e14a1bd2b8294511b4b3174275b68d88603ad707
║  3578e88f2f033a996dac21c6187767433e32b6a8289db3a8199ae2e283cb47e0f18128a87ccd79167e37f044883a8206655961b5688aaf692fb2c62e15a2267e
║  00c1b5ffae03c21b80ccc1a8929b197233647ef15338985ca3ab150ca1c59352158d2ace1a6381fda1a7ab80ad7786aa04ecb6dcb45ec3d0d5ada2ce49605d61
║  0536848c93ef050e1118191e33760516c4d0e3464958848fa7dc24262c535a95ee686e72c6cfe5e856577191022437829fa8e600000000000000000000000000
║  0000000000000000000000060e131a21282c33
╚═══ 1 ═══╝
```
