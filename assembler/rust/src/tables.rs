/*
UAGL ─ tables.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! Module-level mutable state and static lookup tables.
//!
//! The Python source keeps three module-level `dict`s that accumulate across
//! every `assemble_uagl()` call made within one process (this is a
//! deliberately documented invariant: "Single Python process invariant
//! preserved... `_STRUCT_TABLE` accumulates across files" — see
//! `UFA_BAREMETAL_CANON.md` §2.9). `assemble_batch` compiles multiple files
//! concurrently via a thread pool, so in Rust these need to be shared,
//! thread-safe, process-lifetime globals rather than per-call state. We use
//! `Mutex`-guarded `HashMap`s behind `once_cell::sync::Lazy` statics, which
//! is the direct equivalent of "module dict mutated under the GIL" for a
//! multi-threaded Rust binary.

use once_cell::sync::Lazy;
use std::collections::HashMap;
use std::sync::Mutex;

/// `_STRUCT_TABLE`: struct name -> {field name -> declared field type}.
/// Insertion order matters (struct layout walks fields in declaration
/// order), so each struct's fields are stored as an ordered `Vec` of pairs
/// rather than a `HashMap`, wrapped in an outer `HashMap` keyed by struct
/// name (Python dicts preserve insertion order since 3.7, which is exactly
/// what `_compute_struct_layout` relies on when it iterates `fields.items()`).
pub static STRUCT_TABLE: Lazy<Mutex<HashMap<String, Vec<(String, String)>>>> =
    Lazy::new(|| Mutex::new(HashMap::new()));

/// `_GLOBAL_TABLE`: global symbol name -> declared element type.
pub static GLOBAL_TABLE: Lazy<Mutex<HashMap<String, String>>> =
    Lazy::new(|| Mutex::new(HashMap::new()));

/// `_STRUCT_LAYOUTS`: cached struct name -> ({field -> byte offset}, total size).
pub static STRUCT_LAYOUTS: Lazy<Mutex<HashMap<String, (HashMap<String, i64>, i64)>>> =
    Lazy::new(|| Mutex::new(HashMap::new()));

/// Test-only / embedding-only helper: clears all accumulated global state.
/// The Python module never does this (a fresh `_STRUCT_TABLE` only exists
/// per-process), but our test harness runs many independent programs in one
/// process, so each test that wants file-local isolation calls this first.
pub fn reset_all_tables() {
    STRUCT_TABLE.lock().unwrap().clear();
    GLOBAL_TABLE.lock().unwrap().clear();
    STRUCT_LAYOUTS.lock().unwrap().clear();
}

/// `TYPE_TO_REG`: UAGL type -> AArch64 register size prefix.
pub fn type_to_reg(utype: &str) -> &'static str {
    match utype {
        "UINT8" | "INT8" => "W",
        "UINT16" | "INT16" => "W",
        "UINT32" | "INT32" => "W",
        "UINT64" | "INT64" => "X",
        "FLOAT" => "S",
        "DOUBLE" => "D",
        "BOOL" | "CHAR" => "W",
        "PTR" | "VOID" => "X",
        "GVector" => "X",
        _ => "X",
    }
}

/// `SYSREG_MAP`: known AArch64 system registers (identity map; the lookup
/// itself acts as an allow-list gate against arbitrary MRS/MSR targets).
pub fn sysreg_map(upper: &str) -> Option<&'static str> {
    const NAMES: &[&str] = &[
        "MPIDR_EL1",
        "CPACR_EL1",
        "SCTLR_EL1",
        "DAIF",
        "VBAR_EL1",
        "ELR_EL1",
        "SPSR_EL1",
        "SP_EL0",
        "SP_EL1",
        "TTBR0_EL1",
        "TTBR1_EL1",
        "TCR_EL1",
        "ESR_EL1",
        "FAR_EL1",
        "TPIDR_EL0",
        "TPIDR_EL1",
        "CNTPCT_EL0",
        "CNTP_CTL_EL0",
    ];
    NAMES.iter().find(|&&n| n == upper).copied()
}

/// `CMP_TO_BRANCH`: UAGL comparison operator -> AArch64 branch condition.
pub fn cmp_to_branch(op: &str) -> &'static str {
    match op {
        ">" => "B.GT",
        "<" => "B.LT",
        ">=" => "B.GE",
        "<=" => "B.LE",
        "△" => "B.EQ",
        "╱" => "B.NE",
        "∧" => "B.NE",
        "∨" => "B.NE",
        _ => "B.NE",
    }
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ tables.rs ◇
║  kapsam ─ 3981 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  2fc8a851af840dadd8a067448d82815d6ba4233aa6e3d819ea423036a9643048a89a2379a6d88adf850b6e8a0a0a9d518e7134b0b1e285d0be450acdd9eaab09
║
║  578edcc78f5afaab1c8f29531c2347ceac46841e93b363c0877c72c5a283c2853295feaa6c69847c6c94e823de5d1304b124c545d8d169af05793e0cc933df03
║  6df46ebb726aab7e56538765ed9cf6afeec2d4546a2a8f84ce899d9123832ada4def8af7a3e1e2440654396f9c37e85030c25d0e1ce41ad85a55f59c4b4a645c
║  d3293154e39113418f80e8844a05854b10b8d74024746864104a7abec8d82be1e9d14a0fab169b68134c4ebdb0be83c953d017cbb3874113af713b0cb1bc4883
║  f53e247738223c56b207e1186a661a0ea3420c618395e92efda93630a933cefc6f0bd733eab0dbfecf0a9efecdaad499dc3c3bd57fc9c368f72a7575ca604a5a
║  650fe5e2695fac38af67dbe808a45569b753c8bb6b4914cf418e995bbb8fec0fac9df1cea3a17e7b345d93173cf38a3ef1b63bd0367e8fbaceb512e61fac29c3
║  b9f3ea7587987e464700501a3ac7e0cb2a73573610ead39b8f85f338c420d04693d4783788c71dbbef8481025049c692fc0feb2822f9e94a407be7b395a2408f
║  7b92ad1bae8cf88d817e88eb52eb337f90888eeba3a410fdb7b2714bb4709045a5a8559ea0f0653d4bff4db9730f92ea9dc3affa2bfd562aa4b3a22c1f340379
║  3552c05d68b73f0418ddddb2fe51884e3ad8c48356c340ca7f0a5238dd2fe640bc8c65e2cb7ace2f545ad6d77277b2efd3eeee181b3981d8542e54b30a100b7e
║  86541b5621fb7fe3f4cd411cac6b164d2dfa3dc83234ca7cd6ef01cd3ba99f508bda12d3984515876d20d8e58ef48b7f609437b0b48244990b0c8d19a4b002bf
║  9a8a3b808042db6cb6d010ec2ac62dd90ef646ae06685bb1a083f39951198976470d289a28033a9f8612236fbd31569d5be467fb08b2faa38a4bad40bbfb06cf
║  bcf7ccf49831adbd783128f580ba647855eb8f91bbb5f46892a7d9b0764d39f815346b0156ea95717524f6793bfc02a13439d492bfe391924332898cbbe81c63
║  817f573aa66de1f910c6588fb7cf61bd768ce206d9185b63efcc0ae89b5d01fb8f84f92c729793062f95692dc5c19d7b3e193e367646148e20e583eedbcef174
║  c4ebe6bde9a7eedbfe5a5b0a5cb4aaff48de5ad48c31d684d6e7b1c11667505d7dcc88b427f942ead73381b7d2815d4041a05c023e43c39e414986ea0b762f80
║  07dc3847561deade72a9fc188379d4240fda428545c80b6e9f1721f047ac455e5c307f4b93c2e45c922a7df0e579dbf6f2a6bc278d402921b114c10da6d14ea4
║  9a2099f7539408d8eca648f7c0d8df9c5f3a60e2a731c3ad2c65f724a1f951054f9aea1c4660c2439621af966beeb88f6af92d8e183b6b487378e34f8b269904
║  1c7eac87f29ec3ebaa90271d9dda1c1e60e5083f097fdb5057a1346b48cd92a8ea5cc38474d38b3177e456f497cc03e60a56890b34b281c21c402d952fd5e09f
║  0664c265639ccc39ca3b061024cd2cb21c45f847abe92b0e367fe1fa11e840057aac036b5a8f673df3ab8b59c876511429b86953a5bfc3e11254c5bb39161dd5
║  24ee5b399c4235eea992fa02077fbe30c6349dc208fe2af1224b07185a1040776659287b697cd52d71aa1e51e9ee9417680972509fc6e58eb6fd90947dd07a56
║  eb8bc9cff59fe98d54a5a8fb9099aae556127d84b3096f46a7a4cca60fd8f17c9451e3cf38d3f50a4fd3e26b7237335be34ccd4ffab79e6853e02777acf39aec
║  bb9648f4f48f2cbe3e8d009a3224866d9d0292b468cab0121ae7084776e90fd5b2601a9352e9b526821cc5a84eec5394c2b892c0cc378f3efeee562373ce8d38
║  887d7f03a6892a06ee2f8d72fe470b8254ce2315bb1673394f3b22611c0b4cac299d5de06b39bdc64879c588f85657b1e263492c3dd2eac2ca930865f8e3cdae
║  304ec39088d0dfbeb434099222e9aee9cb7e9e4af4ce54c4590ac40e1fd496e467c70af229488a670ca7c14e4a49524b15556c5cc37c9cc1efe4cde8190aa559
║  1a9f5afb68a6927ce8e3a73829db4b4069ace050c5f989b3e5e0e794b31c9a2149b5bd42290cecc9948f4bb119a2147de73c3b3972a78d65c690bef619cbbb52
║  e1fad0c30038bf5a3fcb75a599c68b41ecd6327deb8fc7e8d841fcc6dedda2773c804f485d710fcbd2b829eced7e6e02df2c614118d1421d5b732e0db7fb6f96
║  6a4b6553d9a0c6a54be9779a59a21d719073793d323b336f9b6e158de03c2cfc49eb6ce3229a445786fc85188bf7860a5afb66fe6eb342fe87ae6b7eed6f8ec1
║  fbd2ad7591f61fad5f88af0679c44d3caa023b5dc791c57cb5b78d01cb22adbc4964a5dec52fab38929dc07cc6cb6cef82678e64738676ac527d173e2643e0f8
║  c90e44359fea2a67942d8b0883dcc2ec6a9831492f18e3aa128ad4ae811d67026c33ac73fde5c72c210ced81c4988b30da5cf4a7c83b4ef90a9aa3bc9bfa62b0
║  75d63b53275e7e44772e049c502e82765c1ab15e8c1ecbe20b91bc8c2eaf44099b415b524cb3b437a6375615bfdb82e39664aadf7d6b9f94dc4722eb90cc929c
║  fce43e37f3de40612eedc856ff2ecdbb0a14a7d5ac24c57ae8770fdd122636159b7650e75c503675e552be8615e5f68dd8a3957ffb1f06abbf0f2d3d050f5bd5
║  71ba1c5872215975f1d791647f849994600250e8fbcc75ec110871df526147694f74f6bd358c6c2c60603cf7a421941d9d0a5f52cd80a13db0da4b8528225d02
║  949a2a0009afaa952be523860150e3b71aa4fba6c70a7fe317a1b3f1fafb842614f67911a7e50aee1291b1fca02de6fde0bbb38e496c4e8d50830e54cdaaa129
║  764445b6a19c52d59350c64ddabd1f09ee9c47e38eca77f58580610dad77a58b9dd368fe2ea95c9fc5603a2260671d61544c92a5352fcfeecb326ab99367ee53
║  182b4afff23de08a0d46f9d518c114d2df26404accfb3344e92f4019188cb2c05a1debac0bfe042caa21db3b9474edf235b16dc0bfe95c292ccf1047bc6ab58d
║  ddfbabef34954cea9dbe0d97135cdb239e9ebce3c166d8cc3e46c014125764ab433893d76a2668f56976b4eafa3a4516ca65dec85a6428bbda32d3af1c5f7ec4
║  9dae1fb909e3d9dabe05ab88a3c42e479628e95efe3457dd453ce2925d8643cae4a87c7d0e6cb356f1a8b12702b4d47644c4963bf2fb69c7d3c8277feb9436b9
║  4ab3385bca7ea26795bee5fb49bd0caae4f24149af84c290a9bee789e23b7b11342af3069e0e5ea31c73c8839af4b628e8a7d7d61bfa0a78f3b3ff6092322425
║  56f70c19c255e466fb1da8073409cf8bcef033c3846c63e2893b4109e0fadbec5c7f9057bce279261313a4087a57dba8646b9ef61c8f94d2a9264faad5c6cee9
║  8bad0a93a506ccbfaaae2e71e629f2f3af3ef8ba0d27667b87e70e51601a1ad92c4939ce91b1da894c50983176d98e32a65025796b80d2d9b56d8c4f97f07173
║  6d41ab224b76d7d501e4b8cb4da01621e9e37404f3adcf1592212bf8a3858f5b16519e7df961d8eefa577d2032c0c4ef00a5ec9cbda8645455b9de44e4001b30
║  7af61f27f125c894c6e2f2620f9fa9fa6eb7734f948dc41e900025a9fddb2d87d5bccb294ddcda3216a239c1cf4ff7716c8f79817d989dbf42cd72743fb8e411
║  fb36442b0399c95db7242695dbc181a29b92ccf6fd87a6766cb69d75a3c839f18d21c08c8b826d510b18b512193fdff372dd312e11af9c98b16392ffe9622619
║  46ba64539440d8ca15c2972eed9edb39f31b8741c98c81e23f38f32238f1819d8fee4e88ca8ff291ac27295d11219352dc21bebc522662456dd78e4f9820e68c
║  ce9bb50026fa5b58d20409b6103255ddfa04d096b3a5cd275e38b968b36a395c649aa468b05f0201ac74635926f5e62f511bc918e04ef419728c3565fe1e5968
║  e55a49ec387e34ef57803e77c626ca0d96e102bbb7d096ffc3655560815beec2fec2bbe9685577f226828ce642fc685dbad064f9c821bb81101449da506a3150
║  34ae0fd3fdb682c2dc5e0700bc820438cc6a9a5863982baabffbece122df3cc6c3d9174e69b3ed69b1f2c2d9485f626efe9fef59c162df78fb04fc7f3c9190ac
║  df3c1754d63188f90e9a050981ad13c3085a7ce34f113c92444a4bc1697aa4793bc85033272d83e46e99ad89997aecdd66bd32d334f371245fcd0b794293b918
║  76cd272162d14f1b278ea3ccab68410dd8a593153239d8252e0031b98505392cdaafab6c3efa656d203245c9e12b57aac77a20d8f41a2ce8adb90d6294df6575
║  c6edebb3cb8e99662663f1c0ff6bd73096964b5b37a9183635fc0589e40eae3e47dcf6217c9c545646e5a0b19f015b059bd88c1d545d3a4c47f1a9a9919eda35
║  aa628af80fcacd0f074c3ab2ede167cf5f56d6b980db046460a52ce347ea06da417597c56c71772f4ade0324e6e24b3e08831580ccc54442df269aee95e632e1
║  3028bb5327d03a48f2a0275e6dfe912e52fdf3448d69f61b2112487320814ebdf8bfec9a56fe3dfea237cef47d29aa8e26d0d5fcdc51b9a0529cd9d510ca9a1e
║  bc0d1337be35eede4dc73f869a68e44a2148966af01fb4cb4a138e8c24da77735394558f22f6b0178698e4e20ca52644687000f89df79d75808b31e6f88dfe56
║  f2ebc305b8012985f29dff3aafee4459439b7786e26a7ec1ac2fe3688050ce3665ccb2544ae410414137629c9cc303248ae6a219667d62f6416a99660d5ebcf8
║  3d0f63043414d710c4fc26236aa28709f11c20502fd9abacb8ebc883e021450654d456f22d6f315f79c0ac6f2adaf8649b848b2504eb1e583d8cdf792721a765
║  535b789f4fe1faf922add449194dc4f7f38530da80be41f0b813f983cd7cd78b21e305b46823fbeef0a2776357168a502d4de9401097eaedb52284128fa66a7a
║  9bf84a7a1aef3f6ab50d180c82b7c678431332ec40dd8c3699a502be5176233933d6f397e216490b0b608b665597ccc8af4bc30cc5c1d15b8143450162485b01
║  1227736c0db83d2e980b9bd7859e0fe16d794eab18670d69bfa4824b94bacec5271a71decf6dc7c84ad0e2f2d364e60cd1e1be131afabac494f4bd3898e2afa3
║  cb75f16798a7ea8ed75955fd4299cb01315116b08eb33060f79a5dcc2641b6f12ef07ba010c29511e9743e39bba07247d9ff192e5c79827209decf4b6a6fa885
║  044bde6888713b5ca9b91c764e708da3be043ce936bd07cdd72fc28c554d183c4d6a1284900ffabd27d50b40e3b2af6b47c5ce545cb652cca57e565ce4193b41
║  bee59d983c303c3ce5cf088276e524b669898e7639b449f158674bca71aca64ff9e183347499254a3536b013a36b8e9352a232e4aaeb2d37a8508f8de74c0258
║  c60d9d5389237c40a1f989e9fe9f28c8623a4258684f6ef34323a17019859d29ac32c8077b2f275580958b4da6532823bf879209e61540570deff34fb718aca0
║  7533369cd4e4c3e19ca5835b4b79d3a55f42ecb6b8063185e9682f68e48159a8fc4c0161f4399367e1f2b3ef0b83ffed9eb6b2c5c748c2c00d334f293b68943b
║  186d4bc5bfac6479572ed7ad5e0013a5c74d2025da6d37adccbac34697b1479ccb5da5ff93559bcba0cc0196c10130d0ae4940b7e5eb36752636f8f3d4d9fafb
║  0ad9ce1b8a05728bec3322db912aeb1de68ec99f612e9856f5a33d0cb84fdea2fa5c82d1aa47545209f179c36ec89a5ffd7d6d11634ac37b48d900ec55ac4d2e
║  76d958d9ff23d3572f2be405a7e734f966fcca23a3c1700ea4d6ae975f1108aced20bedec29c73ada377d9819c1e2f3377c01ac50e3f7372895b2ad4b71877ac
║  ee3dd66c1f75b5e3b4b13c4fcefef178d85572288607fc8c99a209865b47d634d2bd3e1f20bf5491cf9a1b7ab4f7294097e24e5cd92f177f8333dcc9119d87e8
║  2152e6671396d2ec5cbb1c794eedb639dcb61dba09da8d0a0509b7b665c47d5d1db3e0d225e80d10329862181fbb2388d0cebe95d1c4a9d12e9e7696f421100f
║  536e2621c64109a4034924b2e06be4e158046acfff38ec1394ac1d21f82f2536c6fea56a3ac14113d61c2ed9b92b55c1c17437a79af98889ccec7609d92a2cb8
║  057771bbbba836def77421da076c0b0a034aba42ac7de34732cc9429334fdb67a8aeff838b15ae830fff502c0ba70bbfc7156ed0ac4333fbf649465ba35a6d26
║  f7ae0a7b6b94c433a6fb136a6b77e5443c5bb27c46303f0f9c1d55fe1c93ef7444bce44c3f372893281f83261daf3912d567e82af1642962aa99348b2341fae5
║  ecc393f065a012adefff274c517266555a3243c0dac521e629afcb8d2f76cc0d949b85fef8cef870a801ebc39195d7e200e6b98dbf8e5a463810336c027c8147
║  e556e54ca28e8eece11cf6a5e769ed7510383f9eab00c76c6c1ac1893555b1c6eca637ceaa4ca7c2d64d684e5165dc81c6556dd56fdefa06a9d91a4b4f67a549
║  05496dd2dfee20213db1c4f7fdd6e1f2fe151833515e8391b9161ba0d2eb0d2c5054656fab27919bb9c0c5d1ddecf4121d414648585a7f879edf000000000000
║  0000000000000000000000060d11191e252f3a
╚═══ 1 ═══╝
*/
