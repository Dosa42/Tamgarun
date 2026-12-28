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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  f788e8dce2c74b304d9d918613ef9462ff204d482623924793fe22972965321f85d3bff227fec775b96a5185ed718a81c910f96a4063887a8a77e2cf8f81010f
║
║  5f717e4217dc264931f83ec3c1320a3f4a5f0e334a4e6fd4064150bb7f079f7155849a24d2534eb9f39b85672bfd233e99422631225a7cd8798f4567f749a549
║  cead09fa9580c1fbaf63995f09efb2d4f4291c693f3846c4913803114869f705f9fcb2e883144bb13c85beb4fe637f33f104cd918d11933bb8415c3e0e69c6d0
║  458adc5921dca4967791fe9f2c4a83b564829829387c0945a4041b8cc181d0e1a10b17f1c70622b9a531b6d5a621b31788f5006e13f35055f2b80cc998e9a14a
║  c5c86b9e931a12e3d2d5a0d1f2be60907cde6d8e1b4fa86dbf33316ecc17499b8113940db012e9492d7921769bf788571f390ff0b870803904a0e77202c6eda2
║  d828e3aea599d376faa1a0b2729482b7db08c92c50a56361b20b77d4fbbfd2fead8a2f1d8a3343e6ded627080295967ab8c3d2e87994d54e5e9c24d3fdec26a3
║  507058e6299a9bd4e5571653b9064a4eaa350215ab6e6d3b7b308bbf6ccdd118e3c00586f9388d6a6eafc810b8e4ce3aa75500e4404837cfd5f07d666feb9d14
║  8cb6c8fd04391f9e0c5fd73cfabb1138ebe21a96b5f5feb1a2248ecb1de01004e5972b3401e98736bf3ef9570f0570865ea443d0d6f219f04fced00583182d1a
║  61854a4590e34c6eb557d875cacd08c3d03293b2a65bfa6b2982ab34b94a402a9717c44ee650697b53e8137908aa05b725debb89476d34ca7fa41e6c374382e0
║  2c193cc89c09b3249c56dfc96a4fd4900dc1e5bcbb3cf7bc90f76756246819b32d1df511dfd04260f32e03bbabc05b979e5370b3f93fdb0f2834d7cb8f80c01d
║  b5c9ad952cd8438723be8c97209b8dbcce6cce9553f989c2c9e7266fcf193ddd1c1e6338bb346a40520e9b08d82f7b97a0829eec881185512437f55eb776bb7c
║  b04b2173a7a309f0a6ff6685356de2847052febbede9bfb5466f5e7ce07e6ce954c0b4d495b1abaa5f9fdf7b6428336c5b7a9e90e9fd9e63b657d2ecc2902574
║  d2cf7ee79a5e1798ff1e8ab5b0791c523f83a8f6f9c46e7cf7038e5a91e30c6a8ce079073196ea8324ba5592c9431874a5c7f736b36b59fae7968a0c23b6083e
║  9d546d3a31808ccbc0f118e08c9a7985e1d97d15f7f178b0de8cbc79e1acf06c48a64b26063ac904d91875df9b070f1f09778ce277ba52d374f9a242830285df
║  3f98ed530b3718e50aedb4b4f0e734c06d8ee0a3be8aa47bbc2649c83bfb7a0a668ce4de72fdc3792becb4f235732a0e074b0c4101bf1f1b8ae0ce4772d2b86a
║  1be9d24d463a8dcbc402400e4c0cd9f8fa4e02dc30b59cbe241288c93790d75f608fd9fd03de05a4f07bfaa3824b2a7e5668342a240608d5318b709353add706
║  d5ff47bb0f1fbeba8db0c6789a7efad82941ce9cf23893cf0f9865f36f155e50be38d4cf264f31deb513ea70e567d0819ff90331138694d1ec66657b30821905
║  7d70ee1ccc0a051fd7312e0174692fb98a49c36dce0264377dfe7cd66a9bd128ff99fa8da7d37ec46043122a0f50da2c931a909579e930a3e6d5828f35a09212
║  387a913cf4561cadea8d5bb1e6f6ef1b43a58e04362f2c887239f54a75343cec55cf367f0409842f6aef5f81d7a7747555d008db5284998cecd858d0509de48b
║  4f94d2417fa8b13e3eb49c9b8d3ed7e3328bf62562280f0ac6fdb93254f949ccbfc965997e0070436382534c8896e648aa415fb28741fe08a9a092a044015f45
║  7ab4960de3757553574676af7c2e0cb71f28458e2c131b0370f54342c53c85734463b62df1a25a3c3d209b884dccc255016b4e2f09b7c02c590bfaff33b01d84
║  6191ebd933fc451ac6e506a2a06618ebb228659a81a434f43ac60bdab24a654d10453725e1bc39253fa84b115eb9a03347a45e92c8b4de8b5f2ea5f1e16d9d7e
║  6715642d94733a3812929019437915f39ab15c1e57982cb8d355b627a3f867a05f9a0072afa7415125e2c01af75d756d4c27b06b28ad1104c73ff99a7d4a9f92
║  0513580fa72f7321236f5c387b00cdb2372d0dd89435cdf89c3dbb2f598dafc3ff2e40d9c8de650c0bf9b95c1238b479f101f57823354d9856f14c0bb96936fd
║  8c21726f9b664925865ffb80d3bc419ed04e2b70c0d395043395b010a474e80c60e06258d21a3adcbb238a4a154786e4908718b3bf5294368ffaa35305e468e6
║  29ab76ca1981dd8c64a582399d0d2aa23cf775512bddeb2af86ca2377eb6eb8251e1cf035831f54a87285a43e0b0ac91154f1a3d1eed74041c19980676f186b3
║  58d8e155670d631814568083d52e6da522ba8f9fcf7a44129cce9b2af933fdeb41fee74dd6974079ee13ea3c9daa15a3cf55f98128ca10ce93c3c7319c3bde69
║  254aab1f7a80a351bc9e30f4c7a067978935fe6f88e2a3bae38ce9a1243c5705c4982746667f3548da2f92f45980c05d2f5503baa3e2c805189121f74f27935c
║  29bc6d88f6f6a0e3a2f4d92037dc71a4629fd33b4a00a30ab8250daeeda423c9fbf3cf6b7bc9b201a696fcd94771417018e561f1eb2577b195ed619448d448b0
║  dffbb0c9731bd5894bf9e5b61df6c246ecd6461b064f908fe78fa512ea7e134206bb0ca9437203e145ab5d3c9d34ac51c3a933079de5bae448e7c30e59faa709
║  8cdc7bddad36a453807062db203ecd1cdf113819e1080141123b54138f547577d382f1ec1032e0c73b84c529d67a92b2152db663ed9f57039fbb38e44af62fef
║  38dcdf8a9bbbbe4e0e6b944d290087500c115e093ff4caf791ebbb37d7a8f011df79cff98b523885e81096a3172a81de877d5063d8b9c43f5489d296a8a475fb
║  ae3580069ecff92ab0e5fe24d72a4422b6b61098e4466f700499cf1bd882dbcba53826da1c39d33e8277d92d99afe8070ea9891090daa8613465862ac22c6111
║  83f9ec76a0097e6e453b9ff2a74e20f3b70311bca02f338aad117a05f5edcde351ff3c18fd685075b14e107693664cea9364bba191ebcfe76621775e080ce739
║  2f9c9bfbab5e7f0488841e1601f311d3b1bf4be80bac332747f46358bc0a6449fde8272adc74920d0b9f4218bb5a5f0f514c4ecbcc899f84124935d62981d2fe
║  06cf36b6e3fd2390aa93be911ae2ae30726ab041f369f093d1e7e46d890258decdef2395fcb7978c98e8ddaa84dab2e0f40b89819ffa8baf871923dc9354af5a
║  f53b463488892a5f0ddf0d6a44b63a066a032a06623cd798e718b45d075a2c7cc364a5b5acd0480d48fca90ec1ad95319adc264dcaec12bbe7371d436a7d9ea9
║  fa442782181c9c839231016bb6c65a1824c5d713b22d467b2f636a077f8717773bc593a46ef001e09e07751e069bbf4e6b288cc3b0b88958dfc70377ad531786
║  2e78fe72631380fe5e6cbfc647e0753a001e90525d81b00d2a27e94d4cdaa7328338d55e4f86770f5806e4dd6a48055aedb5eb7704230430d8343626aaf37124
║  c58ccb5ef07ecc0e5a7e6428ffdd664a2a79923586d440b9b5ae1d196ba9cd08740e2a50c200143b549511110a47d3077fca6b83c10ea68eb9b148481457bff1
║  b2846357f1cbc1245dfc3e87cbe794f7c1bdeaecc19b5b53d094f11b08cb1be160a89d8e462aa4dc0940c3f10409b6ca758ad09cddf881cd083c16a3e397f61c
║  51b246d0f5b188b211a6b4d7393b5b65e29004941a9e40cf3ecaa1d4659bf20cb56e18f874e134de6a027b21bd876ddf58e0538f335060f56456bdd9a4967447
║  01ad703988ceee80a4d68fd738e0491adb73beae3f1c1534c54beb5171814f682a3b43041a0919453d1d0e584c4f64c0876a0c2ef785b819a113c10a190d0d2e
║  9dc38563c16d5979395c6bb81191a3fddb116252992d52a9062b4201a32e82fb802673bae42039f7f10458fe1f5507109d5b4c29ec4d91b229b0bc59646d74c1
║  c9f68e9a10a86d04152f653089bb53559ceb8e26997273f510bb2791e18f8da85dcba1b5e68fab758e9e6fd3e3facd52e73609575feb1752a5611deb021e6f6f
║  ac9b977d062de02cb128a53e6c47f3b259a3223968867de832eb1e252e8c8456b5357510af0a43e7c561c6eead1de107fe58ce2bca5671d59ee9c8c0c3f986bf
║  bfaff2a32894d7e173baeaeb19b5c3e6565180b831737779390839425fc9eabc15ef073b68c386034a24932a7b8fe9d4ce566cba821094e754a2ef6b734a5388
║  aeb45ebac0d1609ed555cb88ebbae2ca34895ed747c123d3eedbdec016638e3bcd7e90cd5502ff6389c4c8f27b02d92f115a7b595e88574488b6f8595712d0ad
║  e7a1bd92ad27f3b36b8fe9fde42482e9db9a477d4c682cb40d2a952c467c71d1fc17eaff5c1176fa0d506560d429ff92073d103c29f736d8b207ae0e12d6cd7c
║  d45baa624bf05f710481dabd272ca4eac03024124e1d864f0f7e7c7f033c28bfc241d22f044c1d8248d69fb694734a1ea5735b3093e2de121f9fc691cdcf2e61
║  394d446671c9fd8e428bd2cc14b9438d18f07af8bd32e69943c2d58f80b7048f57f20d54aa5d60ce57deaf625913966e53521179b98c761f323c770a5b764dcb
║  40fd7f8d606edbecf316bd572a5c94e3273ae38374e91165f8499828b4e39028deab8c884664c8fc5f822690df5e53c8e51be89b2d22f945113c318a18dae039
║  6e9cecf0a5b72e4b51cd6665fb001de073b2dcf60b2f93e18bccb1440b462503bbae5daceeabc543e89f4aa68fe38c9019495ac7944d8a64ad70cf702a539b2d
║  fc0c57936fd8713f93c4fac16ce9fad4dffa04d26384930664e572f1a131e437ca63e97db517e0127d8e6d1f795e21f6a68176f369a4bbab848ca0ba9a9e995f
║  0233145daf4d2acaf05409738326fb9438613e09745af60e661b9220a4f34edbe7762446cb7e917f4e330c31dd0d20c400601811749acd640412aa4771feacde
║  8bc18f681b223c3f00dbaf45f63aab8d4c12b87d582a81a4761a32645afbf05742c4e5ae061a1d94270debdd87823258aa1c26e03f4c95a349d7a425d22d95ad
║  54648629aa6de814d00fb7be941a385c40e1c3ade5fc148d3de08febd33141fb511de5d32e55b12e94614b9d733896a2f913e4f21c9c63cdafb633e6388757f0
║  37d41e06c44a18b743a2177b9212d5a1e6079caffab6277b6bf9208d0df54cb553dc7aefea75806f4e7c33e77493fb4a91aaafae7e179d4b9ea32d5348bec3d7
║  00374cf3c16af72ffe5c63ed0a4efea60d7ea798697db4479980bf92bfd95a6406d594bf0d7c1e83ce5f2199717b9cd64a4728f62e8745d57c522ee1b6a79dfa
║  ecc4b8a63705f99a670a07f482a481f94f9f830a94223e86ad403ce04236e3d61c70665b419333017a5ae676c4104b30f310eb4bca0588b41c7222147ae23e19
║  3d4153b2cda2a6260205715c83cd28b7e1c15e14d8c9636d30ba5371820a61181f560a50b7289b3b0381434bfe5a6a13763258be49a28618fd8d8a420c9550e4
║  040c18e2e4dff5cf05212cd67d660e0905d9f6c9ebd573a7b0fc12b4b8c4efa92429c765c0dfe283c8e6865010c0acdbb7906356a2372621ddd21aa3229c3a77
║  0b3716a46b8556faf46472c80dfc106e313c86e78bc59c7abb24c05953542b4f0d393f98d4d9d4467bc5316e29fe9f1ae5e151e1c22edfcea0d421c133562bb5
║  c3312e4c77b3668fc14839ecb44fb044e729636167323947a3f2cc15deda6d5b29807f2df0e732803abe35d8895ec496fb35e2865d4842be951bab4fff2bbb46
║  7ada567acdf6b62a5a1cde5a18103537eb5133370b08a76b328a2a6479777ff44ee2aa279b1a58e24eebc30266ff8a6b48dc99d7b24849a35d77055bf88bb5fe
║  26cb16d03d31436cf5c55020f7150971395e3bed393e905f2d0ec352ba616031bcade26c29722d6040a74288895067ffe52c8d0fbf6af28c02dcda0c73c15bef
║  fe59afbeab3618187d26182fed13ad74e780a659935c4a740e554ba9b47c5712bb75a4545dde821059d9d7c9765776c48e81ea9e6a015c7c36cd3ef1cb8a856e
║  171e23335ae3302e47d2a20708e549a5c1dc5dc157fc202334a10ed2951f5249af51f1d87558d3f3244c693c8a642c651eecee8dcd2806547edde7b7a45d9cb6
║  847e311efb43e7a7ace674f04e6e4554ad07bf48632afcb27382d236ce3465a714f323577e3ea830bde2a95bdb17c23ae1c5bae4260a3c8373a9f0b837f19bad
║  de65653d348692b6bde204c3a248a3a201775fe5d9ac8f540ec967e6928325788cf7ec8cfd6c269807732ac80232e6727b8be4b69ba985d52cab61b3e4ccfab2
║  ed385f93ce9a982320f84a922443deb9e1ed12e16e40a05c7671ed5021296caefd4a319028e29cf9d58eaf318c9b067bdf4ad52b4b38317ac2f70096de740f8f
║  88e9a5d006daa02a10c655499152406bd687fad25f213003f63e0794665914b9eba7c4a23aed5fc52b93244c6fe36ef70f2ab9476d9cb5170e521be81b3dda77
║  2d3b46676c729eabce214d545b82b7fa03173d61fa3e40a5bbc3d0e5171a568aaab1edef6f8a913a494c5b6aa6acdff62124272e3b589498a8b4f3f700000000
║  00000000000000000000000910151c2427303c
╚═══ 1 ═══╝
*/
