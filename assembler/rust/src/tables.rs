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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  1eaa7028c232b61b7d1c1dde750058ebb4e87996fe75d9a2e337ffe099bf1114729a8644ec69bf5a9afbd7ad72779edd1871b51438f604567da65b0554fa1309
║
║  97a53971f65e608bd26126cd6b57a25c051a9f79f2cab31b9294d7fc87d04e8a8f06027df8d8cd5d32f4875516c4fb54808eb2e9529afbdc9cb10c172a1f4303
║  73d582483fec8ec841d3269b4ebdfae9bdfa4db6b32b786880eab903f19ac7b5233eb649716401b0d9a6b6fba334cacc906ed7f3674de1e69b8341d69af18d69
║  1216dd6507b990883eca4e357309eff3d634517182983dd703abdcaa64549272611362d040435046dfb7ddbed854c78c54b4b6e761948c3748997f1e99510b4c
║  ff18fedb9050c8f8b7f5fe79b1e1c0e5153b9daf6e4e9cad77b4de7015f40d033dc63dc714a3e25371a0d8b326171f23b6c3a8f25729da71d77bf5fca6370be0
║  7cc06ec6aa6a84aa1da629274fb0bf4ff002b228538419ab0966c3004a1f644b6fb21161f27335955d44eb6c6cea22a1defd940fe3ae91f3e6b70b5366d9af77
║  7d21f2a2bbcc6987cd02b7d8f5529a2a0c244ded01887022ea7b6e2ed05c36045022f9df7c6d1c855d67973ee71dd7ce3ad1c61526765bc9de40ca898bcc2b9f
║  4ca8ee20bbae6c1ac814bdc2e7c678be372c85d3880eedb827404337409a21409a2584c6e7fe11ea75c24f44ecf1854aa2a9b9e9326fb810066b00e68b9b4ad0
║  d0e23fea5952263823977d3b193f81b1d3c66167e3fb2841f5c721cf0d25c0df7703e6dffdf36c8509c761c847510cdccd6d5805bf0c98be72b4342cee8b0581
║  dc3d475f0d9df42f95054362cc88ff1a54883ed3163453510fc97a6d6af52c853d415f46f71ae433c6c335b6723b25d72220b51f7d3ab6bce76563432c563902
║  10ab218bbdf5bd870f9c6bd8a46144dc7964d0bfd44ca6345332ae4ab1b34700b562c837ef9bf61d072e170d29319647e729d931de311367a17af0921e6d6ec7
║  63ce8cad38e437f6a973bd828a4bf05e14dc0f4213f678f9bdf121e95d97cf8d9a1ca905e0bd1fe7d857a175c10a39b2b1196ae4a7273506aead4f764e9e4d9e
║  84a071d8a0f2b7ea8dc414d598bf2b6430b5c744d6f84c13ae082fc1941008b01c10fa887f5e20db202bd16e1661abec0461d8a97a858a2b93f315491d4f3f0f
║  1478065c74c33c9a242087a1d91648d1a207c6c3db70c124a90566a33eb578bdfa2edeca5c79ca18950775429b1d4c5c198bc4fe21513168298e7b2dd7a1412a
║  aabd6c4bbbc0de5002a4d9b0860e847d59a0fd427293188c6a41a917ce97bf7057ce3e081e8c7fe358a7287e9edd49ca2a9f7e168fb4993038ae0f8960619cd0
║  d15210aff4de4c45dd5537609af7f7c04ac9e77abd7c92baa95eb2932b0035058ae63ac37bd9aa3923d4858015a76414d905abe9a4d64770394e17de5ab54b46
║  150477565d2fb0a12db006e4fe70edd51c6cb4a27141e965b8ed5f332ed0a62fdbe35c8f684165732ff02f5c171a4ca78e218fac1be3dd046005de8178c962d7
║  ff49d25cfd23756c45ac8f9cbff2744aac19902a53e82edd2a89ac33e9d9cee1454f2e352efb5827a622bf216b31e003ca05e081c0f0e01c1f1582221e11af42
║  032f63c9b4d45aa6ecdc33517be462bafb495b351af7c0e584b9a10eaf96ff2b79785ca585ac57c0407e12d0e847e0b4d2c8a63aa553f2b4f55299c170b56dfe
║  43bf53998ad0c771d8cd155bd6d6da2d78449e13a3784d5ce9a2ca40675fbcf78a92f8d24b90cf437a3569ee8036706483e1b795f44f2ea65ae4709ba9db035e
║  a505dad8277c940c076d27a4871b7ebf63390a2adecdb1e74d61705fcb12fca4d7d16c23c69daa4b4e9169ffca47e78a6bee3e8bbeade172ff1cf8021416e03d
║  44c638b4f8622342dbef77614d6f5d901cd49023bd85f2d909067a0a7be00159a53142747b72d8084bd0d760cea3a13a6bb0d30439fd3f3f9c430ad1b43fba38
║  bf2c88e5aad04a6192e70b9e50c0a43b55a3e85036289b3114c4b29e1f19650eaffe6b49c497ebe1cc10ecd988840d0a56ea0e4f6ae05c58c7e5e0675a062863
║  868fdb982fe9e94223b48012efa943fc0b9f7f2d8e8dd22dc7fe65b8b18b1f74f6dd72560bcefcd87dfe82c14aa49fcda9a3010915d986dd18315b38ed6af79f
║  c0dbed2675da65f2056d270dccbe612b2cb07226e5f54af5a7ea999d840c270de26dcd5d3336916f8836723c3de67b6c8d75b3eb08348fa49ae2ba93bfba33ab
║  ebdd9169c4e6a873367922631e6fb15824c8da0104c3908aad3481c80754799b34839feb14740d0c2d7023d0137d032c48afec7485afac91e480ba0dbaa18f41
║  1e981cdb80898b42bb06a67b66ab0b5fc331aed41ec01eeb8cbb620ed6d773b103503fac7e152e800585784999dfab8a854e4443a61a84d7db24047554cd343c
║  522453364710070b971067b5b1c0b7e53bebe8e9cec71d323c632dae6eba65b70ff3453043e78a3e7709699153ae2f909a291db4ff654dabb25982b85aa044d3
║  75244dacbf64dcd9aad724b25e08e6be7f5d0e6984b17180eed1f8afb28e0e7653555253a1f1b12143a61751dce30ea7b361a47abb2a483d1d5992d476f8fe88
║  24138d82555ddaf2cb1f4c21fbc196fd10de20986c2a90aa8d65f26d706a44a4897c4bcd036227ede9fe07b4097bea20b283b5e9832167d190b51f3f1722f318
║  c79302f47831fbf3fc8225c316377726285cbc1c3d79f583258b009ce2c9143bdbb2632d8973e3334fa232c8112d22c7facd1ef9c4199b59dcbdceb6ec79cc5a
║  6f7042bffafe3ca29947508387baf1a9c81dbd3b01ee66b60a2acea0d7887ad6682dd3c06e9cfa449feb051bd893bccfc57e9d918053fd1c467c756a4f63d34c
║  015fe9a5656954befe1648a133c1abc833f3df1b304ddcdeedfd9dde8b9b508698ad13caff245b938007b2e0e0a62ac414cf9e9f26ec45bd9521fadb79bca7eb
║  ccc33564e0e4ef585e3e1caf878a014e6be0bf8f8b5bc180982a56f660568ba86e82b1e8152ea68b0f4adb76fd80ea38a772a6ec2b0f591ed5b08dc622faafb3
║  ea0e067c4cb5187f8bfcbddfbd111e22d45bc9d9ae57a7eac1261582eb78c7216c5c0f76e9048d677a46b251901465486d0c223c44c973b202ca08ae5b950a72
║  ebcdd170af2a3605324538b754a83cea7e261a7896e8eaae08ff75e2256a1cc4eb8592c1089089d8fd0d9283e8bd4122a6ac58983c22469f7bcf247a60173f55
║  faebbfedbcecc3a1a85aedf58a05c3146ff4099108f10cf8d0b47c9e15dae8e013198a7105072cdba601f7d744b55b5e2a2d478bd64a6ec2cd98dbeab29d795f
║  f0ed80f00f022d9c9920f45f1098a5908f9023058297ba6b29ad4bc3b1f7f61079a1c4ec32f08756054f24aa09469322bd82e8b0bd83d96cfa9eef017c30e9fb
║  ef22a6d5cebdba2eab9202c1834f878f3826999f8f9286c39fdff6269393e33e2a24e672fc10a896e5215678899afd833c2a49a6d8f0a17d01228cc4000556d7
║  0b53fd5fd6c40067c8ecbf7b28a545818c6684dc2a7177040df74e53d903cec31ee34677c89d5c6b84c38ead06b6fad41302b71c3e30b5b32689655904c3c4e9
║  98fad9d60ad3c4b50a9122949ccc316d38f8d7eda15daecf8246f0fbc143aa585672a99301669d8e19542de06a795c363d9d4634c19a8c4b648f5574d8f36d66
║  5d5034a8fbc773b2ac2314e25d97a678451ee1ace865b725e17e3709eeedae3c50bbae7cc81d44a1afbf4e226bf59337bfe6643eae5c7afd78daffdfd008a4f5
║  c320349ab7e16ea329b5b72282bf0efbe47b8a3cb9543e5d50a27e510cf184577408420cd1af81fa30f4e8daa8fcc82b9aa71a1b3e0b7afba57c5c9fc8b64265
║  b015e2e7b8b46b64ba67eecfb9202bedb80469799af7bc4bbe815b2b5ad60756973cf1757f103c60fa4c9ed75752139d3bd1b8ba9b52ed160e2ca7f9c92224ab
║  441d96a25b7cc389ec7e02ad435083357f69afa2d706777451fc4b9492a55bf0e3f4d390a2e9a6c890780277fbb45fe3c258186aafc5cc986de3e7a53422136b
║  e3210a857abc55f55a9b200ab8f2c6678b6c2f5195bccc757e04753ed20a9ef8d1f7105f62f3e55d01fed9bb2b7cb9ebe9253665470e16fbcaacf3187c67096b
║  d4de20c60ab823a9c6ac1124a3c4f4d09c5442190c6264c8b4454bb133d7f1477f54717cd8fc917cc8eecf6a014b8d9ee1e6ec4c9231e9fe925280a56ebabc2c
║  87bece8347ee4c5cbf221f965e1e3fdf8721aaad5a097f6cb4b1148ae36f70bdc4a7ede8f7770de2164735ef8e1702fc83c905292fec64a9f890a211c0b05ead
║  1de55e7cfd193b1507560638d97e749269c2f2657178667a54018cafc5cb6b02b4d07f46b1361a7741185da1887c2a29106a9b3421d8aafbba661036304f760e
║  b075fbbef1621b65a4b395c1424c4dab065d172f4f0807a82e9f0b2422b60cbdeb09db27178078f27ffc6c93a5355ce83561ec2b0965340e87d311e79e57de1f
║  01cf3dabacf83c9cda9e646b99dfd679e36a123481e8efcdbd6851fe236837904405d666655a01823d3c0f888c5c432fbe066e281482a55ec73a6588fcbfcfe1
║  a27bcbea1f45eeaf5cb0cc056343b6afd9d039b269d0338c4d958a4318abb2e039aef41302945d3eee57a90609155a40a15bf6fbef68faf693d42ccb77c800ea
║  350129a581f37115a81eaa6890246badf2593a57cd4c34bd8a969121237c97f4af832ee8a063a0d5f283834a6af50e72c0fc9015d147d0f33df87c335d90cbfe
║  63729fdc7bbd035f4960fd15e174dc86a297440a05ef2d0bb06c84503ae049d1eb58556a1e413d0ad647a8ead430a4dae2bd91a0ced53c1d80a5ac9d23d9f119
║  5c82927544a34dbebf3a58825095cf07f84b5d072a59f0ff554d32d6df151e26e4318a8f019ea68781ea929fc1de9766b05452874f11aad4085d7cf4daca68d6
║  5dd84292c9beb8728820d85671b24d09353b2fb660466e44883f267edaacada0f1ef4323d5cac90c20b8c3856165606d8841fd362d82f33ba51a168f7ff18fe3
║  69c08f5c45dacfa25d853c7ebe2036e7bff6e524dbe63090ca26037892d848d31298b945a53e4d5c308fe022554433f1c16851b2e66824de3c726952fbfe26a1
║  c9da0af226efe9f296979716c1afd3503a32cabb5e95ad48416693d6cbbf7364dd301811175b8af0e990905ec3936c92b2e1a36f197fd8dd566b3023b0fd57a6
║  e0f3466fcb027ff281defdf7594491d850e6b3144cf709e98388a265201bf9a3b3eeaa51252ff27a8a8201f102db8795ebc16f008616177ee54dc6c99f3343c1
║  a32289a8457ea85b98d3e27b5b8ebc090db7052d1d7ff33eef159ff4295d62fa9aeeed021672882a2895719ac759b9c79344cd31dbdedc8d1d6b957b019ceb9e
║  816c5ca46cd84bb7334a6601425dcfb04c15b9a0917576cd874a043181fe358f81d5bbaa69366a4c0d16a1bf842b93bea12d00393999289b7dfdc69385ff6962
║  1a51f1db89a4d01b23c6199b6a5a972ad19b4064c797ccb76fcedce8ede4dd89fbe937e83f81f753d1313bbcf6d2e44105d97141c1f146796fbb49a888c0c521
║  a32141f41cc01a79ec6c1e8480a368ad35cd9997a32e9a18c458188a6e7338c4425b1d5748c275cda4eb4eb0622bdbdde9e7b66fe2f914c4209038d6179bed90
║  95590b1850769525e21c502c323c83e0ac0e623ae319197a59396f8416ffc23079f6abf6a11307b55b119b338ccc84c51081b565abd0ba7151de84ddab92c634
║  f9ee1508a703596b484bded2cee9b22a01d6931fc647cf738003c9b301e30d8b55f42f10bf961af147532e2ee74dbb3638698984bff526fc7d5ac86f466dc5e8
║  48c0ef4a6c8c740063a4de43a7cdd4af69313e53d6b70133cfcc54a672f474f3e7075fda3a37bd7a22d649136a874d78ee1323927cae1618d324d7cba02f2cd1
║  43f8f032d355c2b0e166b92cec153420ee1898d8c3b54c7930df96603de3e6e3481b9742f8b198abdb4d833a1cb1415f47d86ae6edf48a6017fb52b8a1889d28
║  51fe11d9b380127fd026b50674432aad4aea552d49631fb4e8ac96193d3ffdd78e1a3976b95d72d71dcfab914e8915b4074cd1942ee998cf0245dba99fbff026
║  952c54f5dba3995d8b3aaf844efc66006d7677736e9c00d9ffa5020bf35d77e7650266eac2a3a88582bf8d1640a2f743bd4fffeddd09e4513016e9b9e7143349
║  6b43873b772a2337db7ccf67ab8cc8164393e542de913b4032e7ed2d7e20c1bfa808e31624f170dca72846603cfa4955f39bc92cf85aca980e35cb5dba33ea7c
║  bad67b586c37b52692e42c57bb4df966972a4d5b1d3fd8572229ca83b85eca2b5b6946f25d0043acc5a9885c41f1830f0bad63f8ff727a7e4a8bca15937a9841
║  328beb94e13f3d0e657459725a798d220f5d2813924357656e023bc51a233c061058564ebb860f3b108e9889ce5ceb9217161dae0cb7d05b33ac404f2bfe596c
║  2768a1a6baced4f603112136435381b4454c67b9bdc3224266a8b2c9daf6ff295f6b7c82a1a3c5def10e233b3eaeb8c2ceddfb393d425574d3e50564a7a9c3c5
║  c9000000000000000000000810161f29333a41
╚═══ 1 ═══╝
*/
