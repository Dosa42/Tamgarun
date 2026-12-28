/*
UAGL ─ lib.rs

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

//! `uagl_aarch64_assembler` — a faithful Rust port of
//! `aarch64_assembler_braille.py` (UAGL v3 → AArch64 GNU assembler).
//!
//! Module layout mirrors the original file's logical sections:
//! - [`token`] / [`lexer`] — tokenizer (`TK`, `Token`, `lex_uagl`)
//! - [`tables`] — process-lifetime global state + static lookup tables
//! - [`types`] — type sizing, alignment, struct layout
//! - [`func_state`] — per-function codegen state (`FuncState`, `reg_for`)
//! - [`helpers`] — small parsing/string utilities
//! - [`expr`] — expression codegen (`emit_load_value` and friends)
//! - [`call`] — function-call / comparison / scope codegen
//! - [`codegen`] — `AArch64Generator`, the main token-stream compiler
//! - [`uaglbr`] — the UAGL Braille Latin container format
//!
//! Public API: [`assemble_uagl_str`], [`assemble_uagl_bytes`],
//! [`assemble_file`], [`assemble_batch`].

pub mod call;
pub mod codegen;
pub mod expr;
pub mod func_state;
pub mod helpers;
pub mod lexer;
pub mod tables;
pub mod token;
pub mod types;
pub mod uaglbr;

use codegen::AArch64Generator;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::thread;

/// Compile UAGL source text to AArch64 assembly. Mirrors the `str` arm of
/// `assemble_uagl`.
pub fn assemble_uagl_str(uagl_src: &str, source_name: &str) -> String {
    let tokens = lexer::lex_uagl(uagl_src);
    let mut gen = AArch64Generator::new(source_name.to_string());
    gen.gen(&tokens)
}

/// Compile raw UAGL source bytes, or a canonical `.uaglbr` container, to
/// AArch64 assembly. Mirrors the `bytes`/`bytearray`/`memoryview` arm of
/// `assemble_uagl`. (Rust's static typing splits Python's single
/// `str | bytes` overload into two entry points; `assemble_uagl_str`
/// above is the other half.)
pub fn assemble_uagl_bytes(uagl_src: &[u8], source_name: &str) -> Result<String, String> {
    let has_magic = uaglbr::has_uaglbr_magic(uagl_src);
    let mut source_name = source_name.to_string();
    if source_name.ends_with(".uaglbr") && !has_magic {
        return Err("invalid UAGL Braille container magic".to_string());
    }
    let text = if has_magic {
        let raw = uaglbr::decode_uaglbr_bytes(uagl_src)?;
        if source_name.ends_with(".uaglbr") {
            source_name.truncate(source_name.len() - ".uaglbr".len());
            if !source_name.ends_with(".uagl") {
                source_name.push_str(".uagl");
            }
        }
        String::from_utf8(raw).map_err(|e| e.to_string())?
    } else {
        String::from_utf8_lossy(uagl_src).to_string()
    };
    Ok(assemble_uagl_str(&text, &source_name))
}

#[derive(Debug, Clone)]
pub struct AssembleFileResult {
    pub src: String,
    pub out: String,
    pub source_name: String,
    pub uaglbr_decoded: bool,
    pub lines_in: usize,
    pub lines_out: usize,
}

/// Load, compile, and write one `.uagl`/`.uaglbr` file to a `.s` output
/// path, creating parent directories as needed. Mirrors `assemble_file`.
pub fn assemble_file(src_path: &str, out_path: &str) -> Result<AssembleFileResult, String> {
    let (src, source_name, was_uaglbr) = uaglbr::load_uagl_source(src_path)?;
    let asm = assemble_uagl_str(&src, &source_name);
    if let Some(parent) = Path::new(out_path).parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
    }
    std::fs::write(out_path, &asm).map_err(|e| e.to_string())?;
    Ok(AssembleFileResult {
        src: src_path.to_string(),
        out: out_path.to_string(),
        source_name,
        uaglbr_decoded: was_uaglbr,
        lines_in: src.matches('\n').count(),
        lines_out: asm.matches('\n').count(),
    })
}

#[derive(Debug, Clone)]
pub struct BatchResult {
    pub ok: usize,
    pub errors: usize,
    pub total_asm_lines: usize,
}

fn collect_uagl_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = match std::fs::read_dir(dir) {
        Ok(e) => e,
        Err(_) => return,
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_uagl_files(&path, out);
        } else if let Some(ext) = path.extension().and_then(|e| e.to_str()) {
            if ext == "uagl" || ext == "uaglbr" {
                out.push(path);
            }
        }
    }
}

fn thousands(n: usize) -> String {
    let s = n.to_string();
    let bytes = s.as_bytes();
    let mut out = String::new();
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 && (bytes.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(*b as char);
    }
    out
}

/// Recursively compile every `.uagl`/`.uaglbr` file under `uagl_dir` to a
/// mirrored `.s` file under `out_dir`, using a small worker-thread pool.
/// Mirrors `assemble_batch`.
pub fn assemble_batch(uagl_dir: &str, out_dir: &str, workers: usize) -> BatchResult {
    let mut files = Vec::new();
    collect_uagl_files(Path::new(uagl_dir), &mut files);
    files.sort();
    files.dedup();
    let total = files.len();

    println!("Assembling {} UAGL files → AArch64...", total);

    let uagl_dir_owned = uagl_dir.to_string();
    let out_dir_owned = out_dir.to_string();
    let work_queue: Arc<Mutex<Vec<PathBuf>>> = Arc::new(Mutex::new(files));
    let results: Arc<Mutex<Vec<Result<AssembleFileResult, String>>>> = Arc::new(Mutex::new(Vec::new()));

    thread::scope(|scope| {
        for _ in 0..workers.max(1) {
            let work_queue = Arc::clone(&work_queue);
            let results = Arc::clone(&results);
            let uagl_dir_owned = uagl_dir_owned.clone();
            let out_dir_owned = out_dir_owned.clone();
            scope.spawn(move || loop {
                let f = { work_queue.lock().unwrap().pop() };
                let f = match f {
                    Some(f) => f,
                    None => break,
                };
                let rel = f.strip_prefix(&uagl_dir_owned).unwrap_or(&f).to_path_buf();
                let mut out = PathBuf::from(&out_dir_owned).join(&rel);
                out.set_extension("s");
                let r = assemble_file(&f.to_string_lossy(), &out.to_string_lossy());
                results.lock().unwrap().push(r);
            });
        }
    });

    let results = results.lock().unwrap();
    let errors = results.iter().filter(|r| r.is_err()).count();
    let ok = results.len() - errors;
    let total_asm_lines: usize = results
        .iter()
        .filter_map(|r| r.as_ref().ok())
        .map(|r| r.lines_out)
        .sum();

    println!("  OK: {}/{} | Errors: {}", ok, total, errors);
    println!("  Total ASM lines: {}", thousands(total_asm_lines));

    BatchResult { ok, errors, total_asm_lines }
}

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ lib.rs ◇
║  kapsam ─ 7003 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  2dccedc1a304e4ab91dc73d3a3afe9eac84f7fe9acca799b0f4e34eb386f07c9aec167b34cb4aac93bcc02396508c6cfc84be24fa239175d671a75eee3999005
║
║  1ec4b887010f239cd20bec994fedb46fa1abe6587fcd78de825563b4001955d1bf098cbec84516d2b7cd285320d9f20a46f544c865c81b6774d33d1458acb04a
║  4e7960a212a3df92c96143822748baa7dd9b8251d07f0359b69f0e8dc34e8424fd969442866992eb236dbda9fe09ca636ea29fd938f3160368814a315c222617
║  6150ecf1f8db203aafc485f827430eb648d24d2feb221a77e7ace02d8cce98d235a4d2ebe0a1d46de41ccc70020f6d9a037d6242464d4ddab262c59e8825f1b7
║  7f1341e4c23f480fa03e1744c9ffdd54c8b6f7f4e9f3bc13223aa99d910811561afd4c616430f1d1ad22e3f83dca1d04a8923da40a308ff2ee32efe607833469
║  5d84d2b3c17c320548a3cdaa48190811bc4bfd0d98f8256136f699ebb73b4d6cc0125778f96dc5c99952124c0e308d7806f79457f9133c5e308b9d07601a6e6d
║  881049365494eda6b5f4a79cfba738e9403184db3a7533baebaf2797609a1236f726fa6f8f060a3c31486672954f5e8cde5de870240130a0d3784394d2fc08b4
║  b232c40c0b316c0a69bedecdc84b6247d8b784b38f02742009c97d1f9ff4ac197c57161e42ea2e69548dd0351ee6efba0a96dcf2bec3b259883f5f66640e31e0
║  93cf0a0910e3e48e476689c05934d62ea1877b5115a78c352dda956de600c84dc792465bb43d2cbf818f7f2322db9a4b77513dec6747deca4ac80dd9ff73edb8
║  8f39fd905d083bc3fd20315e5c3b13573102d963866ff770f4f031d4390716ae5e2326fdb29ad3a5296d2959fdaf5723300052acb10087834e0533c33ad1c9d5
║  aeeb44ebb3580d2b2663e62b789a122d3a6a1f3ecbbf65e0dff696bd88737a6e89fb8859e6a84edd4dc6afb9b81a14513b18489641ee6717c18430690bc66482
║  a1b8cd85d113d11b3b258dab5a43beb88660b2b769c11410cf15421c65fc48d36f4aee8399fdeabc17026c4d245ccae31ab8560bb82fe6300eeba8b7461f183c
║  1e6b9d4b65b938057bb263d2e34748c893ecc45cf5476222d910bcd2eedf1d2a3c60b942cd9751998a6e274e2e80354145ce09167b8ac9f4f9c1f7e6c335af21
║  8706f5157303d435ea8711757c52f1f48e2868547c642f65a3aba633278003f5bacad179aa29d736140e3015d074f106571c26e64f1f5805465a9693c4ff6244
║  805bba2e4c095b4aa35817ac35aafbbc2217afce3df8626fae9609426a89f254fa9988ed4c42f451b5ed6631750013c0410ee497f0f306213b77d1038624569b
║  daae701c120eab6db68a5a8fcf9ed84040d853d656260a73663243abfcb23a28ab7a01286654950b18e156b8f9a1da48580b776c11ac01524934444c9f784cf4
║  4c35f579eae8a0aac2155bbf5b448e37a59d9b787e0b7d4a929f196fa55438d954b9f588bf61a4c66ab965de8c56ebf6462c8a4f9846ebab244b0f85c1e7b50a
║  d56802deb56c07c4a43df97bf9b4d89a9ea91766c824a313f283c1c702d64a83559373998c25307d6c9c0933f6de7851dc2bddf95b0853af67e129421bfd0cdd
║  7e553134e9fc06f2ec15e016d2f6cbe5b833e840f44954327fd398b07bcc057aaf333c9ce3a80740c52b59ffbefa163f6247ad7d59bec6ac76685ca720be283d
║  9ff107ba96f2d0bf1431dfc4493c8ab8d4a8801ecfb3cf39e281bd5399846a2369c2a9725b7340cfff52b64ca75128343f92a2cbb0cc9b8863a2cf2ed0213ed6
║  bda7386b9f9b722af8e59819965efa83be36e9636cf6c91876a5fd32a9e1781b88034f10d7286ae286e2b919d34bc8554bf9f9bddd7cf8e72e32dacc742d4667
║  66e3bb79ea49eb82127a54d6d5bb4579a45ffdc9a4c02b3f168e77901781486986a812000c9a8eceb282b1efc505b7265c6d24c985ad4846c23d6eca7fe59cb0
║  5ab2558d9f498848f938bc4598d7b78b068892e35a398f40a963445cba56ce140b14071919ae95a8b29c969ac29c4f022a5c3f7abf7a18ea8e5e6a3ef1bfe46a
║  adb7e354184bd3f2f77b1cd1fdaf2b7063062bc62a1c00f42a09810cfe1fcfd775621e97fa92fc2630990320ef336319e9f49da3bdd9ce4b8aaad5ee783d9160
║  0cee0260ace4795eb38ce2eaf8b0a4f87db7dcdf0a73dc0c89447316bd63df12cb985ffdae71b771729737c7ff34504fd0f31e81eff94948f5e435982ce82e5d
║  bb29f17715add25a36dcaabfb47f2abb4a4ca1f6afb523da4dbdf54eb49b281168d7c76f9d0f497e331ffdab4da61856c9b045a3abfd5416e74448d7e6c70307
║  bfcfbde8423994a2c79379edc0588cf013a413d739670197ac5a5f7c43a3fd060bc7c5810ef59295e2cedeff99e345466be4d4042fb53170b2472c27c31e4527
║  8c7b4dfee0c02823d82bd0066a2bcc18e058e4cb0a7c1c039a098f3a91261d3dece395d1655a0dd63fa37af390807eec94b2b80a527d71e92ab482b5e4b8ab17
║  3c3f1d6d04ee317c85c1c81acc0ffc00254c31b07bd4a87fcad53fee275f6e8df5ca91cb05852d9a7ebc2f66ccaa08e079fa8a2c9022e48c9559b38867e3dac7
║  56eb97721facf32860c2a1d5c909090da5b4c1b39d45358727fba293232efe7f2a1243b53b852ecd205dd7bd3be4322169f0464509120d4a61c1d25d3595f547
║  14c16b3101f496a51391fef16f762831e5889d381195732180e352895613e22eca6d6aa27065e0e9eca66f09c8ad5d19311e6b10e8acaa0056b36f52bc9d5429
║  4b5944efe7500356f5591ffe0bcbc48c8d8b4e797e861eddfa2b868dfc89866f1a237f1ee7b1a1b9b3f92d1015c9e79b5dcc83ba8775e7572f9291079b379149
║  725f73352ecc53003f2ad6bb783a7450fe65f6093b41567b32ba9dd3357edded24d390f2a0a59c6434d8200065745614265a760549b69cf10a6a077831a0e53c
║  9199f14ceabf4d15e56e6beaead0d18a11577e4d2f7d514f79a351e55a02c250ca6955d94b4990172cdf730b959a6198975b1d80bb93973fcf5742a2cbbf97e5
║  1adfadc1436e095c6d956ed2c7e011ed79c6f377d882ddc486e4b86cb2df25a7c08cc3a070556706a71bb4ddf9d9354314d2f69bcfddb4d4c5984d2c02b3558f
║  cf0f668a04549e47b4db42effab4fe8423ff527408d42e72362a457df9dd15cb8d7f37d452841662fcdf1b9f0a087f181df3327c1691a7c8549029a38ff7a89f
║  889baebf3b14a971cb75af705b27695bc582346ab3fe4e79cf80888e291c388c10286eb8f1ea26a6b2534380aa1d929674f7f24686a0ddc3f3c9ea48edd48e69
║  13403be37383788ae3f50e99df103d5f4c5df1e38386408900c6cde875db44bdccc5434122837763041ef50bae6ac2e5b245156125cfc93e3eb4b13d03bc9212
║  d2d20d9944c9c1544fb1f12991b25e8a65ae97894c9ec5b448f4ab3d7659706b763702516c25d1551eac51ffabb61033ecf9712e75c600235c4300e98d6d6c32
║  3e5c962a8eb78bc752bee636f32fceef50b1c48acb00f9c37914b2f91245f6d04afc4466e351ac1e2285c7d9094cdd4355d84d93bab78b21fa96464e73d5b4b2
║  170578de846a1583fb74fa4e7d7897731ddd5edd86674ef4a5618de6a0d09fe4ed5a6b00d5858ebf01f3012f2b65d5a1ecc91d860026a597360c5abec4e198ca
║  86e234c194260c94b514ed6827ef920e77ea8667984f33c7ebb2cf7fc368253ca3a75042d83d40ffeafae55e40d62ea67983b51a2467ca671958ebdc147bfb8b
║  7422eaee29c81f3cc1b9101f5236796970ac9e92138310be716833cf4632b908a8a7a737ceb41da6f3ea8d04b411e863da77dbfd3334df27dc6b618a7e463d68
║  deba01130cd528c10cc2762aeca9e002a7b4b2049221a49a7b8fa1f1a529a94e5d58f0ed260e3b02c1c2bb9860a47c7d4f83787e14101c9cdf3d47d029d87244
║  a71d304d842f40b2a4a5ceaf6c3affa11c30c39954259c187d9ffa70d5bf9480d831834afba2fea55c50ea070383740041bbe323811ed686d83dc26ff9f75064
║  aad11b9aaf92e5f8074e8f7f67a5ce6b48a37bbe1b5ae324cb963b1e1c703ec6a3f5a1668351af10b1a5ecb239245fddb7bc1d00784223736d1bad20d4fc5088
║  03d7f3c341b9fdaaf50891f8661428e87b1f0f484a8fe3744c4a3d6995c224952343637f28130807447dff68864c417d85f9ffac32ee5270a74f9c62450e24ad
║  c37d6e9238728c63e699ea8c40229389ed84c879aaf097197873b8fa786a2c9fac48e550afc8fe77b3e6dd2433f9aa22678939f52e48585023e33579c30e0c7f
║  dc9ebf1dbe0dd1cb982fdbfb700883f4ebbfcb15bfd6635728f2581d3929ce2888bc48b4fca9c466d6eb851a0807f26cb780aa7292d2a4dc8641978878fe4437
║  040a3eb3e071d518f94e43d2cc2675eee803569f946b5b821cbb58a561cf61ecabaffbfbe2e4ee6cf6c4c53a8c52357e967b8ed17d9ccd8f771e264f184bb60e
║  345a666f07e97e59f7769bcdb1ed97baa3c3e8f130d9ef1b8cc08644cd24150525dae936c8dc69f85255fcd59719ccfac7be2a95d6c78380cf2b4bea078ceaad
║  ac089a8cf59f953ff5005c2345fa220053314746c68a8a5fcc45c10e26e5c15dfb54131e0f252450c0603b8f1b7b7f0c3fb059fe4b848b2aa4b7dff39182c51f
║  78ab27b2e3d440ffebd78e4b385491501f3bd9c20ac3825865b8f1aed3a343a58b6bd5fb1cf099b99a2bd64bfc90a02bc2cfdc0ae84e14e0224eea1fef74ddb4
║  1143ca6b4eb3d4664d6a55f50ae27a9aee0510692f82e4062a5760037297efecfb483dfca747065e4374c3e3bbc877c44a1ffdbc0adf02adcb713217d3fa931b
║  c269d54366313be9d7790d0eaca644bca851323f1bf1db0e71bbf689e5a9f36d6e7a870570a70fafdd08f7e2463fb1d91c6d99020961a554b7f20587dd91a40f
║  cafaf80c6150d415a2df6a8727ef9252d841bf3586ee0ec159e214179d5fcc0fcb6626817a918baf4c554e3263727d6144843dddda2b02186ec9471d45c69213
║  c4c9fe9c4818ecbc22066a45863c9f1d828dabde8341dd0f7acae94c288ac2eca2a58cd198bd477b4e18f2ddbb9fdf54c936fea83afdb031ccc8d375637a5105
║  d72e9dd83b546cba733affb7331825799fdb458e0f22d25a16b18a8f4dc7b39d3e9fe228153d133b0844a5bbdb9ab20d5f69d8f196b0d62f7ff0db418395bd32
║  065f01966b42bb6b8051fc88021e21488d3cc737f2b5fe1ea0a5a50a48fa19f78a9d557680119da99f921e239540c5d632a93928c675a92da989f5229c97b684
║  844f47296d4d7c466fe09f38344c443dd44e4ac6e7e8fffdc978d611b3aebb6277c0a80ccefb4156634cad2d4e8e36b8f0569cc97100ec6bf129b079a8165f01
║  d2de131ef9be59e1a5bc5bed04ccf1e5d8a03670326a155ac9314b186a51275590c1fdda7d0a7a10cc65b54880b0784ff4b359ab9924d63d13d89a34a67a2cb1
║  a3565052eefb9fd29b1bcbaec3b55c8650497f4446d94fc29a61f23708f278ea9d5f1941324eeb0f305b59c8c564027f5bebc3140c94cfd9c2876f1eb958d1c5
║  4c4c0da88cce6f512f1de794cf68b6726877c1dc010bdf797856ff821c48e03e4530646a5076fa2d4b68f59468850b0394db5eb413173aee54c7e7067fa8236c
║  5698d699831f4042f06e1a0811ae88a216f79d5f5a49f1a39ac155141c9ffc3ac9f1348a3580d5dabbcf5c5d1ceb8b821bde281116ca907e9e8ac892d069242b
║  132f6bf3882dd5fd149d9ffee101962e687cd80465441e5dee8b73e789a8d3d17edad3bddee42e5cc9323660886fa1e6cfef8e506c6fad501287e1682f0b280d
║  9c73261ee64acac6aa1f2b748eb11d0e5b7ee0c908322f85af0f4ebccb0a9578172a6bee0ce21e8e77a7c0ba05c36ba9fb624eb66203c8fdaa5c26df704a842c
║  75c481a11886863f5dd45a54cfc8221fc0cb9495379a80f1fb8cec40f0cc8d5bfb2c719cffb61eb646182261c441df41f78951b9ee83df4adb90f8fd950261c2
║  65ed09065ea30ec88e026f45440f77cd7ab7b273ad5bdc48971a774c59eb41fa2b189d94c35d759ee0596f282419428c3378366d67a7ddf1f7bfac73b71742d1
║  d33c8382fe1f2aa3ee9a926c6b9d7313a7748bdd0940a29630457886bafaf0a08e5a2242389ea6aeb135c6052d4b3388bda806b9d21910ba8221de13602204a1
║  ff9dab93dbe1084b75d4aa4f2482dc8929c66b709cc5d19682c950c098016d4a4a078d662845907bc6cb3aaafdcbd06d342b8e0805538aa77616aedde2578f2f
║  9e036bfba8dc066894d9dcc41c6268c27c7282358ffbe8b03b08ea1f50db7214ff0a68ba7fa5e6bd3ee1852e54691f66ea4d7569e866f5d099d9979689eab28b
║  d857ebd9e7b1f1e9904b0c5f40fe4dcf1eadb757cc80415d91ae8f3d6af18bba712740b233cc1aef15e583885f34dbba61354dd46af209873f92d18909576b68
║  091f324e6591b7e4f3fe0428626e8296cb1742567b96db080d3faeb04c5e709a9fc0e30c203e4bb0e6ee0e1f234e575d5f80fb031b75aeb0b2edf3f800000000
║  00000000000000000000000a11171c232a333c
╚═══ 1 ═══╝
*/
