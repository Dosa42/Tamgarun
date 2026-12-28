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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  fa438c7c3095dc82f55766168e27ad41ce9c85db88966fcc5d131420ac5fa914ea0711ef63be610b54f40173b9b305d9b5483cd2b93742773ece9a9a135f3a00
║
║  d002e3dfc64c9401539936c830a839256fe93adfaa8a793892f0f5edc3cf1adb0771dcff0a840c705ae657738fe49ccd535d9e6ec9a1c6de593b9648de054f8e
║  26d555b998946172fe3ba89db9c6d3a4976b30b23d5c96c7e677ae2045e9b52a9d895c038207145d8fe276f2000f60fa29e4f420b6fd55fd23931d0b541bbe2e
║  b7934f54f6b73b78743a051e37b77a55ca8d5567193315b4c162b22624f941b03741c30edc128a357e583dc074bb449213b1eb56fb35ca3b96d2bd9d2819749b
║  5663a7b44b0937e85058fe7a1c5baf60e224299cb66fc52fe4c55d64be32e792c424d4cb42d8f24ba4081ec2a89220e49ad7750a606b0647bfb7622bc0c47708
║  f9f0899070a029762f39e61b9472fee4273154bd68cbc9d7c8b48d6a24261a5bda5c7166a25856696e10aadd481268d5cb0a2b55ab26df3d378a1344d23a829e
║  184a176982bed57d1b1fbcf411d6a9233b7862e6ecf33f6e33eab65209ec0132659f1763e8a86d2a91350b49637b2667a36d87411f02fa0d56f0d606f1143b01
║  5b94d612aa09aaa114d7656e87919098eafc503da4add5242b692251fd8c99bc0b32a9d2e85b409242e8444ee9c09f07ea8a8b1be2c138a10b3977d33faed42c
║  b0cea92464f6d9d80bc77cd8a559c534497a7676bf4392acc4cf6acb29a5eb7884c5c8038dc4aec2c4980c5163eb0a08b8e981726f63e1e7e262112a057e6a42
║  338345afc526b981b6ffd0bf2ee3eebcae4fe686936046b4bd534075226c6152af4644f0eec87ba4e59b0ccd807038248d9d4547fec25bf5f5b3a47673de2c73
║  9238e84ef850acd95695676d95638e9d5871acc814fc4780177393571882e23842d5c8ee1661f272e5c037611de0f91c9100325da6d6d64c6b5c944233c32c31
║  a9529e70f6e67fe4a8ee340675745c2c7ec7a0d5f3806e316e4f83a9a4a5e96dbf58e1ce7bf20c4ee8eb35ed402825c372f1fde2de027b19816ec6eb19c2fa78
║  9023d4ae2615af5f88859b12f2c73636f255efad593b11fdf9836bd6429b68c25f82f4d640aee3657c4b5139dfb046eafb0ca422c7f06649ac9e41cdc715bfed
║  747452d744f5e521e4047d0bf890d1323a9e536ee7bdb09091fb39ad9a5862826cca0f099e4a700db754ca76591a56343a20d35f16b9e2ea624bd4f7e33c9142
║  208edda9e24bb5b2ea08d5d0d7d90fd7fb8c10045e4eecf6f7341f777b552dd2fcfb0754211a44a5ae6ea860f6692ff8022cfc3247e55a5d5a120ea748039112
║  8854e7178f75b5c0a0981e7637177260585771bdc50738555179da4c33af5b64486e0095016709bd26e7734b76ac2d3b75a79243f28587447804d65426f35363
║  41e927459871bb93be86f5b578abcac5f5e8b124be17cc1056c7a599364a7b1b8e0605e334458dbda56d68e78df44a1af233c66d3b5fcbb42e50e711507c8837
║  df4042c985c27bf47c491eb29aa57f4866b530a3529c0f5777755f2ae7a92896043b809027c0a7db9d1045d90af10984d1a0020e80cdd3611f92d66472066641
║  8d4f9076479573d369f47f109949903be38c9ccb2338f0e2c9d6ee8d90e56258e56d8f4533a956fe1585cabc41f5e5ecfbe58295e90bd80f25217056895bba07
║  92df4e19226dc510f4de435a7dde5160ade740bf3d06584616beb4784e355fd857ea531a3aae90c6bde64071ebc56fec4d0321af07f6ea757bca45b7706ab56d
║  da7534ca0501eb6c099682e50af5f59feeca2e1e3d4f70e8118a258389211737ebe948253831e1127f49fba4a38bbcad91033f06f0bd7b1c82c003735ed46a94
║  a8620c6298480c53cd0615f04d270bc8c8c87e2eab9cca5017669ad916c48b9ce8562a12457c054acc9c07bf291f03db60e6b76ce791785888a550a600f5e20d
║  07f3bc58c01f8088656cee13920e808445195dc38283b1b790176e5196f752f744a12b1bd882f83a7045a59e5af5e9d31e8735649c905e41eb222e3d8dc195a2
║  64791c1c487bdf94e7d6668d7ea2cce972202933271f9736b5b3fe7970f7cd53519353a63e0de823f3d2842dd3e049cd5f1842fedf1d7b2e692796d502ad4c35
║  0310648635f4da782b2cfeea9ad38dad18695d4689a719ec6f10c5f0461c402dadfaf29b5c801d063e19bcb2ffafdbf1cbf4c105049ce6bbb55c262a32706013
║  5040aa0942a361843af8c44c835df189197e3b11bcb49a1c3a351457b04ee0515f7e795629dc0389f9625671bae347b7cbff03b9255b66745aaeeb04dcba4d21
║  a817664f6644bde57f82afee5d70c426aa524437fb2e6d489c8a24f8394694f64de75fb3506667cd0f955bfad1cf326cd89ae3696c7d89464f52060d0855ab15
║  e10fdc0529320682452bf585fe974a9ceda74dbbb465af73c8c656b90cb45194940b9ff46f532e2d386104071ca276fd2ab044979b8b535db0a0b675e70c6144
║  592cdfb37a95b8c414785c85146297188957600bdbee08a0f23b5ccc39abd243797b9c7d861688f50d23689dc5fe1e2ecdd9c13164efedf66a6bb854e0c5525b
║  1509936093a034e9abdd91906214e9046219ac82c18da19f3aa111b495c62b0af91fad60d9bf82f3284d0dae7f4571175956cb0741079d14b7f903b6ac638371
║  dc599e5f441717e0873614204438691c487cafc475e5ea4d7b538d415470d71bd34130fc1131628297b6738724067c24d4b2aa2146e76be6b1aa8ffdd3f99c77
║  f6887cf0882eb2a8a6b96bbaf363089df5ea2b91f4f1b8bf8b0a5bde953f311e2e6e81fa357d38110c41cefca3f2c0d2012be13fe1cf887d346326aa5a2eb952
║  b0a1a2afb3edbfae9dbcdd403b485bfe1664f1aef30c57b3537867d628c207c5cd633363d696f0c6ce739c14396d3d5e73c8408f6134b2c9601f19f5487560fe
║  df1f907768fb25f5255d905124596f7b3e1718b6690094b8eb32986204ba8cceeffce74ab9c8b0eed3b03d7a72aa7a93424ee98b733b1bdf61b9ccf34741ca00
║  ec811baa07725b6d2921f59481604e890ad3500242349c557cab253e72b7eb42649c222d21371d48d45456a150ad4820ecb2b47c2353118a46154d3df2e9e85b
║  4fd725204aeb9b0a2c3a9e9684d87e7ff2db1293c586d6f690e2f72578d89614eaeaaef57b5e5c4733ce694946ceece21f8120a8700606f6930707bb08de5adf
║  e44098e41d466466e3cc9a5de05e8a4d63991b8d5c9e97b4e985f20773ab95d3eeb6f6871456433b06ca87d8fdb6a406e608a6743156834e21631ecb106af405
║  dc1b80905c94075cfc747182844fc3f5383eae0cfd3385bdd3d9594036d3a0786d0d32d480c1956a9e3439669d9e1c39607c87b784b010e68c378ef830514558
║  94e0e64a0c384f933f38810d8d52130fba2eb3c2ffe9a1b96beb74a8ea6d057edc844045724d8d129da8c25be2b932d80e2e797db2d3d5d840f36b77df868818
║  6176f89044ce24a9f4ecb41f07aafd929d6e24f153f0a968564bc661340ec01d2fd78485159fbc5b676da1ac13cb4869cfed3ce6ce0f3463d43f7d2ee325a580
║  75bab3b085ba89eb6be1dccdd6ff18ebdc5d6b5ca426a803b7189dc7452c6af51662a6b756ef26a4213ebfd49bce9856e5d18301bae58cad1c7e381ea9e9e44c
║  daf4d90be1c0d00a2488088ab7495c853aa66ee79519e981a7777a0a3b21569b94713e7b6e58816537137f094ac89ac52380c76815a046e38ef3ab9987b4e3d4
║  1e82b8e55ac226b1cbd89b342eb6e63de86d7feca16db5f34505272a9db2eda2e17e51219822c90cffd88b7bc2650d6282d22e3f5581bea2515a68d546e8db42
║  9166a583d99596c3e6f18df36d54738288c924be055e16ad7ff535343548c58bbdbf355b267d140b5a62aa59c434594994a97b517a7989eaf17896132eb7809a
║  1a3fe3548ad05672bad056afc1e26902de297bacedd05607310230c4d077d1a14bded5acd1580650fe2df63c8a75bc75dac31a7d040772ef21a324f4d1d840e0
║  a181303ea8a5652aa2356c1abf03f3f83264da4040cb32214f1ece0b8cacad1606000738cbce62c223e67197a2c5f32a0bcdc4d0372f99abc9376472b14a8c51
║  63b523606e76f24e7b595ec63b21ebc08e02d45fe44487d776f65bd91db6ceaa6b304b9ec5f6bb737c99cd7292a682e34fbbb67890591d243682baa6fe043a6d
║  fa308546089066f77e86fcf1f1d4a6fd89dbc2aa45c01ff3202c5e3a8a73d8b9f7a127f2e3f637927fd6004e9d1a8d4cfff0c992cc98b6ca5a954aa97fd14589
║  591397acbdb85caf1bc2b2491b6525676dec47efc741957ee61a74fa0cb1e8b71f36fd142b171243e6cee0b1ef3f4983446fd072ede1bde6c2947f399f78e08e
║  cf5a0ecd2288aefb8a942f5c30d4abf7075f817c113ba99124b7f094f23772b1ba46d7a7999c0879a8ae2713425de3a9529b23c3e8ff7afd21dbdac9d8109e91
║  fc1459f19552a7dae7ebfe25d4f99c72cfeaaeffc5b6507f693dcb09d93417bfad8af63405cbedfb941c631d9031749d0993d6e5544c35b1a423133d62b69bc6
║  1dbbecf53657bf6b6967e568999384473d8a3bf98b6ac0e794e0b1366934d5450393adf6b2388d05a6a64e82f5f65db46549f8f0f9887ac63e61ba88dc5b7275
║  6f032716e8a435fce88e6036a2f0bc98f557e36358219ec56ff9a5b749933dfbf865d7d5c15ec2784e4fa154227c06341c9ff1ff5a39e07369ad63badb0e83ad
║  b129ed2d0d17502fc25d88e69c72b50151c8eddc14556f4a8c210ecd0b11e522cf705746b44107bd7f2e1f45a1f815296ac0e65825c4c82a20aafcd76ee6ee04
║  8771cf695dc34c58ff9f7fa7ac5e76ae2a70fefcad97c67c15b7400a0dd27f4167b0fb311e82ba67f3bba8afb4bbe7b8ff4b4b4396aae4d1a7442813a739e29c
║  78140193f105c0cab3d8728f76736a9df77cd8f4fb86dc53d17e732bd42342f879c68cf349474fbfde21491f226af7d5ecf821bcf860a67f45354d206d3cb28d
║  4f3f75b4ec7e03bb78c2cf63553673fdf97d3f1fc41cc8915d45b6798765f861704ed8cc7176d94ef5693ff3d266271fe1b3f25838842167b1c683470153bc08
║  5479412d97bb0cb6e61d6d000c3dee4bd194d03003070e31de3ea9efb8c6abf42f50b96bbec299f18a7917349c861dd4bdf64ba117dee416774ae2ce1aa89ca8
║  18e5543a8a6de01b1f76655d19e2b3f1ee5b6f449089e84a4326f75c3ae7588a43be66535e7d67037fe0b3580f688c8ae6ad09a55668bb38752c163a9230bbcf
║  f651c50f82fae5f61f22a1e4116eee031943e46ec61ec69b3f5878066b4994ce2191b5b0dd889980a5701b1b348f54950693159f728a2fdc4e73bb9f8141d4c3
║  82c9ed522342dd804b597bab154fd1455988ebf44deb2bf9f2b2f8bdc01fc4410bec18d1da49ca5eb596cb808acf751acfd072ae281c344879878b46c04010f9
║  4f529f45a0172027be0dd1954d2c5e99fa88d2d9ed0d777be3a00bfe9320796c6eb96252dd772085c0ad4036331037605f807d451053765fc86187c00a0567b4
║  4a9550fa470923faa483920c868f50d0a3e8d1add0bc47a0ca9ed5b0127bb1a0ed9b6fd00d99a59be471fb34accffc5f05150629ea2b90de91220381bd7165a6
║  b039eb81bc65208322e48f5b469fb3d75439ee105ce66fe3f86483a3b79c4ef1b425e3962d35796d316f74fbed922b5db184a7e0bbf2aadd8c9af519e6c95e3e
║  da95b4556d5c41facc992209fdfe82af1e2656a373df7a4516ecd15a05c93cde7d8bc393882c000986b9f7367725083606b9fee533347ac66cc2285809baeac5
║  db8004e8f8946fa6206b6469f7f1b6174bdc26f1d0f2813a652de522db55a1b22efce51ef1778a747a8192ce0a8f25182763af6abbb92593d68dee108a3d3306
║  58c2abc39058891fed55a965fbb33ab04a8c52f8730384afab12ce16f4e7b3a84fd7eb212bc58be54ca3a7ed6aeb6477ee9f724581b9e294f4b75222de9aed97
║  c4c78190139414cb4da4fde9c656f2f0d7d91de83ed6dc94500f7726dbc6f8de4481bac53290e0d4435f2abd9e6dfc7b733a123cc222ad15c149e3c6b5f2469f
║  ce768f73bd337f0294c7b4fc8a769a28b279f5a02023e5ea1b08ccad623ebeeb0035242289088fd68f1d7b3a1831aca9ba0a675b2356d217509b07a87f35edce
║  fd7b2664d30c13909199b9523190e406e0f96532a8008f8d314cf405617f23911408bf5fd3ab26b4372292c39df37ea1e399327da15d7c84623933cc7a7d42c8
║  363e1a81ed1ca2538e53d9cbdbdfede2c73ebeb2ded6a15101a774ad7ed7ee780c71113119e3240e05e2f4391f10e5d722a80de0c48e688bc98724fb3b7b0470
║  816ddc4d79710bb0d8761f49519f16aff6ff176cf85fc83655fe9bc913e303e17c939673a1c0a1130044f4ceb1274661df29d7b1f2b6cdd0b212882d4816f1db
║  225080b8badeeafa0b1015284d6577879194c8e4f30d3da2baca0938556fabcbe2203c577582abcfe0101e60899ca4cd2746f900173e5661687d82afd5000000
║  000000000000000000000008151a212930333d
╚═══ 1 ═══╝
*/
