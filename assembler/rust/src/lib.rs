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
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  98578d4c15fc4b6c573a06394065fcd95bf7e0cfe96b32e85798f31ef074f156c8d723abb2bd8ba2c6ddd5688bf2957103d11d81ee3c890086f2b9125ce4a703
║
║  533ccf136dd7473b8a32905addbcf02059577711eb36238d33602ad090e39c9e7066b0b98344fc6d0491feb18fa403f1c063928f0302b8ea94d00fc8595aa60c
║  f3cdd4dfc8a464939e5f9f033cf1f1d1dba76eaede2f4b4ae2c1593dbef955e0933123e99a557a9cd04cb1fc2b3fa044f379ddcdc088f8b8941bcdfe9b4e30c7
║  0170e7e801897734a73a3388bec60aefca19775301902a8dba2992d1099b6b08fd93ddda7e48a329400e001229f011b71693b791bdeef81ae68bf4d0f1be1556
║  e782b459cf82155fe36883f36f233c57af77e991db1af3e752e8b992a51a52f37b533d59d0b5861d7f0c5a650690969dc203680046685715a497ddbaa10fed14
║  c2bb3d74f1bdec844823faaab11e631af421ac4c88222387aa04cb572b6c5139e24ed462875f555a702b56ddf6b572d4d662c89d222f331895a2e8fc1164eae7
║  9aaa274479edeaf1dd5973ab7f3ba211d09dcf1c140519e3712b961f0d13e33bc203c6bd95a8863fa17c8d821a41b0d8338d0ff2210cfc79c4a8060e14581f90
║  08892cc858f68b0f048c5866dddb2341df23ed987126a26f993c841a0abd9290c00bb7931b830758b8914fb1aeea5daea051fa6e075a7ec9516c39d1331eedc4
║  385190980c752da8cd83c33bbcb258b753b8f02d7ceda17632199459eca8538e4873b887ca27fb3956a17b87cab59340e7ce41b5cb748358d73f2ecbb348ce5d
║  1ae12d9d7b2a114219225b6220907002d371034d2780f4dbadd35939ec10523df11a09e98295d2aebc5b46d6831645b17114a3f810f8a8695bb144d0381a844a
║  d570c9488611d6b84af998abf9be442b1ca2c4d00f99eddbf68bd3fb53adf10d8f16917a7e52bca1c16ab75a31a01c419bac9aa88326e1842449c1fce150ab07
║  2594211b3b38d39ce0719ef19beb2aa221a4c4a589f7ca628d1c5dc3bee05087279554447a129e24c5ecc1018d15441597497b096ed77eeb44a5fe04dacd0b42
║  a885691250d2b1020b9f25f380e1fba73579ae50d530d6e6d9d1210a121b0de45c6fc17256e2b2e231b84602a7824a0f92727d7efeac85d6abc69ba40f10d3e1
║  69e382dc84e8e410c3ae67c81cc78429a89e23e17f74b01ccbc39af5631b0a48dcdf7b459984775c662ed6640b8d20405cc12a45d5564ea51990706be7db9067
║  169e80df11c7a591dfe9c9bfc826738e8134cf7398ca341fb3fc3c97236ca5440bce10e3b96e4d206281deaff7c4f407dcde14dca3b591343ea98e46aa8ef91d
║  9d478bf49ee919c4180cec72d3ad7c81f5c3ba1b39bce22da8eee0b2ae872406d6a2c22582ba4aa868b0c62012d5467feb36b48d34c3bb491103e6e8a54b3759
║  f0a6a712c7c8a1e8349164ffa8517d1c102a8d30368bb4af030fa436310c16ff3c66e1ff736c2d518c8816ce1b69adabd8da778cbc4f5726af4659d3f62c61e9
║  2bd4f1f63c80f89d614439a5ce6801abadbdcea72919962d147266f82fa6f10713beb52eecce6fb66b97ff91157f78339513d5b46159b8371f7a2e146330fb92
║  8045dec285fe09a7a692d21e1b3a46e6178e8f38f0670df172289f8be509710cc76a0798adc4f4f6da9c54599a1384bfb9f5579b91903a65b413033079cb259f
║  4c8e5505261a7a26e87dd4b3008b9e366d1ba39c14acd5330897ba9c213001aaf95027714da68d0836d5dc1f52078051dd4c3664ef63c4ac37f194bb07881e56
║  8efb33e7cf4e65cc0ceec3b3092488d130bb52acc95b5156d80ae4cd783c40a53843797995b804d140bbf5e706011dbe54bf579cf3e5e287a9722cfc7af2a99a
║  426b53e7aca87c24bd78e0e57cde090a06387be02f1e981c9cf92e92e032df88960ce3eed2599d30ccea8b5f729641b3d2919b4a1cc9c8d481357f8ed33e0b16
║  4de91a8843c3380a367100badc21d828e02ed38abe9756ae29a303033b32656c13f9fd546c795fa650b858bf24b7ac98a6505e2821c6b1a72b8c0b044b117218
║  349f519af1c5c941bd40c871e79760180bd73d67e651be52736abb2acaeba7e3630a725aca04f404c8fe864c17712f2d23306d6b9b7a7b05c18237710f69269d
║  c60690716dc76bb514b08626969e7f5c80b0a18a22bff98256ca68c46a8b0e6c9cf59df0ae01348e0cbafbb5196f430f301b2a249d4a841198a34e5baef55546
║  b1efa11fe4613b8678392f5e341c3458c14b224f8666ed32a375eeb69e3214ae4794fb97dd1343293b09a0379c511f126c655a1cfaf5da0e74764e1cf1b4403a
║  7f10078af6b61ce1576122eb48c12b16e63b15b9e5c008ae4cb1dd663a5d0e2ce9cfadf1e9f42cb7b4137e8217e0088ddd9bc8ab95ecc3c99474d4a60967d87b
║  d2d5493b9b8ab6a8b36999fa02590b5a8a04d4c24ee7b3a139b2d388d4d41350563d34e3a5cadfdd4871b72215a7d602cf6251270624b57f2a039d00a974d4e4
║  0e9edb5781dc06143fa5b0b9584fb536f5dfa18385d20de23540f8cb48bfce638b8f81f3def4a716679beca2e4a3b3b5a53fcae4c4589b96df10cbdca4f24996
║  7a7d9f0c711ed3128c1dd214c07a01d9b02b032b4191d3676ad1df81643ec09b8a9eb54dc5312e658684a26ac6d6c7e62ba7851a8f45a372bdc758c6a8d5b6cc
║  3546d4046894c880dbec3e750c8de51b462e89fb2027e1d5875f47f46600f81b014475091a4a31caf430bf038719dffc8cd988cdf86e3049ee72f49baee1bd51
║  edf919a978a1eaecce5d0984ca33500d6f91fd313a0e657b86fba59cb5eb448a458b92a3ac419edd1bbf759657e7b40a7abc0bd9482a33ed422f1833aab3c984
║  a21b6a1d5618a5ec58b71665cdcd9c2faee3638779459be6bdbb72ea0e03361a3a7140090641f3977fbf427678f45732aa08a15c8651c2285d0950a3691ef489
║  3b7f5771bf4498e0c475abdd844b941fb250d60066ea106ed9cf59a148508e9ed1d2c39738c46dc41e1a761d0cd36bb98602e62af7de85f2564eabda0d87941f
║  58e27cf83d199baf3a1006c7f3cc39bfa0ab1e2fee8785669e6f6524ce8895f464957cf987a3c91db83975177b3d6729dbaa2c20c2832819767a1d6c8985edf5
║  d5c8e371bbdc7f78877a4d24c0995348ad1a9f9941949584cd46d49b0d59c91a2ec885cb8cca7f3a065ed56bf8e64fe097dcbe19bd2d9c80f30d0ce0e2e5547b
║  33172b67553144d5294e37deafe8e700e9f3e22e81c7afee32a90b92ecc5928b2c5fd0a97ca7914ab6c138063a56f6e9638bb6d92e3bb96f9882def51d186317
║  4bf4d1fa2778931cbe104d49300da025a0b62eb8b5d2606fd8622e88637fd503e6303c30fd2580e8cabd66aaab8a961b5364070f1b2efc17a7440499de0ea2e6
║  8965ca0a36383608883af90aab32d1864aeb76a621c4caa4974e54fef214ce46312a264889db852c404da8ca2e83e61a769457885fc121b67de17adf391a8ceb
║  0453fb6a9a5e1e5f8ae82bbf49d7c12ffaa75ad50d7ce8a4de5ad1da594745b06a5e1e5bdb531605adc8b8ae6b314dd37ce92c1a90fd86ce78cb716894c2ac28
║  b674af25d819d3d1b7372728e9105ce46cf3db9e2be6851f0328e288854acc551048a751b8bdb7b8739c9de21e79662b616da014f7de52770b24dd2eb61790d0
║  cfddcc3e68fa2f77c57cb1e4e41ebaf1d72248b7bb48b91446e78a9d62404d0eee179fd6a02788c1adc8ce6ccf24882f14e7ad020c32ae98be1634ca1f4424eb
║  00b419f7a18799a568b2c2af835451c26268018ed07185e878ceb86b014dfd3ef074178f0616e69d841604b423cedc81a23a5d85fd00276da1976f2aceb17f78
║  4972bb4148bd3f951fd30b51205001d71a1918ba79d09400c251e807e942d0e37a9e11522ab910b56e66237f21e016e0a123eeff3ce8ab6d4919093b19a37194
║  3dfd2f3efe4ac907f4ae0818f5864d466f072ccd14e0cee1524d5ed50387772440a488f26ead4dbac25914bad9b432ede8fc5da81834552b96c248227e4db819
║  700c6d0b0f038315b18eb21b08462b14743ceef634c1d4f48d887bf82868d78b539a380d96a588d4c69512aaa54ad04f9c5943d4228e0aa3f11165298f7ac343
║  d5794c65f87e20cb3b94d844c5f31a913ebadf505b38eebef923699fb27bafc8d1d0257feeac20098e2aeda8c52ce88c44d00f2efa67c3bd4a76b828ab5edd17
║  e62689b3b8426a625ddb64f97d9ca4ff7c36749262b182be05610cbcb2d963cabe3e8310d7548d86a7a4f30303eb45b2cb0686f4f6f0e55b3e217aecd578b4e6
║  4415daca7cc51d2840e90a26d0f8a77b0490c4b17b6e707f584e6ccb281d83e37f4947f9fcbbe5b4e6af1e344e00768044bd048b168445daf45829f46c39b32d
║  2779c26e546f072348b0596c526cd86508e858d03c76b60562d626b72f912d6db4272cd859111e049967386bcaae5696506c4c6bc4454ff99b49359d08499189
║  4aefd341697519e3947d1ec4d1041a22d82236ec513517241f3bb630882fa5d36910218242b8416230a6e17158ed91514d020b4f0b0c2d2bba61e16a2b262927
║  34bd8f732d703c6985355c22002ee5e4130b5946ab9a0db4a2ad486f5b59a177e8e3330cabda7da5cfbac0c6e06ef7716601520d759dcc7f2562885ef8ccc126
║  61c1b704ffb836bbdb06bce8b1b8d6bece412bf3cf2e13ed519d73d4216b8fa271bf2ef9fc693ce4f4ee4fdd01247d34c0d8a12526ba2fa1666bd804206bee9e
║  78e6424b80f4aa05e37e57f2d6911b023c83773051fb3922e151aff589e67c8a990cf322d1a2dd3dfee6be0e591105d490ea142e6075bdf4e29f8b9347246ee9
║  ef3ae84550d9ddf9027221241ed57d16cccc89d59a41b71effcb34c9f7388fb79cc80d35e014d1f72d221ec9500e0eb4c4eef6a0e37cc9e71d9085393d0f778b
║  6ba6d1356129319ddcaddb38a3acbfc3aaed8c7f689c3b57c090330659d7016001ef3d181dc4eb700a9fd6360b659cc81df8bde0bb9d4c5becead56ee0440774
║  16081feb6ec7c0de348af820e348def848657a24452156701014d1434150594604cb527fd8d9676a6fad9a92cc06d3851b18959cd2c369f903def0eb68a068c2
║  c7c0378e48f3689cd803e5bd8f0db6e6bda659d8d7141039e58a57505972cf042c128ecfcebaa5f7a1040bf95f3808788ca18ae40b608037886fcfccdb9dd39c
║  999b7a59605f303e7204e1c9ace84db7ed1bfe8e9e51c64a6de7592828cab38817fa4dee317d385837137e60e0400dcfa20fc7f78576c3a6063dce99ec04d84c
║  a009f5fcfc03a9c367a44d91ccd5f5697a653f31585a092d00155d8188e2f2b7fbfaa9cc4d66a977097093954f92754b9d2166c9722c586115da846ee9467937
║  e238dcc9be4989cd1146a6bc3977b3b753fee2963b5eed09034251a0e07fc2920cfe9c77c3a4f81f86a8c249661509a92242d26dd8fb7ae651ede4e9a4016f0e
║  485ef17480adb385c124ef47ec95a957a61ec52aa119e11525716df4ed3ce941b64cff5dca4a2cb937ec12538ef6ceb38f08966232b05e27e59f3f8074b46af1
║  678b6009c8e0b65227cd8df0e1e0905cb60239b15997c841c83dab4eb374513e4943d7dbb259438962a18f2b039fdbfc70374fdca68ef9f8ebe67a6002bed440
║  60cdd3b1e7a46b053b54c8b21347cd4becd7eb9ffae9652b9873813694322f40b6da0d2a76eaf3521bf71d84434d4ffb27eda8ddd60ac2475ab502194abaf59c
║  08c13407b845c2f1d151d3d0fbccc233bc7e2a11b4f64b80a1e9f43cb43d078ac89a03f0182c93f427cfe764474f01cf0e1f0bff0e78dda81d304aff7140fd44
║  3a32d9d807a65aef709b1a14f42d1179c6018ae7175f6078b82822e9bb80b8ad8e3b9a8301b091a473bfbd471b1a868c9c8d48569f092c0169128cacda0e2fd0
║  f25af78b942d4b7b69d005b4e80b8f129cbf4b071beffe9df72253d537cc85b697c55d10cb009c1325d97bd95bf3a113e12ba78f90c0089d709753d50b30a0f2
║  2e0c250b6c231b5b8a8f040f5f77c334d56d7108c295819f6a4561d8b684c009ac40daa907998d92b3c39e00c4dd78e51d911fa307d3cddb495e461d67310ae2
║  f3d95bcfe5f72773655f356b821bec207398e09ebedad1166a0d1673fc1528233333c0e512add39e2adb67a70aa66f3796cf8ebf82108cba04f77b4d4e9ec1dd
║  226b7a4db407fdfaaa7a8adee77c5183de052516fe6ab1d650da449d4a919e4c6494f11bfdf2303ee88bafc12c8ab8c601822de890e0d4c8d12660015d2248e0
║  f2d0494db0b89e759bff69c284c7ae75a0fd43a5913216ebaf2a558edb5d4b51a7469dea8debb6c8a8a7cfadf79a2d5b2d13d140a4a6246c3b6e08b9236beb4d
║  3f9913a4f27d6e3f292c7021d38b255803d8fa8e66729ef5b7a5792312f21dbea73ed9dc7a4ec175e8ad7efbe3b1119abf60b3260106e470837340427d382ded
║  001a8c76df3e48548ac8e4eaf300355ebb276b88a5bad2d7f1c9d80294a1a8b3d1e1f30000000000000000000000000000000000000000000000000000000000
║  00000000000000000000000305070d11191b23
╚═══ 1 ═══╝
*/
