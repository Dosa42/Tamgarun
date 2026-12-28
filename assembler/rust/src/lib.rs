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
