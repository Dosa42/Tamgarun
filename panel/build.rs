// Links the TAMGARUN UAGL machine code into the panel: build/tamgarun/fs/build_all.o, produced by runtime/build_fs.sh with
// the owner's assembler from src/primitives.uagl + src/mlkem1024.uagl (in that order). Nothing else is linked: no shim,
// no mlkem-native, no C or Rust crypto (owner decision 2026-12-02 19:37 UTC).
use std::{env, path::PathBuf, process::Command};
fn sha(p: &std::path::Path) -> String {
    let o = Command::new("sha256sum").arg(p).output().expect("sha256sum");
    let h = String::from_utf8_lossy(&o.stdout).split_whitespace().next().unwrap_or("").to_string();
    assert!(o.status.success() && h.len() == 64, "{} missing", p.display());
    h
}
fn main() {
    let root = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap()).join("..");
    let obj = root.join("build/tamgarun/fs/build_all.o");
    println!("cargo:rerun-if-changed={}", obj.display());
    println!("cargo:rerun-if-changed=kat/tamgarun.kat");
    println!("cargo:rustc-check-cfg=cfg(no_uagl)");
    if env::var("CARGO_CFG_TARGET_ARCH").unwrap() != "aarch64" {
        println!("cargo:rustc-cfg=no_uagl"); // host build: UI layout preview only, no UAGL code
        return;
    }
    let (p, m) = (root.join("src/primitives.uagl"), root.join("src/mlkem1024.uagl"));
    for f in [&p, &m] { println!("cargo:rerun-if-changed={}", f.display()) }
    println!("cargo:rustc-env=TMGR_SOURCES=primitives.uagl {} + mlkem1024.uagl {}", sha(&p), sha(&m));
    println!("cargo:rustc-env=TMGR_MLKEM_SLOT=ML-KEM-1024: UAGL port (src/mlkem1024.uagl sha256 {}) inside build_all.o", &sha(&m)[..16]);
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let lib = out.join("libtamgarun_uagl.a");
    let _ = std::fs::remove_file(&lib);
    let st = Command::new("aarch64-linux-gnu-ar").arg("crs").arg(&lib).arg(&obj).status().expect("aarch64-linux-gnu-ar");
    assert!(st.success(), "ar failed (run runtime/build_fs.sh first)");
    println!("cargo:rustc-env=TMGR_OBJ_SHA256=build_all.o={}", sha(&obj));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=tamgarun_uagl");
}
