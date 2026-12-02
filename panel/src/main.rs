//! TAMGARUN panel — one static AArch64 ELF with its own framebuffer UI.
//! TAMGARUN = the owner's src/primitives.uagl + the UAGL ML-KEM-1024 port src/mlkem1024.uagl; nothing else is linked.
//!   tamgarun-panel                 interactive panel on fb0 (own VT, evdev; --exclusive pauses other fb0 holders)
//!   tamgarun-panel --selftest [--cpu N|a53|a73|all] [--out DIR]   headless: run the KAT bundle, print + store receipts
//!   tamgarun-panel --preview FILE.ppm   (host build only) layout preview, clearly labelled, no execution
mod sha256;
#[cfg(not(no_uagl))] mod ffi;
#[cfg(not(no_uagl))] mod kat;
mod ui;

use std::fs;
#[cfg(not(no_uagl))] use std::sync::{Arc, Mutex};

pub const SLOT_NOTE: &str = match option_env!("TMGR_MLKEM_SLOT") { Some(s) => s, None => "ML-KEM-1024: UAGL port (src/mlkem1024.uagl)" }; // TMGR_MLKEM_SLOT: set by build.rs (aarch64)

#[derive(Clone, Default)]
pub struct Device { pub model: String, pub kernel: String, pub cpus: Vec<fbui::sys::Cpu>, pub exe_sha: String, pub silicon: bool }

pub fn probe() -> Device {
    let model = fs::read("/proc/device-tree/model").map(|b| String::from_utf8_lossy(&b).trim_end_matches('\0').to_string()).unwrap_or_default();
    let exe_sha = fs::read("/proc/self/exe").map(|b| sha256::hex(&sha256::sha256(&b))).unwrap_or_default();
    let cpus = fbui::sys::cpus();
    // "silicon" only on the reference device with the expected core types read from MIDR_EL1 (not assumed).
    let silicon = cfg!(target_arch = "aarch64") && model.starts_with("Samsung Galaxy A8 (2018)")
        && cpus.iter().any(|c| c.part == "Cortex-A53") && cpus.iter().any(|c| c.part == "Cortex-A73");
    Device { model, kernel: fbui::sys::uname(), cpus, exe_sha, silicon }
}

/// CPU selection by spec: number, "a53", "a73", or "all" (= first online CPU of each distinct core type).
pub fn select(dev: &Device, spec: &str) -> Vec<usize> {
    let on: Vec<&fbui::sys::Cpu> = dev.cpus.iter().filter(|c| c.online).collect();
    match spec {
        "a53" | "a73" => on.iter().find(|c| c.part.eq_ignore_ascii_case(&format!("Cortex-{}", spec.to_uppercase()))).map(|c| vec![c.index]).unwrap_or_default(),
        "all" => { let mut seen = vec![]; let mut v = vec![];
                   for c in on { if !seen.contains(&c.midr) { seen.push(c.midr); v.push(c.index) } } v }
        n => n.parse().ok().filter(|&i: &usize| on.iter().any(|c| c.index == i)).map(|i| vec![i]).unwrap_or_default(),
    }
}

#[derive(Clone, Default)]
pub struct RunResult { pub cpu: usize, pub cpu_end: i32, pub midr: u64, pub part: &'static str, pub start: String,
                       pub seconds: f64, pub groups: Vec<(String, u32, u32)>, pub failures: Vec<String>, pub total: u32,
                       pub bundle_ok: bool, pub receipt_path: String, pub receipt_sha: String }

pub fn receipt_json(d: &Device, r: &RunResult) -> String {
    let esc = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
    let (pass, fail): (u32, u32) = r.groups.iter().fold((0, 0), |a, g| (a.0 + g.1, a.1 + g.2));
    let groups = r.groups.iter().map(|(n, p, f)| format!("{{\"name\":\"{}\",\"pass\":{p},\"fail\":{f}}}", esc(n))).collect::<Vec<_>>().join(",");
    let fails = r.failures.iter().map(|f| format!("\"{}\"", esc(f))).collect::<Vec<_>>().join(",");
    format!(concat!("{{\"schema\":\"tamgarun.silicon-receipt/2\",\"env\":\"{}\",\"device_model\":\"{}\",\"kernel\":\"{}\",",
        "\"cpu\":{{\"index\":{},\"index_at_end\":{},\"midr_el1\":\"0x{:08x}\",\"part\":\"{}\"}},",
        "\"started_utc\":\"{}\",\"seconds\":{:.3},\"panel_elf_sha256\":\"{}\",\"uagl_objects_sha256\":\"{}\",\"uagl_sources_sha256\":\"{}\",",
        "\"kat_bundle_sha256\":\"{}\",\"kat_bundle_integrity\":{},\"mlkem\":\"{}\",\"sha256_impl\":\"UAGL sha256 (primitives.uagl)\",",
        "\"totals\":{{\"lines\":{},\"pass\":{},\"fail\":{}}},\"groups\":[{}],\"failures\":[{}],",
        "\"constant_time\":\"no claim (EEC-CT is the only CT witness)\",\"signature\":\"none (signer pending owner decision)\"}}"),
        if d.silicon { "silicon" } else { "unverified" }, esc(&d.model), esc(&d.kernel), r.cpu, r.cpu_end, r.midr, r.part,
        r.start, r.seconds, d.exe_sha, option_env!("TMGR_OBJ_SHA256").unwrap_or("host-build"), option_env!("TMGR_SOURCES").unwrap_or("host-build"),
        kat_sha(), r.bundle_ok, SLOT_NOTE, r.total, pass, fail, groups, fails)
}
#[cfg(not(no_uagl))] pub fn kat_sha() -> &'static str { kat::BUNDLE_SHA256.split_whitespace().next().unwrap_or("") }
#[cfg(no_uagl)] pub fn kat_sha() -> &'static str { "preview" }

pub struct Shared { pub dev: Device, pub running: bool, pub progress: (u32, u32, String), pub results: Vec<RunResult>,
                    pub log: Vec<String>, pub demo: Vec<String> }

/// Run the KAT bundle pinned to `cpu` (on the calling thread) and store a receipt under `out`.
#[cfg(not(no_uagl))]
pub fn run_on(dev: &Device, cpu: usize, out: &str, sh: Option<&Arc<Mutex<Shared>>>) -> RunResult {
    let pin = fbui::sys::pin(cpu);
    let c = dev.cpus.iter().find(|c| c.index == cpu).cloned();
    let t0 = fbui::sys::now_ns(libc::CLOCK_MONOTONIC);
    let start = fbui::sys::utc_iso();
    let rep = kat::run_all(|d, t, g| if let Some(s) = sh { if d % 4 == 0 || d == t { s.lock().unwrap().progress = (d, t, format!("cpu{cpu} {g}")) } });
    let mut r = RunResult { cpu, cpu_end: fbui::sys::current_cpu(), midr: c.as_ref().map_or(0, |c| c.midr), part: c.as_ref().map_or("unknown", |c| c.part),
        start, seconds: (fbui::sys::now_ns(libc::CLOCK_MONOTONIC) - t0) as f64 / 1e9,
        groups: rep.groups.iter().map(|g| (g.name.to_string(), g.pass, g.fail)).collect(), failures: rep.failures, total: rep.total,
        bundle_ok: rep.bundle_ok, ..Default::default() };
    if let Err(e) = pin { r.failures.insert(0, format!("affinity to cpu{cpu} failed: {e}")) }
    let j = receipt_json(dev, &r);
    r.receipt_sha = sha256::hex(&sha256::sha256(j.as_bytes()));
    let _ = fs::create_dir_all(out);
    let path = format!("{out}/{}-cpu{cpu}-{}.json", r.start.replace(':', ""), &r.receipt_sha[..12]);
    r.receipt_path = if fs::write(&path, &j).is_ok() { path } else { format!("(not stored: {out} not writable)") };
    r
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let arg = |k: &str| a.iter().position(|x| x == k).and_then(|i| a.get(i + 1)).cloned();
    #[cfg_attr(no_uagl, allow(unused_variables))]
    let out = arg("--out").unwrap_or_else(|| "/var/lib/tamgarun/receipts".into());
    if let Some(p) = arg("--preview") { return ui::preview(&p) }
    #[cfg(not(no_uagl))]
    if a.iter().any(|x| x == "--selftest") {
        let dev = probe();
        let cpus = select(&dev, &arg("--cpu").unwrap_or_else(|| "all".into()));
        if cpus.is_empty() { eprintln!("no matching online CPU"); std::process::exit(2) }
        let mut bad = false;
        for c in cpus {
            let r = run_on(&dev, c, &out, None);
            let j = receipt_json(&dev, &r);
            println!("{j}");
            eprintln!("cpu{} {}: {} lines, {} failures, {:.1}s, receipt {} (sha256 {})", r.cpu, r.part, r.total,
                      r.groups.iter().map(|g| g.2).sum::<u32>(), r.seconds, r.receipt_path, r.receipt_sha);
            bad |= r.groups.iter().any(|g| g.2 > 0) || !r.bundle_ok;
        }
        std::process::exit(if bad { 1 } else { 0 });
    }
    #[cfg(not(no_uagl))]
    { if let Err(e) = ui::run(a.iter().any(|x| x == "--exclusive"), out) { eprintln!("panel: {e}"); std::process::exit(1) } }
    #[cfg(no_uagl)]
    { eprintln!("host build: only --preview is available (no UAGL machine code linked)"); std::process::exit(2) }
}
