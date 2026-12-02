use crate::*;
use fbui::canvas::{draw_button, Button, Rect};
use fbui::{Canvas, Theme};
#[cfg(not(no_uagl))] use fbui::Event;

const T: Theme = Theme::DARK;
const LABELS: [&str; 6] = ["Self-test A53", "Self-test A73", "Self-test all cores", "Primitives demo", "Clear", "Exit"];

fn buttons(w: i32) -> Vec<Button> {
    let (bw, bh, gap, top) = ((w - 3 * 30) / 2, 104, 24, 760);
    LABELS.iter().enumerate().map(|(i, l)| Button { label: l.to_string(), enabled: true,
        rect: Rect { x: 30 + (i as i32 % 2) * (bw + 30), y: top + (i as i32 / 2) * (bh + gap), w: bw, h: bh } }).collect()
}

pub fn draw(cv: &mut Canvas, s: &Shared, focus: usize, facts: &str, preview: bool) {
    let w = cv.w as i32; let gh = cv.glyph_h(1);
    cv.clear(T.bg);
    cv.fill(Rect { x: 0, y: 0, w, h: 210 }, T.panel);
    cv.text(30, 24, "TAMGARUN", 3, T.text);
    cv.text(30, 24 + cv.glyph_h(3) + 6, "owner UAGL primitives + UAGL ML-KEM-1024", 1, T.accent);
    cv.text(30, 24 + cv.glyph_h(3) + 6 + gh, "UAGL machine code · primitives.uagl + mlkem1024.uagl", 1, T.dim);
    if preview { cv.text(w - 30 - 16 * cv.glyph_w(1), 24, "LAYOUT PREVIEW", 1, T.warn); cv.text(w - 30 - 16 * cv.glyph_w(1), 24 + gh, "no execution", 1, T.warn); }
    let d = &s.dev;
    let mut y = 232;
    let env = if d.silicon { ("SILICON", T.ok) } else { ("UNVERIFIED DEVICE", T.warn) };
    cv.text(30, y, "Execution environment:", 1, T.dim); cv.text(30 + 23 * cv.glyph_w(1), y, env.0, 1, env.1); y += gh;
    let mut cores = vec![];
    for c in &d.cpus { if let Some((p, v)) = cores.last_mut().filter(|(p, _): &&mut (&str, Vec<usize>)| *p == c.part) { let _ = p; v.push(c.index) } else { cores.push((c.part, vec![c.index])) } }
    let cl = cores.iter().map(|(p, v)| format!("{p} cpu{}-{}", v[0], v[v.len() - 1])).collect::<Vec<_>>().join(" + ");
    for (k, v) in [("device", d.model.as_str()), ("kernel", d.kernel.as_str()), ("cores", cl.as_str()), ("io", facts)] {
        cv.text(30, y, k, 1, T.dim); y += gh * cv.wrap(30 + 8 * cv.glyph_w(1), y, w - 60 - 8 * cv.glyph_w(1), v, 1, T.text, 2) as i32;
    }
    let short = |h: &str| if h.len() > 16 { format!("{}..", &h[..16]) } else { h.to_string() };
    cv.text(30, y, &format!("panel ELF sha256 {}", short(&d.exe_sha)), 1, T.dim); y += gh;
    cv.text(30, y, &format!("KAT bundle sha256 {}", short(kat_sha())), 1, T.dim);
    for (i, b) in buttons(w).iter().enumerate() { draw_button(cv, &Button { enabled: !s.running || i == 5, ..Button { label: b.label.clone(), rect: b.rect, enabled: true } }, i == focus, &T) }
    let mut y = 1160;
    cv.fill(Rect { x: 30, y: y - 10, w: w - 60, h: 2 }, T.line);
    if s.running {
        let (dn, tt, g) = &s.progress;
        cv.text(30, y, &format!("running {g}"), 1, T.accent); y += gh + 8;
        cv.fill(Rect { x: 30, y, w: w - 60, h: 28 }, T.panel);
        if *tt > 0 { cv.fill(Rect { x: 30, y, w: (w - 60) * *dn as i32 / *tt as i32, h: 28 }, T.accent) }
        y += 44;
        cv.text(30, y, &format!("{dn} / {tt} vectors"), 1, T.text); y += gh + 12;
    }
    for r in s.results.iter().rev().take(2) {
        let fail: u32 = r.groups.iter().map(|g| g.2).sum(); let pass: u32 = r.groups.iter().map(|g| g.1).sum();
        let (st, col) = if fail == 0 && r.bundle_ok { ("PASS", T.ok) } else { ("FAIL", T.bad) };
        let x = cv.text(30, y, st, 2, col);
        cv.text(x + 20, y + 4, &format!("cpu{} {}  {pass}/{} in {:.1}s", r.cpu, r.part, pass + fail, r.seconds), 1, T.text);
        cv.text(x + 20, y + 4 + gh - 4, &format!("receipt {}", short(&r.receipt_sha)), 1, T.dim);
        y += cv.glyph_h(2) + 14;
        for (n, p, f) in &r.groups {
            if y > 1990 { break }
            let c = if *f == 0 { T.ok } else { T.bad };
            cv.fill(Rect { x: 30, y: y + 8, w: 14, h: 14 }, c);
            cv.text(56, y, &format!("{n:<34}{p:>5} pass {f:>3} fail"), 1, if *f == 0 { T.text } else { T.bad });
            y += gh;
        }
        for fl in r.failures.iter().take(3) { if y > 1990 { break } cv.text(56, y, fl, 1, T.bad); y += gh; }
        y += 10;
    }
    for l in s.demo.iter().chain(s.log.iter().rev().take(3)) { if y > 1990 { break } y += gh * cv.wrap(30, y, w - 60, l, 1, T.text, 3) as i32; }
    // boundaries, stated loudly and permanently
    cv.fill(Rect { x: 0, y: 2010, w, h: 210 }, T.panel);
    let mut y = 2022;
    for (l, c) in [("BOUNDARIES (next targets)", T.warn), (SLOT_NOTE, T.text),
                   ("Constant-time: no claim here. EEC-CT is the only CT witness.", T.text),
                   ("Receipts: SHA-256 identified, not yet signed.", T.text)] {
        y += gh * cv.wrap(30, y, w - 60, l, 1, c, 2) as i32;
    }
}

/// Primitives demo (demo, not a wire format): owner primitives only, fresh keys from getrandom.
/// X25519 key agreement -> HKDF-SHA-256 -> AES-256-GCM seal/open with tamper check -> Ed25519 sign/verify,
/// then ML-KEM-1024 encaps/decaps agreement and ML-DSA-87 sign/verify.
#[cfg(not(no_uagl))]
fn demo(cpu: Option<usize>) -> Vec<String> {
    use crate::ffi::*;
    let rnd = |n: usize| { let mut v = vec![0u8; n]; unsafe { libc::getrandom(v.as_mut_ptr().cast(), n, 0) }; v };
    if let Some(c) = cpu { let _ = fbui::sys::pin(c); }
    let ms = |t: u64| (fbui::sys::now_ns(libc::CLOCK_MONOTONIC) - t) as f64 / 1e6;
    let yes = |b: bool, y: &str, n: &str| if b { y.to_string() } else { n.to_string() };
    let msg = format!("TAMGARUN primitives demo {} cpu{}", fbui::sys::utc_iso(), fbui::sys::current_cpu()).into_bytes();
    let mut out = vec!["Primitives demo (demo, not a wire format; owner UAGL functions only; fresh keys from getrandom)".to_string()];
    unsafe {
        // X25519 key agreement
        let (a, bk) = (rnd(32), rnd(32)); let mut base = [0u8; 32]; base[0] = 9;
        let (mut pa, mut pb, mut ka, mut kb) = ([0u8; 32], [0u8; 32], [0u8; 32], [0u8; 32]);
        let t = fbui::sys::now_ns(libc::CLOCK_MONOTONIC);
        x25519(pa.as_mut_ptr(), a.as_ptr(), base.as_ptr()); x25519(pb.as_mut_ptr(), bk.as_ptr(), base.as_ptr());
        x25519(ka.as_mut_ptr(), a.as_ptr(), pb.as_ptr()); x25519(kb.as_mut_ptr(), bk.as_ptr(), pa.as_ptr());
        let tx = ms(t);
        // HKDF-SHA-256 -> AES-256-GCM key
        let info = b"TAMGARUN primitives demo (not a wire format)"; let mut key = [0u8; 32];
        let hr = hkdf_sha256(key.as_mut_ptr(), 32, pa.as_ptr(), 32, ka.as_ptr(), 32, info.as_ptr(), info.len() as u64);
        let iv = rnd(12); let mut ct = vec![0u8; msg.len()]; let mut tag = [0u8; 16];
        let t = fbui::sys::now_ns(libc::CLOCK_MONOTONIC);
        let er = aes256_gcm_encrypt_aad(ct.as_mut_ptr(), tag.as_mut_ptr(), key.as_ptr(), iv.as_ptr(), msg.as_ptr(), msg.len() as u64, pb.as_ptr(), 32);
        let mut back = vec![0u8; msg.len()];
        let dr = aes256_gcm_decrypt_aad(back.as_mut_ptr(), key.as_ptr(), iv.as_ptr(), ct.as_ptr(), ct.len() as u64, pb.as_ptr(), 32, tag.as_ptr());
        let tg = ms(t);
        let mut bad = ct.clone(); bad[3] ^= 0x80;
        let rej = aes256_gcm_decrypt_aad(back.as_mut_ptr(), key.as_ptr(), iv.as_ptr(), bad.as_ptr(), bad.len() as u64, pb.as_ptr(), 32, tag.as_ptr()) != 0;
        let mut back2 = vec![0u8; msg.len()];
        let _ = aes256_gcm_decrypt_aad(back2.as_mut_ptr(), key.as_ptr(), iv.as_ptr(), ct.as_ptr(), ct.len() as u64, pb.as_ptr(), 32, tag.as_ptr());
        out.push(format!("X25519: shared secret {} ({tx:.1} ms); HKDF-SHA-256 rc {hr}", yes(ka == kb, "equal on both sides", "DIFFERENT")));
        out.push(format!("AES-256-GCM: seal rc {er}, open rc {dr} -> plaintext {}; flipped ciphertext bit {} ({tg:.1} ms)",
                         yes(back2 == msg, "identical", "DIFFERENT"), yes(rej, "rejected", "ACCEPTED")));
        // Ed25519 over IV || ciphertext || tag
        let esk = rnd(32); let mut epk = [0u8; 32]; ed25519_publickey(esk.as_ptr(), epk.as_mut_ptr());
        let mut signed = iv.clone(); signed.extend_from_slice(&ct); signed.extend_from_slice(&tag);
        let mut sig = [0u8; 64];
        let t = fbui::sys::now_ns(libc::CLOCK_MONOTONIC);
        let sr = ed25519_sign(sig.as_mut_ptr(), signed.as_ptr(), signed.len() as u64, esk.as_ptr(), epk.as_ptr());
        let vr = ed25519_verify(sig.as_ptr(), signed.as_ptr(), signed.len() as u64, epk.as_ptr());
        let te = ms(t);
        signed[0] ^= 1;
        let vrej = ed25519_verify(sig.as_ptr(), signed.as_ptr(), signed.len() as u64, epk.as_ptr()) != 0;
        out.push(format!("Ed25519: sign rc {sr}, verify rc {vr}, changed message {} ({te:.1} ms)", yes(vrej, "rejected", "ACCEPTED")));
        // ML-KEM-1024 (UAGL port)
        let (mut ek, mut dk, mut kc) = (vec![0u8; KEM_EK], vec![0u8; KEM_DK], vec![0u8; KEM_CT]);
        let (mut s1, mut s2) = ([0u8; 32], [0u8; 32]);
        let t = fbui::sys::now_ns(libc::CLOCK_MONOTONIC);
        let g = mlkem1024_keypair_derand(ek.as_mut_ptr(), dk.as_mut_ptr(), rnd(64).as_ptr());
        let e = mlkem1024_enc_derand(kc.as_mut_ptr(), s1.as_mut_ptr(), ek.as_ptr(), rnd(32).as_ptr());
        let d = mlkem1024_dec(s2.as_mut_ptr(), kc.as_ptr(), dk.as_ptr());
        let tk = ms(t);
        out.push(format!("ML-KEM-1024: keygen rc {g}, encaps rc {e}, decaps rc {d}, shared secret {} ({tk:.1} ms)", yes(s1 == s2, "equal", "DIFFERENT")));
        // ML-DSA-87 over the same message
        let (mut dpk, mut dsk, mut dsig) = (vec![0u8; DSA_PK], vec![0u8; DSA_SK], vec![0u8; DSA_SIG]);
        let t = fbui::sys::now_ns(libc::CLOCK_MONOTONIC);
        crypto_sign_keypair(dpk.as_mut_ptr(), dsk.as_mut_ptr(), rnd(32).as_ptr());
        let ds = crypto_sign(dsig.as_mut_ptr(), msg.as_ptr(), msg.len() as u64, dsk.as_ptr(), rnd(32).as_ptr());
        let dv = crypto_verify(dsig.as_ptr(), DSA_SIG as u64, msg.as_ptr(), msg.len() as u64, dpk.as_ptr());
        let td = ms(t);
        dsig[100] ^= 1;
        let drej = crypto_verify(dsig.as_ptr(), DSA_SIG as u64, msg.as_ptr(), msg.len() as u64, dpk.as_ptr()) != 0;
        out.push(format!("ML-DSA-87: sign rc {ds}, verify rc {dv}, tampered signature {} ({td:.1} ms)", yes(drej, "rejected", "ACCEPTED")));
    }
    out.push("wall times are performance only, not a constant-time measurement".into());
    out
}

#[cfg(not(no_uagl))]
pub fn run(exclusive: bool, out: String) -> std::io::Result<()> {
    fbui::sys::install_stop_handlers();
    let ex = exclusive.then(fbui::sys::Exclusive::take);
    let vt = fbui::display::Vt::take(7);
    let mut disp = fbui::Display::open()?;
    let (w, h) = disp.size();
    let mut inp = fbui::Input::open(w, h, true)?;
    let mut facts = format!("{}; {}", disp.facts, inp.facts);
    if let Err(e) = &vt { facts += &format!("; vt7 not taken ({e})") }
    if let Some(e) = &ex { if !e.0.is_empty() { facts += &format!("; paused: {}", e.0.iter().map(|(p, c)| format!("{c}[{p}]")).collect::<Vec<_>>().join(" ")) } }
    let sh = Arc::new(Mutex::new(Shared { dev: probe(), running: false, progress: (0, 0, String::new()), results: vec![], log: vec![], demo: vec![] }));
    let mut cv = Canvas::new(w, h);
    let mut focus = 0usize;
    let bs = buttons(w as i32);
    loop {
        { let s = sh.lock().unwrap(); draw(&mut cv, &s, focus, &facts, false); }
        disp.present(&cv.px)?;
        if fbui::sys::STOP.load(std::sync::atomic::Ordering::SeqCst) { break }
        fbui::input::wait(&inp.fds(), if sh.lock().unwrap().running { 250 } else { 1000 });
        let mut act = None;
        for e in inp.read() {
            match e {
                Event::Prev => focus = (focus + bs.len() - 1) % bs.len(),
                Event::Next => focus = (focus + 1) % bs.len(),
                Event::Activate => act = Some(focus),
                Event::Back => act = Some(5),
                Event::Tap(x, y) => if let Some(i) = bs.iter().position(|b| b.rect.contains(x, y)) { focus = i; act = Some(i) },
            }
        }
        let Some(a) = act else { continue };
        if a == 5 { if !sh.lock().unwrap().running { break } else { continue } }
        if sh.lock().unwrap().running { continue }
        if a == 4 { let mut s = sh.lock().unwrap(); s.results.clear(); s.demo.clear(); continue }
        let sh2 = sh.clone(); let out2 = out.clone();
        sh.lock().unwrap().running = true;
        std::thread::Builder::new().stack_size(64 << 20).spawn(move || {
            let dev = sh2.lock().unwrap().dev.clone();
            if a == 3 {
                let cpu = select(&dev, "a53").first().copied();
                let d = demo(cpu); let mut s = sh2.lock().unwrap(); s.demo = d; s.running = false; return;
            }
            let spec = ["a53", "a73", "all"][a];
            for c in select(&dev, spec) {
                let r = run_on(&dev, c, &out2, Some(&sh2));
                sh2.lock().unwrap().results.push(r);
            }
            sh2.lock().unwrap().running = false;
        })?;
    }
    drop(vt); drop(ex);
    Ok(())
}

/// Host-side layout preview: renders the panel with a clearly marked sample state (no UAGL code runs).
pub fn preview(path: &str) {
    let dev = Device { model: "(preview) Samsung Galaxy A8 (2018)".into(), kernel: "(preview) Linux 7.4.0-rc4 aarch64".into(),
        cpus: (0..8).map(|i| fbui::sys::Cpu { index: i, midr: if i < 6 { 0x410fd034 } else { 0x410fd092 }, part: if i < 6 { "Cortex-A53" } else { "Cortex-A73" }, online: true }).collect(),
        exe_sha: "0".repeat(64), silicon: false };
    let s = Shared { dev, running: true, progress: (2450, 4887, "cpu6 SHAKE256 (NIST CAVP)".into()), results: vec![], log: vec![],
                     demo: vec!["(preview: no results - results appear only after execution on the device)".into()] };
    let mut cv = Canvas::new(1080, 2220);
    draw(&mut cv, &s, 0, "(preview) fb0 simpledrmdrmfb 1080x2220 32bpp; touch s6sy761; keys gpio-keys", true);
    std::fs::write(path, cv.ppm()).expect("write preview");
}
