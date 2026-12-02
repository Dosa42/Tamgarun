//! Executes the embedded KAT bundle (kat/tamgarun.kat) against the linked UAGL machine code.
use crate::ffi::*;
use crate::sha256::hex;
fn digest(d: &[u8]) -> [u8; 32] { crate::sha256::sha256(d) }

pub static BUNDLE: &str = include_str!("../kat/tamgarun.kat");
pub const BUNDLE_SHA256: &str = include_str!("../kat/tamgarun.kat.sha256");

#[derive(Default, Clone)]
pub struct Group { pub name: &'static str, pub pass: u32, pub fail: u32 }
#[derive(Default, Clone)]
pub struct Report { pub groups: Vec<Group>, pub failures: Vec<String>, pub total: u32, pub bundle_ok: bool }

pub fn group_of(op: &str) -> &'static str {
    match op {
        "H2" => "SHA-256 (NIST CAVP)", "S5" => "SHA-512 (NIST CAVP)", "HS" => "HMAC-SHA-256 (RFC 4231)",
        "HD" => "HKDF-SHA-256 (RFC 5869)", "K1" => "SHAKE128 (NIST CAVP)", "SK" => "SHAKE256 (NIST CAVP)",
        "X2" | "XI" => "X25519 (RFC 7748)", "E2" | "EV" => "Ed25519 (RFC 8032)",
        "GE" | "GD" => "AES-256-GCM (NIST CAVP)",
        "DG" => "ML-DSA-87 keyGen (ACVP)", "DS" => "ML-DSA-87 sigGen (ACVP)", "DV" => "ML-DSA-87 sigVer (ACVP)",
        "MG" | "ME" | "MD" | "MK" | "MC" => "ML-KEM-1024 UAGL port (ACVP)",
        _ => "unknown",
    }
}

fn b(s: &str) -> Vec<u8> {
    if s == "-" { return vec![] }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap_or(0)).collect()
}
fn eq(exp: &str, out: &[u8]) -> bool {
    if let Some(h) = exp.strip_prefix('#') { h == hex(&digest(out)) } else { exp == hex(out) }
}
static ZERO: [u8; 64] = [0; 64];
fn p(v: &[u8]) -> *const u8 { if v.is_empty() { ZERO.as_ptr() } else { v.as_ptr() } }

/// One KAT line → Ok(()) or Err(reason). All buffers are Rust-owned; UAGL writes only into `out` buffers.
pub fn run_line(line: &str) -> Result<(), String> {
    let f: Vec<&str> = line.split_whitespace().collect();
    let n = |i: usize| f[i].parse::<usize>().unwrap_or(0);
    unsafe {
        match f[0] {
            "H2" => { let m = b(f[1]); let mut o = [0u8; 32]; sha256(o.as_mut_ptr(), p(&m), m.len() as u64); ok(eq(f[2], &o), "digest") }
            "S5" => { let m = b(f[1]); let mut o = [0u8; 64]; sha512(o.as_mut_ptr(), p(&m), m.len() as u64); ok(eq(f[2], &o), "digest") }
            "HS" => { let (k, m, e) = (b(f[1]), b(f[2]), b(f[3])); let mut o = [0u8; 32];   // RFC 4231 case 5: 128-bit prefix
                      hmac_sha256(o.as_mut_ptr(), p(&k), k.len() as u64, p(&m), m.len() as u64); ok(!e.is_empty() && e.len() <= 32 && o[..e.len()] == e[..], "mac") }
            "HD" => { let (s, k, i) = (b(f[2]), b(f[3]), b(f[4])); let mut prk = [0u8; 32]; let mut o = vec![0u8; n(1)];
                      hkdf_sha256_extract(prk.as_mut_ptr(), p(&s), s.len() as u64, p(&k), k.len() as u64);
                      if !eq(f[5], &prk) { return Err("prk mismatch".into()) }
                      let r = hkdf_sha256(o.as_mut_ptr(), o.len() as u64, p(&s), s.len() as u64, p(&k), k.len() as u64, p(&i), i.len() as u64);
                      ok(r == 0 && eq(f[6], &o), "okm") }
            "K1" => { let m = b(f[2]); let ol = n(1); let mut st = [0u64; SHAKE128_STATE_U64]; let s = st.as_mut_ptr().cast::<u8>();
                      let mut o = vec![0u8; ol.div_ceil(168) * 168];
                      shake128_init(s); shake128_absorb(s, p(&m), m.len() as u64); shake128_finalize(s);
                      for blk in o.chunks_exact_mut(168) { shake128_squeezeblock(s, blk.as_mut_ptr()) }
                      ok(eq(f[3], &o[..ol]), "output") }
            "SK" => { let m = b(f[2]); let mut o = vec![0u8; n(1)]; shake256(o.as_mut_ptr(), o.len() as u64, p(&m), m.len() as u64); ok(eq(f[3], &o), "output") }
            "X2" => { let (k, u) = (b(f[1]), b(f[2])); let mut o = [0u8; 32]; x25519(o.as_mut_ptr(), k.as_ptr(), u.as_ptr()); ok(eq(f[3], &o), "shared") }
            "XI" => { // RFC 7748 5.2: k = u = 9; repeat: (k, u) = (X25519(k, u), k)
                      let (mut k, mut u) = ([0u8; 32], [0u8; 32]); k[0] = 9; u[0] = 9;
                      for _ in 0..n(1) { let mut o = [0u8; 32]; x25519(o.as_mut_ptr(), k.as_ptr(), u.as_ptr()); u = k; k = o; }
                      ok(eq(f[2], &k), "iterated k") }
            "E2" => {
                let (sk, m) = (b(f[1]), b(f[3]));
                let mut pk = [0u8; 32]; ed25519_publickey(sk.as_ptr(), pk.as_mut_ptr());
                if !eq(f[2], &pk) { return Err("public key".into()) }
                let mut sig = [0u8; 64];
                if ed25519_sign(sig.as_mut_ptr(), p(&m), m.len() as u64, sk.as_ptr(), pk.as_ptr()) != 0 || !eq(f[4], &sig) { return Err("signature".into()) }
                if ed25519_verify(sig.as_ptr(), p(&m), m.len() as u64, pk.as_ptr()) != 0 { return Err("verify".into()) }
                sig[7] ^= 1;
                ok(ed25519_verify(sig.as_ptr(), p(&m), m.len() as u64, pk.as_ptr()) != 0, "tampered sig accepted")
            }
            "EV" => { let (pk, m, sig) = (b(f[1]), b(f[2]), b(f[3]));
                      if pk.len() != 32 || sig.len() != 64 { return Err("field length".into()) }
                      ok((ed25519_verify(sig.as_ptr(), p(&m), m.len() as u64, pk.as_ptr()) == 0) == (f[4] == "1"), "verify verdict") }
            "GE" => { let (k, iv, pt, aad) = (b(f[1]), b(f[2]), b(f[3]), b(f[4])); let mut ct = vec![0u8; pt.len().max(1)]; let mut tag = [0u8; 16];
                      if k.len() != 32 || iv.len() != 12 { return Err("key/iv length".into()) }
                      let r = aes256_gcm_encrypt_aad(ct.as_mut_ptr(), tag.as_mut_ptr(), k.as_ptr(), iv.as_ptr(), p(&pt), pt.len() as u64, p(&aad), aad.len() as u64);
                      if r != 0 || b(f[5])[..] != ct[..pt.len()] || !eq(f[6], &tag) { return Err(format!("ct/tag (rc {r})")) }
                      let mut back = vec![0u8; pt.len().max(1)];
                      let r = aes256_gcm_decrypt_aad(back.as_mut_ptr(), k.as_ptr(), iv.as_ptr(), p(&ct[..pt.len()]), pt.len() as u64, p(&aad), aad.len() as u64, tag.as_ptr());
                      ok(r == 0 && back[..pt.len()] == pt[..], "decrypt round trip") }
            "GD" => { let (k, iv, ct, aad, tag) = (b(f[1]), b(f[2]), b(f[3]), b(f[4]), b(f[5])); let mut pt = vec![0u8; ct.len().max(1)];
                      if k.len() != 32 || iv.len() != 12 || tag.len() != 16 { return Err("key/iv/tag length".into()) }
                      let r = aes256_gcm_decrypt_aad(pt.as_mut_ptr(), k.as_ptr(), iv.as_ptr(), p(&ct), ct.len() as u64, p(&aad), aad.len() as u64, tag.as_ptr());
                      if f[6] == "FAIL" { ok(r != 0, "forged tag accepted") } else { ok(r == 0 && b(f[6])[..] == pt[..ct.len()], "plaintext") } }
            "DG" => { let xi = b(f[1]); let (mut pk, mut sk) = (vec![0u8; DSA_PK], vec![0u8; DSA_SK]);
                      crypto_sign_keypair(pk.as_mut_ptr(), sk.as_mut_ptr(), xi.as_ptr()); ok(eq(f[2], &pk) && eq(f[3], &sk), "pk/sk") }
            "DS" => {
                let sk = if let Some(seed) = f[2].strip_prefix("seed:") {
                    let xi = b(seed); let (mut pk, mut sk) = (vec![0u8; DSA_PK], vec![0u8; DSA_SK]);
                    crypto_sign_keypair(pk.as_mut_ptr(), sk.as_mut_ptr(), xi.as_ptr()); sk
                } else { b(f[2]) };
                let rnd = b(f[3]); let a: Vec<Vec<u8>> = f[4..f.len() - 1].iter().map(|s| b(s)).collect();
                let mut sig = vec![0u8; DSA_SIG]; let s = sig.as_mut_ptr(); let (k, r) = (sk.as_ptr(), rnd.as_ptr());
                let rc = match f[1] {
                    "U" => mldsa87_sign_mu(s, a[0].as_ptr(), k, r),
                    "I" => mldsa87_sign_internal(s, p(&a[0]), a[0].len() as u64, k, r),
                    "C" => mldsa87_sign_ctx(s, p(&a[1]), a[1].len() as u64, p(&a[0]), a[0].len() as u64, k, r),
                    "S" => crypto_sign(s, p(&a[0]), a[0].len() as u64, k, r),
                    "H" => mldsa87_hash_sign_sha512(s, p(&a[1]), a[1].len() as u64, p(&a[0]), a[0].len() as u64, k, r),
                    "P" => mldsa87_prehash_sign(s, p(&a[1]), a[1].len() as u64, p(&a[0]), a[0].len() as u64, k, r),
                    l => return Err(format!("lane {l}")),
                };
                ok(rc == 0 && eq(f[f.len() - 1], &sig), "signature")
            }
            "DV" => {
                let (pk, sig) = (b(f[2]), b(f[3])); let a: Vec<Vec<u8>> = f[4..f.len() - 1].iter().map(|s| b(s)).collect();
                let (s, sl, k) = (p(&sig), sig.len() as u64, pk.as_ptr());
                let rc = match f[1] {
                    "U" => mldsa87_verify_mu(s, sl, a[0].as_ptr(), k),
                    "I" => mldsa87_verify_internal(s, sl, p(&a[0]), a[0].len() as u64, k),
                    "C" => mldsa87_verify_ctx(s, sl, p(&a[1]), a[1].len() as u64, p(&a[0]), a[0].len() as u64, k),
                    "S" => crypto_verify(s, sl, p(&a[0]), a[0].len() as u64, k),
                    "H" => mldsa87_hash_verify_sha512(s, sl, p(&a[1]), a[1].len() as u64, p(&a[0]), a[0].len() as u64, k),
                    "P" => mldsa87_prehash_verify(s, sl, p(&a[1]), a[1].len() as u64, p(&a[0]), a[0].len() as u64, k),
                    l => return Err(format!("lane {l}")),
                };
                ok((rc == 0) == (f[f.len() - 1] == "1"), "testPassed")
            }
            "MG" => { let mut c = b(f[1]); c.extend(b(f[2])); let (mut ek, mut dk) = (vec![0u8; KEM_EK], vec![0u8; KEM_DK]);
                      let r = mlkem1024_keypair_derand(ek.as_mut_ptr(), dk.as_mut_ptr(), c.as_ptr()); ok(r == 0 && eq(f[3], &ek) && eq(f[4], &dk), "ek/dk") }
            "ME" => { let (ek, m) = (b(f[1]), b(f[2])); let (mut ct, mut ss) = (vec![0u8; KEM_CT], [0u8; 32]);
                      let r = mlkem1024_enc_derand(ct.as_mut_ptr(), ss.as_mut_ptr(), ek.as_ptr(), m.as_ptr()); ok(r == 0 && eq(f[3], &ct) && eq(f[4], &ss), "c/k") }
            "MD" => { let (dk, ct) = (b(f[1]), b(f[2])); let mut ss = [0u8; 32];
                      let r = mlkem1024_dec(ss.as_mut_ptr(), ct.as_ptr(), dk.as_ptr()); ok(r == 0 && eq(f[3], &ss), "k") }
            "MK" => { let dk = b(f[1]); let ct = vec![0u8; KEM_CT]; let mut ss = [0u8; 32];
                      ok((mlkem1024_dec(ss.as_mut_ptr(), ct.as_ptr(), dk.as_ptr()) == 0) == (f[2] == "1"), "dk hash check") }
            "MC" => { let ek = b(f[1]); let m = [0u8; 32]; let (mut ct, mut ss) = (vec![0u8; KEM_CT], [0u8; 32]);
                      ok((mlkem1024_enc_derand(ct.as_mut_ptr(), ss.as_mut_ptr(), ek.as_ptr(), m.as_ptr()) == 0) == (f[2] == "1"), "ek modulus check") }
            o => Err(format!("unknown op {o}")),
        }
    }
}
fn ok(c: bool, what: &str) -> Result<(), String> { if c { Ok(()) } else { Err(format!("{what} mismatch")) } }

/// Run the whole bundle; `progress(done, total, group)` is called per line.
pub fn run_all(mut progress: impl FnMut(u32, u32, &'static str)) -> Report {
    let lines: Vec<&str> = BUNDLE.lines().filter(|l| !l.is_empty()).collect();
    let mut rep = Report { total: lines.len() as u32, ..Default::default() };
    rep.bundle_ok = hex(&digest(BUNDLE.as_bytes())) == BUNDLE_SHA256.split_whitespace().next().unwrap_or("");
    for (i, l) in lines.iter().enumerate() {
        let op = l.split_whitespace().next().unwrap_or("");
        let g = group_of(op);
        let res = run_line(l);
        let e = match rep.groups.iter_mut().position(|x| x.name == g) {
            Some(j) => &mut rep.groups[j], None => { rep.groups.push(Group { name: g, ..Default::default() }); rep.groups.last_mut().unwrap() }
        };
        match res { Ok(()) => e.pass += 1, Err(why) => { e.fail += 1; if rep.failures.len() < 50 { rep.failures.push(format!("line {} {op}: {why}", i + 1)) } } }
        progress(i as u32 + 1, rep.total, g);
    }
    rep
}
