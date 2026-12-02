//! SHA-256 for receipts, '#' KAT digests and the bundle pin: the owner's UAGL `sha256` (src/primitives.uagl) — the panel
//! contains no other hash implementation (owner decision 2026-12-02 19:37 UTC; the former Rust SHA-256 is in
//! not-owner/panel/sha256.rs). This fails closed: expected '#' values come from an independent SHA-256 (gen_kat.py), so a
//! wrong UAGL SHA-256 makes those lines FAIL, never PASS; the 129 SHA-256 CAVP lines test it directly.
pub fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
#[cfg(not(no_uagl))]
pub fn sha256(data: &[u8]) -> [u8; 32] {
    static Z: [u8; 1] = [0];
    let mut o = [0u8; 32];
    let p = if data.is_empty() { Z.as_ptr() } else { data.as_ptr() };
    assert!(data.len() < 1 << 32, "UAGL sha256 takes a 32-bit length");
    unsafe { crate::ffi::sha256(o.as_mut_ptr(), p, data.len() as u64) };
    o
}
#[cfg(no_uagl)]
pub fn sha256(_: &[u8]) -> [u8; 32] { [0; 32] } // host layout preview only: no UAGL code linked, nothing is hashed
