//! C-ABI view of the TAMGARUN UAGL exports: only functions defined in src/primitives.uagl and src/mlkem1024.uagl.
//! Every integer argument is declared u64 so the full X register is defined (UAGL does not zero/sign-extend narrow
//! parameters — docs/COMPILER_BUGS.md #77); INT32/S32 results are read as i32, INT64 as i64.
#![allow(dead_code)]
type P = *const u8; type M = *mut u8;
extern "C" {
    // primitives.uagl — hashes, MAC, KDF
    pub fn sha256(out: M, msg: P, mlen: u64);
    pub fn sha512(out: M, msg: P, mlen: u64);
    pub fn hmac_sha256(out: M, key: P, keylen: u64, msg: P, mlen: u64);
    pub fn hkdf_sha256_extract(prk: M, salt: P, saltlen: u64, ikm: P, ikmlen: u64);
    pub fn hkdf_sha256_expand(okm: M, okmlen: u64, prk: P, info: P, infolen: u64) -> i32;
    pub fn hkdf_sha256(okm: M, okmlen: u64, salt: P, saltlen: u64, ikm: P, ikmlen: u64, info: P, infolen: u64) -> i32;
    pub fn shake128_init(s: M);
    pub fn shake128_absorb(s: M, data: P, len: u64);
    pub fn shake128_finalize(s: M);
    pub fn shake128_squeezeblock(s: M, out: M);
    pub fn shake256(out: M, outlen: u64, inp: P, inlen: u64);
    // primitives.uagl — X25519, Ed25519, AES-256-GCM
    pub fn x25519(out: M, scalar: P, u: P);
    pub fn ed25519_publickey(sk: P, pk: M);
    pub fn ed25519_sign(sig: M, msg: P, mlen: u64, sk: P, pk: P) -> i32;
    pub fn ed25519_verify(sig: P, msg: P, mlen: u64, pk: P) -> i32;
    pub fn aes256_gcm_encrypt_aad(ct: M, tag: M, key: P, iv: P, pt: P, ptlen: u64, aad: P, aadlen: u64) -> i32;
    pub fn aes256_gcm_decrypt_aad(pt: M, key: P, iv: P, ct: P, ctlen: u64, aad: P, aadlen: u64, tag: P) -> i32;
    // primitives.uagl — ML-DSA-87 (FIPS 204)
    pub fn crypto_sign_keypair(pk: M, sk: M, xi: P);
    pub fn crypto_sign(sig: M, m: P, ml: u64, sk: P, rnd: P) -> i32;
    pub fn crypto_verify(sig: P, sl: u64, m: P, ml: u64, pk: P) -> i32;
    pub fn mldsa87_sign_internal(sig: M, mp: P, l: u64, sk: P, rnd: P) -> i32;
    pub fn mldsa87_sign_mu(sig: M, mu: P, sk: P, rnd: P) -> i32;
    pub fn mldsa87_sign_ctx(sig: M, m: P, ml: u64, ctx: P, cl: u64, sk: P, rnd: P) -> i32;
    pub fn mldsa87_hash_sign_sha512(sig: M, m: P, ml: u64, ctx: P, cl: u64, sk: P, rnd: P) -> i32;
    pub fn mldsa87_prehash_sign(sig: M, oph: P, l: u64, ctx: P, cl: u64, sk: P, rnd: P) -> i32;
    pub fn mldsa87_verify_internal(sig: P, sl: u64, mp: P, l: u64, pk: P) -> i32;
    pub fn mldsa87_verify_mu(sig: P, sl: u64, mu: P, pk: P) -> i32;
    pub fn mldsa87_verify_ctx(sig: P, sl: u64, m: P, ml: u64, ctx: P, cl: u64, pk: P) -> i32;
    pub fn mldsa87_hash_verify_sha512(sig: P, sl: u64, m: P, ml: u64, ctx: P, cl: u64, pk: P) -> i32;
    pub fn mldsa87_prehash_verify(sig: P, sl: u64, oph: P, l: u64, ctx: P, cl: u64, pk: P) -> i32;
    // mlkem1024.uagl — ML-KEM-1024 (FIPS 203), UAGL port
    pub fn mlkem1024_keypair_derand(pk: M, sk: M, coins: P) -> i64;
    pub fn mlkem1024_enc_derand(ct: M, ss: M, pk: P, coins: P) -> i64;
    pub fn mlkem1024_dec(ss: M, ct: P, sk: P) -> i64;
}
pub const DSA_PK: usize = 2592; pub const DSA_SK: usize = 4896; pub const DSA_SIG: usize = 4627;
pub const KEM_EK: usize = 1568; pub const KEM_DK: usize = 3168; pub const KEM_CT: usize = 1568;
/// Shake128State (KeccakState 200 B + 168 B buffer + three U32 fields in 64-bit slots) fits well inside this.
pub const SHAKE128_STATE_U64: usize = 128;
