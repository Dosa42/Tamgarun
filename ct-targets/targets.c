/* TAMGARUN targets submitted to the EEC-CT witness (ABI: eecct_target.h, copied from EEC-CT).
 * Each wraps UAGL exports from build/tamgarun/fs/build_all.o = src/primitives.uagl + src/mlkem1024.uagl (nothing else);
 * exactly one TGT_* is defined per ELF.
 * Class 0 = the fixed input below, class 1 = witness-chosen random input. */
#include "eecct_target.h"
#include "fixed.h"
typedef unsigned char u8; typedef unsigned long u64;
/* integer arguments are u64: UAGL does not extend narrow parameters (COMPILER_BUGS #77) */
void x25519(u8 *out, const u8 *k, const u8 *u);
void ed25519_publickey(const u8 *sk, u8 *pk);
int ed25519_sign(u8 *sig, const u8 *m, u64 ml, const u8 *sk, const u8 *pk);
int aes256_gcm_encrypt_aad(u8 *ct, u8 *tag, const u8 *key, const u8 *iv, const u8 *pt, u64 ptl, const u8 *aad, u64 aadl);
void hmac_sha256(u8 *out, const u8 *k, u64 kl, const u8 *m, u64 ml);
long mlkem1024_dec(u8 *ss, const u8 *ct, const u8 *sk);
void ntt(int *a);
void poly_power2round(int *a1, int *a0, const int *a);
void poly_decompose(int *a1, int *a0, const int *a);
u64 poly_make_hint(int *h, const int *a0, const int *a1);
/* added 2026-12-02 (full sweep): further UAGL exports, prototypes as in panel/src/ffi.rs */
int aes256_gcm_decrypt_aad(u8 *pt, const u8 *key, const u8 *iv, const u8 *ct, u64 ctl, const u8 *aad, u64 aadl, const u8 *tag);
void hkdf_sha256_extract(u8 *prk, const u8 *salt, u64 saltl, const u8 *ikm, u64 ikml);
int hkdf_sha256_expand(u8 *okm, u64 okml, const u8 *prk, const u8 *info, u64 infol);
void sha256(u8 *out, const u8 *m, u64 ml);
void sha512(u8 *out, const u8 *m, u64 ml);
void shake256(u8 *out, u64 outl, const u8 *in, u64 inl);
void crypto_sign_keypair(u8 *pk, u8 *sk, const u8 *xi);
int mldsa87_sign_mu(u8 *sig, const u8 *mu, const u8 *sk, const u8 *rnd);
int poly_chknorm(const int *a, u64 B);
void poly_uniform_eta(int *a, const u8 *seed, u64 nonce);
long mlkem1024_keypair_derand(u8 *pk, u8 *sk, const u8 *coins);
long mlkem1024_enc_derand(u8 *ct, u8 *ss, const u8 *pk, const u8 *coins);
/* added 2026-12-03: key-varying targets, non-AAD AES-GCM, X25519 with a non-base u, ML-KEM-512/768 entry points */
int aes256_gcm_encrypt(u8 *ct, u8 *tag, const u8 *key, const u8 *iv, const u8 *pt, u64 ptl);
int aes256_gcm_decrypt(u8 *pt, const u8 *key, const u8 *iv, const u8 *ct, u64 ctl, const u8 *tag);
long mlkem1024_check_sk(const u8 *sk);
long mlkem512_keypair_derand(u8 *pk, u8 *sk, const u8 *coins); long mlkem512_enc_derand(u8 *ct, u8 *ss, const u8 *pk, const u8 *coins);
long mlkem512_dec(u8 *ss, const u8 *ct, const u8 *sk);
long mlkem768_keypair_derand(u8 *pk, u8 *sk, const u8 *coins); long mlkem768_enc_derand(u8 *ct, u8 *ss, const u8 *pk, const u8 *coins);
long mlkem768_dec(u8 *ss, const u8 *ct, const u8 *sk);
/* input bytes -> ML-DSA-87 coefficients with masks only (no division, no branch): 23-bit values, below 2^23 */
static void coeffs(int *c, const u8 *in) { for (int i = 0; i < 256; i++) c[i] = (int)((in[4*i] | in[4*i+1] << 8 | (unsigned)in[4*i+2] << 16) & 0x7FFFFF); }
static u8 ZERO1024[1024];
static const u8 U9[32] = {9};
#define T(len, nm, ds, fx, fn) struct eecct_target_v1 eecct_target = { EECCT_MAGIC, EECCT_ABI, len, 4096, 0, nm, ds, fx, 0, fn };
#define TS(len, scr, nm, ds, fx, su, fn) struct eecct_target_v1 eecct_target = { EECCT_MAGIC, EECCT_ABI, len, scr, 0, nm, ds, fx, su, fn };
#if defined(TGT_X25519)
static void run(const u8 *in, u8 *s) { x25519(s, in, U9); }
T(32, "tamgarun: X25519 scalar mult", "x25519(scalar=input, u=9); fixed class: scalar KEY32", KEY32, run)
#elif defined(TGT_ED25519_SIGN)
/* ed25519_sign refuses a pk that is not pk(sk), so the target forms pk from the input first: both calls are measured */
static void run(const u8 *in, u8 *s) { ed25519_publickey(in, s + 64); ed25519_sign(s, MSG128, 128, in, s + 64); }
T(32, "tamgarun: Ed25519 publickey + sign", "ed25519_publickey(sk=input) then ed25519_sign(128-byte fixed message); fixed class: sk KEY32", KEY32, run)
#elif defined(TGT_AESGCM)
static void run(const u8 *in, u8 *s) { aes256_gcm_encrypt_aad(s, s + 256, in, MSG128, MSG128, 128, 0, 0); }
T(32, "tamgarun: AES-256-GCM encrypt", "aes256_gcm_encrypt(key=input, 128 B fixed plaintext/IV)", KEY32, run)
#elif defined(TGT_HMAC256)
static void run(const u8 *in, u8 *s) { hmac_sha256(s, in, 64, MSG128, 128); }
T(64, "tamgarun: HMAC-SHA256", "hmac_sha256(key=input 64 B, 128 B fixed message)", KEY64, run)
#elif defined(TGT_MLKEM_DEC)
static void run(const u8 *in, u8 *s) { *(volatile long *)(s + 64) = mlkem1024_dec(s, in, MLKEM_DK); }
T(1568, "tamgarun: ML-KEM-1024 dec (UAGL port)", "mlkem1024_dec(fixed dk, ct=input); fixed class valid ct, random class -> implicit reject. src/mlkem1024.uagl", MLKEM_CT, run)
#elif defined(TGT_MLDSA_NTT_AA)
/* A/A control (2026-12-02): same code path as NTT_R, but the input is NOT used: the polynomial is a constant, so the two
 * classes differ only in input bytes that the witness copies in and the target never reads. Any leak here is not TAMGARUN. */
static void coeffs_c(int *c, const u8 *in) { for (int i = 0; i < 256; i++) { unsigned v = (in[4*i] | in[4*i+1] << 8 | (unsigned)in[4*i+2] << 16) & 0x7FFFFF;
  unsigned m = 0u - (unsigned)(v >= 8380417u); __asm__("" : "+r"(m)); c[i] = (int)(v - (8380417u & m)); } }
static void run(const u8 *in, u8 *s) { (void)in; int *a = (int *)s; coeffs_c(a, POLYU2048); ntt(a); }
T(1024, "control: ML-DSA-87 NTT A/A (input ignored)", "ntt on a constant polynomial; the input is not read; classes differ only in unused input bytes", POLYU2048, run)
#elif defined(TGT_MLDSA_NTT_R) || defined(TGT_MLDSA_NTT_S) || defined(TGT_MLDSA_P2R_R) || defined(TGT_MLDSA_DECOMP_R) || defined(TGT_MLDSA_HINT_R)
/* Variants added 2026-12-02 after the zero-polynomial runs leaked on the A73 only: the fixed class is a fixed NON-zero
 * polynomial (uniform in [0,q), or small in [-2,2] mod q for NTT_S), and both classes pass the same branch-free reduction
 * into [0,q), so the classes differ only in coefficient values, never in range or in zero operands. */
static void coeffs_r(int *c, const u8 *in) { for (int i = 0; i < 256; i++) { unsigned v = (in[4*i] | in[4*i+1] << 8 | (unsigned)in[4*i+2] << 16) & 0x7FFFFF;
  unsigned m = 0u - (unsigned)(v >= 8380417u); __asm__("" : "+r"(m)); c[i] = (int)(v - (8380417u & m)); } }
#if defined(TGT_MLDSA_NTT_R) || defined(TGT_MLDSA_NTT_S)
static void run(const u8 *in, u8 *s) { int *a = (int *)s; coeffs_r(a, in); ntt(a); }
#ifdef TGT_MLDSA_NTT_R
T(1024, "tamgarun: ML-DSA-87 NTT (R)", "ntt; fixed class: fixed uniform polynomial in [0,q); both classes reduced into [0,q)", POLYU2048, run)
#else
T(1024, "tamgarun: ML-DSA-87 NTT (S)", "ntt; fixed class: fixed small polynomial in [-2,2] mod q (like s1/s2); random class uniform in [0,q)", POLYS1024, run)
#endif
#elif defined(TGT_MLDSA_P2R_R)
static void run(const u8 *in, u8 *s) { int *a = (int *)s; coeffs_r(a, in); poly_power2round(a + 256, a + 512, a); }
T(1024, "tamgarun: ML-DSA-87 power2round (R)", "power2round; fixed class: fixed uniform polynomial in [0,q)", POLYU2048, run)
#elif defined(TGT_MLDSA_DECOMP_R)
static void run(const u8 *in, u8 *s) { int *a = (int *)s; coeffs_r(a, in); poly_decompose(a + 256, a + 512, a); }
T(1024, "tamgarun: ML-DSA-87 decompose (R)", "decompose; fixed class: fixed uniform polynomial in [0,q)", POLYU2048, run)
#else
static void run(const u8 *in, u8 *s) { int *a = (int *)s; coeffs_r(a, in); coeffs_r(a + 256, in + 1024); *(volatile u64 *)(s + 3584) = poly_make_hint(a + 512, a, a + 256); }
T(2048, "tamgarun: ML-DSA-87 make_hint (R)", "make_hint; fixed class: two fixed uniform polynomials in [0,q)", POLYU2048, run)
#endif
#elif defined(TGT_MLDSA_NTT)
static void run(const u8 *in, u8 *s) { int *a = (int *)s; coeffs(a, in); ntt(a); }
T(1024, "tamgarun: ML-DSA-87 NTT", "ntt on a polynomial from input (23-bit coefficients); fixed class: zero polynomial", ZERO1024, run)
#elif defined(TGT_MLDSA_P2R)
static void run(const u8 *in, u8 *s) { int *a = (int *)s; coeffs(a, in); poly_power2round(a + 256, a + 512, a); }
T(1024, "tamgarun: ML-DSA-87 power2round", "poly_power2round on input coefficients (secret t in keygen)", ZERO1024, run)
#elif defined(TGT_MLDSA_DECOMP)
static void run(const u8 *in, u8 *s) { int *a = (int *)s; coeffs(a, in); poly_decompose(a + 256, a + 512, a); }
T(1024, "tamgarun: ML-DSA-87 decompose", "poly_decompose on input coefficients (secret-dependent w in signing)", ZERO1024, run)
#elif defined(TGT_MLDSA_HINT)
static void run(const u8 *in, u8 *s) { int *a = (int *)s; coeffs(a, in); coeffs(a + 256, in + 1024); *(volatile u64 *)(s + 3584) = poly_make_hint(a + 512, a, a + 256); }
T(2048, "tamgarun: ML-DSA-87 make_hint", "poly_make_hint on two input polynomials (secret-dependent in signing)", 0, run)
#elif defined(TGT_AESGCM_DEC)
/* both classes: encrypt the fixed plaintext under key=input, then decrypt it (valid tag, accept path); both calls measured */
static void run(const u8 *in, u8 *s) { aes256_gcm_encrypt_aad(s, s + 256, in, MSG128, MSG128, 128, 0, 0);
  *(volatile int *)(s + 1024) = aes256_gcm_decrypt_aad(s + 512, in, MSG128, s, 128, 0, 0, s + 256); }
T(32, "tamgarun: AES-256-GCM encrypt+decrypt", "encrypt then decrypt (valid tag) with key=input, 128 B fixed plaintext/IV; fixed class: key KEY32", KEY32, run)
#elif defined(TGT_AESGCM_TAGCMP)
/* fixed key KEY32; setup (untimed) stores a valid ct/tag. The presented tag is valid_tag XOR input. Fixed class: only the
 * last tag byte differs; random class: (almost surely) every byte differs. Both classes take the reject path, so a
 * difference can only come from where the tags differ (early-exit compare). */
static const u8 TAGFLIP16[16] = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1};
static int setup(u8 *s) { return aes256_gcm_encrypt_aad(s, s + 256, KEY32, MSG128, MSG128, 128, 0, 0) == 0 ? 0 : 1; }
static void run(const u8 *in, u8 *s) { for (int i = 0; i < 16; i++) s[384 + i] = s[256 + i] ^ in[i];
  *(volatile int *)(s + 1024) = aes256_gcm_decrypt_aad(s + 512, KEY32, MSG128, s, 128, 0, 0, s + 384); }
TS(16, 4096, "tamgarun: AES-256-GCM tag compare (reject)", "decrypt with tag = valid XOR input; fixed class: last byte differs only; random: all bytes differ; both reject", TAGFLIP16, setup, run)
#elif defined(TGT_HKDF_EXTRACT)
static void run(const u8 *in, u8 *s) { hkdf_sha256_extract(s, MSG128, 32, in, 32); }
T(32, "tamgarun: HKDF-SHA256 extract", "hkdf_sha256_extract(salt 32 B fixed, ikm=input 32 B); fixed class: KEY32", KEY32, run)
#elif defined(TGT_HKDF_EXPAND)
static void run(const u8 *in, u8 *s) { *(volatile int *)(s + 128) = hkdf_sha256_expand(s, 64, in, MSG128 + 32, 32); }
T(32, "tamgarun: HKDF-SHA256 expand", "hkdf_sha256_expand(prk=input 32 B, info 32 B fixed, 64 B out); fixed class: KEY32", KEY32, run)
#elif defined(TGT_SHA256)
static void run(const u8 *in, u8 *s) { sha256(s, in, 64); }
T(64, "tamgarun: SHA-256 (secret input)", "sha256(input 64 B); fixed class: KEY64", KEY64, run)
#elif defined(TGT_SHA512)
static void run(const u8 *in, u8 *s) { sha512(s, in, 64); }
T(64, "tamgarun: SHA-512 (secret input)", "sha512(input 64 B); fixed class: KEY64", KEY64, run)
#elif defined(TGT_SHAKE256)
static void run(const u8 *in, u8 *s) { shake256(s, 64, in, 64); }
T(64, "tamgarun: SHAKE256 (secret input)", "shake256(input 64 B -> 64 B); fixed class: KEY64", KEY64, run)
#elif defined(TGT_MLDSA_KEYGEN)
static void run(const u8 *in, u8 *s) { crypto_sign_keypair(s, s + 2592, in); }
TS(32, 8192, "tamgarun: ML-DSA-87 keygen", "crypto_sign_keypair(xi=input 32 B); fixed class: KEY32", KEY32, 0, run)
#elif defined(TGT_MLDSA_SIGN)
/* fixed sk (dilithium-py keygen, gen_fixed.py) and fixed mu; the secret per-signature randomness rnd is the input. The
 * number of rejection-loop iterations is a function of rnd (FIPS 204 Alg. 7), so whole-call cycles/instructions differ
 * between classes by loop count alone; the per-iteration parts are the separate ML-DSA block targets. */
static void run(const u8 *in, u8 *s) { *(volatile int *)(s + 8000) = mldsa87_sign_mu(s, MSG128, MLDSA_SK, in); }
TS(32, 8192, "tamgarun: ML-DSA-87 sign (rnd)", "mldsa87_sign_mu(fixed sk, fixed mu, rnd=input 32 B); fixed class: KEY32; loop count depends on rnd", KEY32, 0, run)
#elif defined(TGT_MLDSA_CHKNORM)
/* every coefficient in [-2^18, 2^18), inside gamma1-beta = 2^19-120 for both classes: the check passes (no early return) */
static void run(const u8 *in, u8 *s) { int *a = (int *)s; for (int i = 0; i < 256; i++) a[i] = (int)((in[4*i] | in[4*i+1] << 8 | (unsigned)in[4*i+2] << 16) & 0x7FFFF) - 0x40000;
  *(volatile int *)(s + 2048) = poly_chknorm(a, (1u << 19) - 120); }
T(1024, "tamgarun: ML-DSA-87 chknorm (z, pass)", "poly_chknorm(z from input, B = gamma1-beta); both classes inside the bound; fixed class: POLYU2048 bytes", POLYU2048, run)
#elif defined(TGT_MLDSA_UNIFORM_ETA)
/* secret seed rho' (64 B) -> s1/s2 coefficient sampling with rejection (eta = 2): accepted-nibble count depends on the seed */
static void run(const u8 *in, u8 *s) { poly_uniform_eta((int *)s, in, 0); }
T(64, "tamgarun: ML-DSA-87 uniform_eta (secret seed)", "poly_uniform_eta(seed=input 64 B, nonce 0); fixed class: KEY64", KEY64, run)
#elif defined(TGT_MLKEM_KEYGEN)
static void run(const u8 *in, u8 *s) { *(volatile long *)(s + 4800) = mlkem1024_keypair_derand(s, s + 1568, in); }
TS(64, 8192, "tamgarun: ML-KEM-1024 keygen (UAGL port)", "mlkem1024_keypair_derand(coins d||z = input 64 B); fixed class: KEY64. src/mlkem1024.uagl", KEY64, 0, run)
#elif defined(TGT_MLKEM_ENC)
static void run(const u8 *in, u8 *s) { *(volatile long *)(s + 1664) = mlkem1024_enc_derand(s, s + 1600, MLKEM_EK, in); }
T(32, "tamgarun: ML-KEM-1024 encaps (UAGL port)", "mlkem1024_enc_derand(fixed ek, m = input 32 B); fixed class: KEY32. src/mlkem1024.uagl", KEY32, run)
#elif defined(TGT_MLDSA_SIGN_SK)
/* 2026-12-03: the SIGNING KEY varies, rnd and mu are fixed (KEY32, MSG128). The witness input is limited to 4096 B and
 * setup runs once, so the key cannot be derived from xi outside the timed call; instead the input carries the secret key
 * material that fits: K (32 B) and s1, s2 (one byte per coefficient, 15*256 B). Each byte is mapped branch-free into
 * [0,4] (= eta - c) and packed into the sk image (FIPS 204 BitPack, 3 bits per coefficient); rho, tr and t0 stay those
 * of MLDSA_SK (setup copies it once). Fixed class: MLDSA_SIGN_SK_IN reproduces MLDSA_SK byte for byte (gen_fixed.py
 * asserts it). Random class: s1/s2/K random within range, t0 not matching them (signatures do not verify; the operation
 * sequence of _mldsa87_sign_core is the same). The rejection-loop count depends on the key, so whole-call counts can
 * differ between classes by loop count alone (as for MLDSA_SIGN with rnd). */
static void pack_eta3(u8 *o, const u8 *in, int n) { for (int i = 0; i < n; i += 8) { unsigned w = 0;
  for (int j = 0; j < 8; j++) { unsigned v = in[i + j] & 7u, m = 0u - (unsigned)(v >= 5u); __asm__("" : "+r"(m)); w |= (v - (5u & m)) << (3 * j); }
  o[3 * (i / 8)] = (u8)w; o[3 * (i / 8) + 1] = (u8)(w >> 8); o[3 * (i / 8) + 2] = (u8)(w >> 16); } }
static int setup(u8 *s) { for (int i = 0; i < 4896; i++) s[i] = MLDSA_SK[i]; return 0; }
static void run(const u8 *in, u8 *s) { for (int i = 0; i < 32; i++) s[32 + i] = in[i];
  pack_eta3(s + 128, in + 32, 15 * 256);
  *(volatile int *)(s + 9800) = mldsa87_sign_mu(s + 5120, MSG128, s, KEY32); }
TS(3872, 16384, "tamgarun: ML-DSA-87 sign (secret key)", "mldsa87_sign_mu(sk from input: K, s1, s2; rho/tr/t0 of MLDSA_SK; fixed mu, fixed rnd); fixed class = MLDSA_SK", MLDSA_SIGN_SK_IN, setup, run)
#elif defined(TGT_MLKEM_DEC_DK)
/* 2026-12-03: the DECAPSULATION KEY varies, ct is fixed (MLKEM_CT). Input = s_hat (1536 B) || z (32 B); the twelve-bit
 * s_hat coefficients are reduced branch-free into [0,q) and repacked into the dk image; ek, H(ek) stay those of MLKEM_DK,
 * so the H(ek) check (mlkem_check_sk) passes in both classes and dec runs to the end. Fixed class = MLKEM_DK (valid ct:
 * accept path); random class: other s_hat and z (re-encryption mismatch: implicit-reject path, selected by cmov). */
static void reduce12(u8 *o, const u8 *in, int nbytes) { for (int i = 0; i < nbytes; i += 3) {
  unsigned a = in[i] | (unsigned)(in[i + 1] & 15) << 8, b = in[i + 1] >> 4 | (unsigned)in[i + 2] << 4;
  unsigned ma = 0u - (unsigned)(a >= 3329u), mb = 0u - (unsigned)(b >= 3329u); __asm__("" : "+r"(ma), "+r"(mb));
  a -= 3329u & ma; b -= 3329u & mb; o[i] = (u8)a; o[i + 1] = (u8)(a >> 8 | b << 4); o[i + 2] = (u8)(b >> 4); } }
static int setup(u8 *s) { for (int i = 0; i < 3168; i++) s[i] = MLKEM_DK[i]; return 0; }
static void run(const u8 *in, u8 *s) { reduce12(s, in, 1536); for (int i = 0; i < 32; i++) s[3136 + i] = in[1536 + i];
  *(volatile long *)(s + 3300) = mlkem1024_dec(s + 3200, MLKEM_CT, s); }
TS(1568, 8192, "tamgarun: ML-KEM-1024 dec (secret dk)", "mlkem1024_dec(fixed ct, dk with s_hat||z = input; ek/H(ek) of MLKEM_DK); fixed class = MLKEM_DK (accept), random -> implicit reject. src/mlkem1024.uagl", MLKEM_DKSZ, setup, run)
#elif defined(TGT_MLKEM_CHECK_SK)
/* 2026-12-03: exported mlkem1024_check_sk on dk = input (3168 B): H(ek) recomputed and compared with the stored hash.
 * Fixed class MLKEM_DK passes the check; random class fails it (both compute the full hash and compare). */
static void run(const u8 *in, u8 *s) { *(volatile long *)s = mlkem1024_check_sk(in); }
T(3168, "tamgarun: ML-KEM-1024 check_sk (UAGL port)", "mlkem1024_check_sk(dk = input); fixed class MLKEM_DK (passes), random class fails the H(ek) check. src/mlkem1024.uagl", MLKEM_DK, run)
#elif defined(TGT_AESGCM0)
/* 2026-12-03: the non-AAD entry point aes256_gcm_encrypt is a separate implementation from the _aad variant */
static void run(const u8 *in, u8 *s) { *(volatile int *)(s + 1024) = aes256_gcm_encrypt(s, s + 256, in, MSG128, MSG128, 128); }
T(32, "tamgarun: AES-256-GCM encrypt (no AAD entry)", "aes256_gcm_encrypt(key=input, 128 B fixed plaintext/IV); fixed class: key KEY32", KEY32, run)
#elif defined(TGT_AESGCM0_TAGCMP)
/* 2026-12-03: tag compare of the non-AAD aes256_gcm_decrypt (same design as AESGCM_TAGCMP: both classes reject) */
static const u8 TAGFLIP16[16] = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1};
static int setup(u8 *s) { return aes256_gcm_encrypt(s, s + 256, KEY32, MSG128, MSG128, 128) == 0 ? 0 : 1; }
static void run(const u8 *in, u8 *s) { for (int i = 0; i < 16; i++) s[384 + i] = s[256 + i] ^ in[i];
  *(volatile int *)(s + 1024) = aes256_gcm_decrypt(s + 512, KEY32, MSG128, s, 128, s + 384); }
TS(16, 4096, "tamgarun: AES-256-GCM tag compare, no AAD entry (reject)", "aes256_gcm_decrypt with tag = valid XOR input; fixed class: last byte differs only; random: all bytes differ; both reject", TAGFLIP16, setup, run)
#elif defined(TGT_X25519_DH)
/* 2026-12-03: shared-secret computation: secret scalar = input, u = RFC 7748 section 6.1 Bob's public key (not the base point) */
static void run(const u8 *in, u8 *s) { x25519(s, in, X25519_U_RFC7748); }
T(32, "tamgarun: X25519 shared secret", "x25519(scalar=input, u = RFC 7748 6.1 Bob public key); fixed class: scalar KEY32", KEY32, run)
#elif defined(TGT_MLKEM512_KEYGEN) || defined(TGT_MLKEM768_KEYGEN)
#ifdef TGT_MLKEM512_KEYGEN
#define KG mlkem512_keypair_derand
#define KNM "512"
#define EKL 800
#else
#define KG mlkem768_keypair_derand
#define KNM "768"
#define EKL 1184
#endif
static void run(const u8 *in, u8 *s) { *(volatile long *)(s + 4800) = KG(s, s + EKL, in); }
TS(64, 8192, "tamgarun: ML-KEM-" KNM " keygen (UAGL port)", "mlkem" KNM "_keypair_derand(coins d||z = input 64 B); fixed class: KEY64. src/mlkem1024.uagl", KEY64, 0, run)
#elif defined(TGT_MLKEM512_ENC) || defined(TGT_MLKEM768_ENC)
#ifdef TGT_MLKEM512_ENC
#define EN mlkem512_enc_derand
#define KNM "512"
#define EK MLKEM512_EK
#else
#define EN mlkem768_enc_derand
#define KNM "768"
#define EK MLKEM768_EK
#endif
static void run(const u8 *in, u8 *s) { *(volatile long *)(s + 1664) = EN(s, s + 1600, EK, in); }
T(32, "tamgarun: ML-KEM-" KNM " encaps (UAGL port)", "mlkem" KNM "_enc_derand(fixed ek, m = input 32 B); fixed class: KEY32. src/mlkem1024.uagl", KEY32, run)
#elif defined(TGT_MLKEM512_DEC) || defined(TGT_MLKEM768_DEC)
#ifdef TGT_MLKEM512_DEC
#define DE mlkem512_dec
#define KNM "512"
#define DK MLKEM512_DK
#define CT MLKEM512_CT
#define CTL 768
#else
#define DE mlkem768_dec
#define KNM "768"
#define DK MLKEM768_DK
#define CT MLKEM768_CT
#define CTL 1088
#endif
static void run(const u8 *in, u8 *s) { *(volatile long *)(s + 64) = DE(s, in, DK); }
T(CTL, "tamgarun: ML-KEM-" KNM " dec (UAGL port)", "mlkem" KNM "_dec(fixed dk, ct=input); fixed class valid ct, random class -> implicit reject. src/mlkem1024.uagl", CT, run)
#else
#error "define one TGT_*"
#endif
