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
/* input bytes -> ML-DSA-87 coefficients with masks only (no division, no branch): 23-bit values, below 2^23 */
static void coeffs(int *c, const u8 *in) { for (int i = 0; i < 256; i++) c[i] = (int)((in[4*i] | in[4*i+1] << 8 | (unsigned)in[4*i+2] << 16) & 0x7FFFFF); }
static u8 ZERO1024[1024];
static const u8 U9[32] = {9};
#define T(len, nm, ds, fx, fn) struct eecct_target_v1 eecct_target = { EECCT_MAGIC, EECCT_ABI, len, 4096, 0, nm, ds, fx, 0, fn };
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
#else
#error "define one TGT_*"
#endif
