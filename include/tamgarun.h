/*
UAGL ─ tamgarun.h

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

/* tamgarun.h -- C interface to libtamgarun.a (UAGL primitives, AArch64)
 *
 * Generated from the UAGL source.
 *   source  src/primitives.uagl   sha256 f0ba070c80b2952a26ac4cbf7144223c3ac2887b6e1c3c6a675f210fc166e67f
 *   library build/libtamgarun.a, made by rebuild.sh
 *   361 functions: 54 documented public entry points,
 *   293 low-level, 14 debug (behind TAMGARUN_DEBUG).
 *
 * READ FIRST
 *  1. AArch64 only. The library is AArch64 machine code (AAPCS64: arguments in x0..x7,
 *     result in x0, no use of x18, only PC-relative relocations, so static-PIE is fine).
 *  2. Narrow integer arguments are declared 64-bit on purpose. The library keeps x0..x7
 *     whole and does not zero- or sign-extend a 32-bit argument (the source says so at
 *     crypto_sign). A uint64_t/int64_t parameter makes the C compiler pass a clean
 *     register. The real width is given after each declaration (u32, s32, u8); the value
 *     must fit in it.
 *  3. Verify conventions differ: ed25519_verify returns 1 = valid, 0 = invalid.
 *     crypto_verify, mldsa87_*verify*, mldsa65_verify_mu return 0 = valid, negative = invalid.
 *  4. One call at a time. ML-DSA works in global buffers (_sign_*, _vfy_*, _dsa_*), and
 *     SHA-256/512 write their K tables on every call: hold one lock around the library, or
 *     call it from one thread.
 *  5. All buffers are caller-allocated; sizes are the KP_* constants below.
 *  6. Symbol names are global and short (ntt, freeze, poly_add, ...): they can clash with
 *     other libraries in the same link.
 *  7. The signing functions take a secret key that the key generation functions made.
 */
#ifndef TAMGARUN_H
#define TAMGARUN_H

#include <stdint.h>
#include <stddef.h>

#if !defined(__aarch64__)
#error "libtamgarun.a is AArch64 machine code; build for aarch64"
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ---- sizes (values from the UAGL source; the library exports the same names as data) ---- */
#define KP_SHA256_BYTES 32
#define KP_SHA512_BYTES 64
#define KP_X25519_BYTES 32
#define KP_ED25519_SEED_BYTES 32
#define KP_ED25519_PK_BYTES 32
#define KP_ED25519_SIG_BYTES 64
#define KP_AES256_KEY_BYTES 32
#define KP_GCM_IV_BYTES 12
#define KP_GCM_TAG_BYTES 16
#define KP_CHACHA20_KEY_BYTES 32
#define KP_CHACHA20_NONCE_BYTES 12
#define KP_POLY1305_TAG_BYTES 16
#define KP_HKDF_SHA256_HASHLEN             32   /* HKDF_SHA256_HASHLEN, U32 */
#define KP_HKDF_SHA256_MAX_OKM             8160   /* HKDF_SHA256_MAX_OKM, U32 */
#define KP_SHAKE128_RATE                   168   /* SHAKE128_RATE, U32 */
#define KP_SHAKE256_RATE                   136   /* SHAKE256_RATE, U32 */
#define KP_MLKEM_SYMBYTES                  32   /* MLKEM_SYMBYTES, INT64 */
#define KP_MLKEM_SSBYTES                   32   /* MLKEM_SSBYTES, INT64 */
#define KP_MLKEM_KEYPAIRCOINBYTES          64   /* MLKEM_KEYPAIRCOINBYTES, INT64 */
#define KP_MLKEM_ENCCOINBYTES              32   /* MLKEM_ENCCOINBYTES, INT64 */
#define KP_MLKEM512_PUBLICKEYBYTES         800   /* MLKEM512_PUBLICKEYBYTES, INT64 */
#define KP_MLKEM512_SECRETKEYBYTES         1632   /* MLKEM512_SECRETKEYBYTES, INT64 */
#define KP_MLKEM512_CIPHERTEXTBYTES        768   /* MLKEM512_CIPHERTEXTBYTES, INT64 */
#define KP_MLKEM768_PUBLICKEYBYTES         1184   /* MLKEM768_PUBLICKEYBYTES, INT64 */
#define KP_MLKEM768_SECRETKEYBYTES         2400   /* MLKEM768_SECRETKEYBYTES, INT64 */
#define KP_MLKEM768_CIPHERTEXTBYTES        1088   /* MLKEM768_CIPHERTEXTBYTES, INT64 */
#define KP_MLKEM1024_PUBLICKEYBYTES        1568   /* MLKEM1024_PUBLICKEYBYTES, INT64 */
#define KP_MLKEM1024_SECRETKEYBYTES        3168   /* MLKEM1024_SECRETKEYBYTES, INT64 */
#define KP_MLKEM1024_CIPHERTEXTBYTES       1568   /* MLKEM1024_CIPHERTEXTBYTES, INT64 */
#define KP_SEEDBYTES                       32   /* SEEDBYTES, INT32 */
#define KP_RNDBYTES                        32   /* RNDBYTES, INT32 */
#define KP_CRHBYTES                        64   /* CRHBYTES, INT32 */
#define KP_TRBYTES                         64   /* TRBYTES, INT32 */
#define KP_MLDSA87_PUBLICKEYBYTES          2592   /* CRYPTO_PUBLICKEYBYTES, INT32 */
#define KP_MLDSA87_SECRETKEYBYTES          4896   /* CRYPTO_SECRETKEYBYTES, INT32 */
#define KP_MLDSA87_BYTES                   4627   /* CRYPTO_BYTES, INT32 */
#define KP_MLDSA65_PUBLICKEYBYTES          1952   /* mldsa65_CRYPTO_PUBLICKEYBYTES, INT32 */
#define KP_MLDSA65_SECRETKEYBYTES          4032   /* mldsa65_CRYPTO_SECRETKEYBYTES, INT32 */
#define KP_MLDSA65_BYTES                   3309   /* mldsa65_CRYPTO_BYTES, INT32 */

/* ---- state types (natural C layout; offsets checked against the machine code) ---- */
typedef struct { uint64_t h[8]; uint8_t buf[64]; uint32_t buf_len; uint64_t total_len; } kp_Sha256State;
typedef struct { uint64_t h[8]; uint8_t buf[128]; uint32_t buf_len; uint64_t total_len_lo; uint64_t total_len_hi; } kp_Sha512State;
typedef struct { uint64_t l[10]; } kp_Fe;
typedef struct { uint8_t bytes[240]; } kp_AES256RoundKeys;
typedef struct { uint8_t bytes[16]; } kp_AESBlock;
typedef struct { int32_t X[10], Y[10], Z[10], T[10]; } kp_Ge_p3;
typedef struct { int32_t X[10], Y[10], Z[10], T[10]; } kp_Ge_p1p1;
typedef struct { int32_t yplusx[10], yminusx[10], xy2d[10]; } kp_Ge_precomp;
typedef struct { uint64_t lanes[25]; } kp_KeccakState;
typedef struct { kp_KeccakState kec; uint8_t buf[168]; uint32_t buf_pos, squeezing, squeeze_pos; } kp_Shake128State;
typedef struct { kp_KeccakState kec; uint8_t buf[136]; uint32_t buf_pos, squeezing, squeeze_pos; } kp_Shake256State;
typedef struct { int32_t coeffs[256]; } kp_Poly;
typedef struct { kp_Poly vec[7]; } kp_Polyvecl;
typedef struct { kp_Poly vec[8]; } kp_Polyveck;
typedef struct { int32_t coeffs[256]; } kp_mldsa65_Poly;
typedef struct { kp_mldsa65_Poly vec[5]; } kp_mldsa65_Polyvecl;
typedef struct { kp_mldsa65_Poly vec[6]; } kp_mldsa65_Polyveck;
typedef struct { uint32_t words[16]; } kp_ChaChaState;
typedef struct { uint64_t r[5]; uint64_t r5[4]; uint64_t acc[5]; uint32_t s_word[4]; } kp_Poly1305State;
#if defined(__cplusplus) && __cplusplus >= 201103L
#define KP_ASSERT(c, m) static_assert(c, m)
#elif defined(__cplusplus)
#define KP_ASSERT(c, m) typedef int kp_assert_unused
#else
#define KP_ASSERT(c, m) _Static_assert(c, m)
#endif
KP_ASSERT(offsetof(kp_Sha256State, buf_len) == 0x80 && offsetof(kp_Sha256State, total_len) == 0x88, "Sha256State layout");
KP_ASSERT(offsetof(kp_Sha512State, buf_len) == 0xc0 && offsetof(kp_Sha512State, total_len_hi) == 0xd0, "Sha512State layout");
KP_ASSERT(offsetof(kp_Shake256State, buf_pos) == 0x150, "Shake256State layout");

/* The owner's public key, 32 bytes, a constant of the source. */
extern const uint8_t kral_public_key[32];

/* ==== SHA256 ================================================================ */
/* out[32] = SHA-256(msg[0..mlen)). */
void sha256(uint8_t *out, uint8_t *msg, uint64_t mlen);   /* mlen:u32 */
/* low-level (8) */
void sha256_k_init(void);
uint64_t sha256_rotr(uint64_t x, uint64_t n);   /* n:u32 */
uint64_t sha256_load32_be(uint8_t *src);
void sha256_store32_be(uint8_t *dst, uint64_t u);
void sha256_init(kp_Sha256State *st);
void sha256_compress(kp_Sha256State *st, uint8_t *block);
void sha256_update(kp_Sha256State *st, uint8_t *msg, uint64_t mlen);   /* mlen:u32 */
void sha256_final(kp_Sha256State *st, uint8_t *out);

/* ==== HMAC_SHA256 =========================================================== */
/* out[32] = HMAC-SHA256(key, msg). Any key and message length. */
void hmac_sha256(uint8_t *out, uint8_t *key, uint64_t keylen, uint8_t *msg, uint64_t mlen);   /* keylen:u32, mlen:u32 */
/* low-level (3) */
void hmac256_prepare(uint8_t *key, uint64_t keylen, uint8_t *kipad, uint8_t *kopad);   /* keylen:u32 */
void hmac256_begin(kp_Sha256State *inner, uint8_t *kipad);
void hmac256_finish(uint8_t *out, kp_Sha256State *inner, uint8_t *kopad);

/* ==== HKDF_SHA256 =========================================================== */
/* prk[32] = HKDF-Extract(salt, ikm). Empty salt means 32 zero bytes (RFC 5869 2.2). */
void hkdf_sha256_extract(uint8_t *prk, uint8_t *salt, uint64_t saltlen, uint8_t *ikm, uint64_t ikmlen);   /* saltlen:u32, ikmlen:u32 */
/* okm[okmlen] = HKDF-Expand(prk[32], info). Returns 0, or -1 if okmlen > 8160. */
int32_t hkdf_sha256_expand(uint8_t *okm, uint64_t okmlen, uint8_t *prk, uint8_t *info, uint64_t infolen);   /* okmlen:u32, infolen:u32 */
/* okm[okmlen] = HKDF(salt, ikm, info). Returns 0, or -1 if okmlen > 8160. */
int32_t hkdf_sha256(uint8_t *okm, uint64_t okmlen, uint8_t *salt, uint64_t saltlen, uint8_t *ikm, uint64_t ikmlen, uint8_t *info, uint64_t infolen);   /* okmlen:u32, saltlen:u32, ikmlen:u32, infolen:u32 */

/* ==== X25519 ================================================================ */
/* out[32] = X25519(scalar[32], u_coord[32]) (RFC 7748). Use u = 9 for the public key. */
void x25519(uint8_t *out, uint8_t *scalar, uint8_t *u_coord);
/* low-level (14) */
void x25519_fe_zero(kp_Fe *h);
void x25519_fe_one(kp_Fe *h);
void x25519_fe_copy(kp_Fe *h, kp_Fe *f);
void x25519_fe_cswap(uint64_t swap, kp_Fe *f, kp_Fe *g);
void x25519_fe_add(kp_Fe *h, kp_Fe *f, kp_Fe *g);
void x25519_fe_sub(kp_Fe *h, kp_Fe *f, kp_Fe *g);
void x25519_fe_reduce(kp_Fe *h);
void x25519_fe_carry(kp_Fe *h);
void x25519_fe_mul(kp_Fe *h, kp_Fe *f, kp_Fe *g);
void x25519_fe_sqr(kp_Fe *h, kp_Fe *f);
void x25519_fe_mul121665(kp_Fe *h, kp_Fe *f);
void x25519_fe_invert(kp_Fe *out, kp_Fe *z);
void x25519_fe_frombytes(kp_Fe *h, uint8_t *s);
void x25519_fe_tobytes(uint8_t *s, kp_Fe *h);
#ifdef TAMGARUN_DEBUG
void x25519_debug_rt(uint8_t *out, uint8_t *u_coord);
void x25519_debug_mul(uint8_t *out, uint8_t *a_bytes, uint8_t *b_bytes);
void x25519_debug_sub(uint8_t *out, uint8_t *a_bytes, uint8_t *b_bytes);
void x25519_debug_mul121665(uint8_t *out, uint8_t *a_bytes);
void x25519_debug_mul_inplace(uint8_t *out, uint8_t *u_bytes);
void x25519_debug_one_mul(uint8_t *out, uint8_t *u_bytes);
void x25519_debug_mul_inv(uint8_t *out, uint8_t *u_bytes);
void x25519_debug_u_sqr(uint8_t *out, uint8_t *u_bytes);
void x25519_debug_2u_sqr(uint8_t *out, uint8_t *u_bytes);
void x25519_debug_cswap(uint8_t *out, uint8_t *a_bytes, uint8_t *b_bytes, uint64_t swap_byte);
void x25519_debug_invert(uint8_t *out, uint8_t *a_bytes);
void x25519_dump_state(uint8_t *out_x2, uint8_t *out_z2, uint8_t *out_x3, uint8_t *out_z3, uint8_t *out_x1, uint8_t *scalar, uint8_t *u_coord, uint64_t n_iters);   /* n_iters:u32 */
#endif

/* ==== AES256_GCM ============================================================ */
/* AES-256-GCM, no AAD. key[32], iv[12], tag[16] out, ciphertext[pt_len] out. Returns 0. */
int32_t aes256_gcm_encrypt(uint8_t *ciphertext, uint8_t *tag, uint8_t *key, uint8_t *iv, uint8_t *plaintext, uint64_t pt_len);   /* pt_len:u32 */
/* AES-256-GCM with AAD. key[32], iv[12], tag[16] out, ciphertext[pt_len] out. Returns 0. */
int32_t aes256_gcm_encrypt_aad(uint8_t *ciphertext, uint8_t *tag, uint8_t *key, uint8_t *iv, uint8_t *plaintext, uint64_t pt_len, uint8_t *aad, uint64_t aad_len);   /* pt_len:u32, aad_len:u32 */
/* AES-256-GCM with AAD. Returns 0 on a valid tag, -1 on a bad tag. */
int32_t aes256_gcm_decrypt_aad(uint8_t *plaintext, uint8_t *key, uint8_t *iv, uint8_t *ciphertext, uint64_t ct_len, uint8_t *aad, uint64_t aad_len, uint8_t *tag);   /* ct_len:u32, aad_len:u32 */
/* AES-256-GCM, no AAD. Returns 0 on a valid tag, -1 on a bad tag. */
int32_t aes256_gcm_decrypt(uint8_t *plaintext, uint8_t *key, uint8_t *iv, uint8_t *ciphertext, uint64_t ct_len, uint8_t *tag);   /* ct_len:u32 */
/* low-level (8) */
void aes256_key_schedule(kp_AES256RoundKeys *rk, uint8_t *key);
uint8_t aes_sbox_bs(uint64_t b);   /* b:u8 */
uint8_t aes_xtime(uint64_t b);   /* b:u8 */
void aes256_sub_bytes(kp_AESBlock *state);
void aes256_shift_rows(kp_AESBlock *state);
void aes256_mix_columns(kp_AESBlock *state);
void aes256_encrypt_block(kp_AESBlock *out, kp_AESBlock *inp, kp_AES256RoundKeys *rk);
void ghash_mul(kp_AESBlock *result, kp_AESBlock *x, kp_AESBlock *y);

/* ==== SHA512, ED25519 ======================================================= */
/* out[64] = SHA-512(msg[0..mlen)). */
void sha512(uint8_t *out, uint8_t *msg, uint64_t mlen);   /* mlen:u32 */
/* Same as sha512 with arguments in the order (msg, mlen, out). */
void sha512_oneshot(uint8_t *msg, uint64_t mlen, uint8_t *out);   /* mlen:u32 */
/* pk[32] from the 32-byte secret seed sk[32] (RFC 8032). Note the order: (sk, pk). */
void ed25519_publickey(uint8_t *sk, uint8_t *pk);
/* sig[64] = Ed25519 signature of msg with seed sk[32] and its public key pk[32]. Returns 0. pk is not checked against sk: a wrong pk gives an invalid signature. */
int32_t ed25519_sign(uint8_t *sig, uint8_t *msg, uint64_t mlen, uint8_t *sk, uint8_t *pk);   /* mlen:u32 */
/* Strict RFC 8032 verification. Returns 1 = VALID, 0 = INVALID (the opposite convention of ML-DSA, see the warning at the top). */
int32_t ed25519_verify(uint8_t *sig, uint8_t *msg, uint64_t mlen, uint8_t *pk);   /* mlen:u32 */
/* Built-in Ed25519 self-test. 1 = every check passed, 0 = one failed. */
int32_t ed25519_selftest(void);
/* low-level (42) */
uint64_t sha512_rotr(uint64_t x, uint64_t n);   /* n:u32 */
void sha512_k_init(void);
uint64_t load64_be(uint8_t *src);
void store64_be(uint8_t *dst, uint64_t u);
void sha512_init(kp_Sha512State *st);
void sha512_compress(kp_Sha512State *st, uint8_t *block);
void sha512_update(kp_Sha512State *st, uint8_t *msg, uint64_t mlen);   /* mlen:u32 */
void sha512_final(kp_Sha512State *st, uint8_t *out);
void _e3_memset(uint8_t *p, uint64_t v, uint64_t n);   /* v:u8, n:u32 */
int32_t _e3_memcmp(uint8_t *a, uint8_t *b, uint64_t n);   /* n:u32 */
void _e3_memcpy(uint8_t *dst, uint8_t *src, uint64_t n);   /* n:u32 */
int64_t load_3(uint8_t *in);
int64_t load_4(uint8_t *in);
void fe_frombytes(int32_t *h, uint8_t *s);
void fe_tobytes(uint8_t *s, int32_t *h);
void fe_copy(int32_t *h, int32_t *f);
void fe_0(int32_t *h);
void fe_1(int32_t *h);
void fe_add(int32_t *h, int32_t *f, int32_t *g);
void fe_sub(int32_t *h, int32_t *f, int32_t *g);
void fe_neg(int32_t *h, int32_t *f);
void fe_cmov(int32_t *f, int32_t *g, uint64_t b);   /* b:u32 */
void fe_mul(int32_t *h, int32_t *f, int32_t *g);
void fe_sq(int32_t *h, int32_t *f);
void fe_sq2(int32_t *h, int32_t *f);
void fe_mul121666(int32_t *h, int32_t *f);
void fe_invert(int32_t *out, int32_t *z);
int32_t fe_isnonzero(int32_t *f);
int32_t fe_isnegative(int32_t *f);
void fe_pow22523(int32_t *out, int32_t *z);
void ge_p3_0(kp_Ge_p3 *h);
void ge_p1p1_to_p3(kp_Ge_p3 *r, kp_Ge_p1p1 *p);
void ge_add(kp_Ge_p1p1 *r, kp_Ge_p3 *p, kp_Ge_p3 *q);
void ge_madd(kp_Ge_p1p1 *r, kp_Ge_p3 *p, kp_Ge_precomp *q);
void ge_double(kp_Ge_p1p1 *r, kp_Ge_p3 *p);
void ge_p3_tobytes(uint8_t *s, kp_Ge_p3 *h);
int32_t ge_frombytes_negate_vartime(kp_Ge_p3 *h, uint8_t *s);
void ge_scalarmult(kp_Ge_p3 *r, uint8_t *a, kp_Ge_p3 *A);
void ge_scalarmult_base(kp_Ge_p3 *r, uint8_t *a);
void sc_mod512(uint8_t *out, uint8_t *in);
void sc_reduce(uint8_t *s);
void sc_muladd(uint8_t *s, uint8_t *a, uint8_t *b, uint8_t *c);

/* ==== KECCAK ================================================================ */
/* low-level (9) */
uint64_t rol64(uint64_t a, uint64_t n);   /* n:u32 */
void keccak_state_init(kp_KeccakState *s);
void keccak_f1600(kp_KeccakState *s);
uint64_t load64_le(uint8_t *src);
void store64_le(uint8_t *dst, uint64_t u);
void keccak_absorb_block(kp_KeccakState *s, uint8_t *block, uint64_t rate);   /* rate:u32 */
void keccak_squeeze_block(kp_KeccakState *s, uint8_t *out, uint64_t rate);   /* rate:u32 */
uint32_t keccak_xof_absorb(kp_KeccakState *s, uint8_t *buf, uint64_t buf_pos, uint64_t rate, uint8_t *data, uint64_t len);   /* buf_pos:u32, rate:u32, len:u32 */
void keccak_xof_finalize(kp_KeccakState *s, uint8_t *buf, uint64_t buf_pos, uint64_t rate);   /* buf_pos:u32, rate:u32 */

/* ==== SHAKE128 ============================================================== */
/* low-level (4) */
void shake128_init(kp_Shake128State *s);
void shake128_absorb(kp_Shake128State *s, uint8_t *data, uint64_t len);   /* len:u32 */
void shake128_finalize(kp_Shake128State *s);
void shake128_squeezeblock(kp_Shake128State *s, uint8_t *out);

/* ==== SHAKE256 ============================================================== */
/* out[outlen] = SHAKE256(in[0..inlen)). */
void shake256(uint8_t *out, uint64_t outlen, uint8_t *in, uint64_t inlen);   /* outlen:u32, inlen:u32 */
/* low-level (4) */
void shake256_init(kp_Shake256State *s);
void shake256_absorb(kp_Shake256State *s, uint8_t *data, uint64_t len);   /* len:u32 */
void shake256_finalize(kp_Shake256State *s);
void shake256_squeeze(kp_Shake256State *s, uint8_t *out, uint64_t outlen);   /* outlen:u32 */

/* ==== DILITHIUM_REDUCE ====================================================== */
/* low-level (4) */
int32_t montgomery_reduce(int64_t a);
int32_t reduce32(int64_t a);   /* a:s32 */
int32_t caddq(int64_t a);   /* a:s32 */
int32_t freeze(int64_t a);   /* a:s32 */

/* ==== DILITHIUM_NTT ========================================================= */
/* low-level (2) */
void ntt(int32_t *a);
void invntt_tomont(int32_t *a);

/* ==== DILITHIUM_POLY ======================================================== */
/* low-level (10) */
void poly_zero(kp_Poly *p);
void poly_copy(kp_Poly *c, kp_Poly *a);
void poly_add(kp_Poly *c, kp_Poly *a, kp_Poly *b);
void poly_sub(kp_Poly *c, kp_Poly *a, kp_Poly *b);
void poly_shiftl(kp_Poly *a);
void poly_ntt(kp_Poly *a);
void poly_invntt_tomont(kp_Poly *a);
void poly_pointwise_montgomery(kp_Poly *c, kp_Poly *a, kp_Poly *b);
void poly_reduce(kp_Poly *a);
void poly_caddq(kp_Poly *a);

/* ==== DILITHIUM_SAMPLE ====================================================== */
/* low-level (9) */
void stream128_init(kp_Shake128State *s, uint8_t *seed, uint64_t nonce);   /* nonce:u32 */
void stream256_init(kp_Shake256State *s, uint8_t *seed, uint64_t seedlen, uint64_t nonce);   /* seedlen:u32, nonce:u32 */
uint32_t rej_uniform(int32_t *a, uint64_t len, uint8_t *buf, uint64_t buflen);   /* len:u32, buflen:u32 */
void poly_uniform(kp_Poly *a, uint8_t *seed, uint64_t nonce);   /* nonce:u32 */
uint32_t rej_eta(int32_t *a, uint64_t len, uint8_t *buf, uint64_t buflen);   /* len:u32, buflen:u32 */
void poly_uniform_eta(kp_Poly *a, uint8_t *seed, uint64_t nonce);   /* nonce:u32 */
void polyz_unpack(kp_Poly *r, uint8_t *a);
void poly_uniform_gamma1(kp_Poly *a, uint8_t *seed, uint64_t nonce);   /* nonce:u32 */
void poly_challenge(kp_Poly *c, uint8_t *seed);

/* ==== DILITHIUM_PACK ======================================================== */
/* low-level (40) */
void polyt1_pack(uint8_t *r, kp_Poly *a);
void polyt1_unpack(kp_Poly *r, uint8_t *a);
void polyt0_pack(uint8_t *r, kp_Poly *a);
void polyt0_unpack(kp_Poly *r, uint8_t *a);
void polyeta_pack(uint8_t *r, kp_Poly *a);
void polyeta_unpack(kp_Poly *r, uint8_t *a);
void polyz_pack(uint8_t *r, kp_Poly *a);
void polyw1_pack(uint8_t *r, kp_Poly *a);
void polyveck_add(kp_Polyveck *c, kp_Polyveck *a, kp_Polyveck *b);
void polyveck_sub(kp_Polyveck *c, kp_Polyveck *a, kp_Polyveck *b);
void polyvecl_add(kp_Polyvecl *c, kp_Polyvecl *a, kp_Polyvecl *b);
void polyveck_reduce(kp_Polyveck *a);
void polyvecl_reduce(kp_Polyvecl *a);
void polyveck_caddq(kp_Polyveck *a);
void polyveck_shiftl(kp_Polyveck *a);
void polyveck_ntt(kp_Polyveck *a);
void polyvecl_ntt(kp_Polyvecl *a);
void polyveck_invntt_tomont(kp_Polyveck *a);
void polyvecl_invntt_tomont(kp_Polyvecl *a);
void polyvecl_pointwise_acc_montgomery(kp_Poly *c, kp_Polyvecl *u, kp_Polyvecl *v);
void polyveck_pack_w1(uint8_t *r, kp_Polyveck *w1);
void polyveck_decompose(kp_Polyveck *v1, kp_Polyveck *v0, kp_Polyveck *v);
int32_t polyvecl_chknorm(kp_Polyvecl *v, int64_t B);   /* B:s32 */
int32_t polyveck_chknorm(kp_Polyveck *v, int64_t B);   /* B:s32 */
int32_t polyveck_make_hint(kp_Polyveck *h, kp_Polyveck *v0, kp_Polyveck *v1);
void polyveck_use_hint(kp_Polyveck *w, kp_Polyveck *v, kp_Polyveck *h);
void pack_h(uint8_t *r, kp_Polyveck *h);
void power2round(int32_t *a0, int32_t *a1, int64_t a);   /* a:s32 */
void decompose(int32_t *a0, int32_t *a1, int64_t a);   /* a:s32 */
uint32_t make_hint(int64_t z, int64_t r);   /* z:s32, r:s32 */
int32_t use_hint(int64_t a, uint64_t hint);   /* a:s32, hint:u32 */
int32_t poly_chknorm(kp_Poly *a, int64_t B);   /* B:s32 */
void poly_decompose(kp_Poly *a1, kp_Poly *a0, kp_Poly *a);
void poly_power2round(kp_Poly *a1, kp_Poly *a0, kp_Poly *a);
uint32_t poly_make_hint(kp_Poly *h, kp_Poly *a0, kp_Poly *a1);
void poly_use_hint(kp_Poly *b, kp_Poly *a, kp_Poly *h);
void pack_pk(uint8_t *pk, uint8_t *rho, kp_Polyveck *t1);
void unpack_pk(uint8_t *rho, kp_Polyveck *t1, uint8_t *pk);
void pack_sk(uint8_t *sk, uint8_t *rho, uint8_t *K_seed, uint8_t *tr, kp_Polyveck *t0, kp_Polyvecl *s1, kp_Polyveck *s2);
void unpack_sk(uint8_t *rho, uint8_t *K_seed, uint8_t *tr, kp_Polyveck *t0, kp_Polyvecl *s1, kp_Polyveck *s2, uint8_t *sk);

/* ==== DILITHIUM_KEYGEN ====================================================== */
/* ML-DSA-87 KeyGen from a 32-byte seed xi: pk[2592], sk[4896]. */
void crypto_sign_keypair(uint8_t *pk, uint8_t *sk, uint8_t *xi);
#ifdef TAMGARUN_DEBUG
void _dbg_keygen_step4(uint8_t *rho, uint8_t *rho_prime);
#endif

/* ==== DILITHIUM_SIGN ======================================================== */
/* ML-DSA-87 Sign (FIPS 204 Alg. 2) with empty context. sig[4627] out, rnd[32] (zeros = deterministic). Returns 0. */
int32_t crypto_sign(uint8_t *sig, uint8_t *m, uint64_t mlen, uint8_t *sk, uint8_t *rnd);   /* mlen:u32 */
/* low-level (2) */
void _mldsa87_mu(uint8_t *out, uint8_t *tr, uint8_t *hdr, uint64_t hdrlen, uint8_t *ctx, uint64_t ctxlen, uint8_t *m, uint64_t mlen);
int32_t _mldsa87_sign_core(uint8_t *sig, uint8_t *sk, uint8_t *rnd);

/* ==== DILITHIUM_VERIFY ====================================================== */
/* ML-DSA-87 Verify with empty context. Returns 0 = VALID, negative = INVALID. */
int32_t crypto_verify(uint8_t *sig, uint64_t siglen, uint8_t *m, uint64_t mlen, uint8_t *pk);   /* siglen:u32, mlen:u32 */
/* low-level (2) */
int32_t _vfy_unpack_h(kp_Polyveck *h, uint8_t *src);
int32_t _mldsa87_verify_core(uint8_t *sig, uint64_t siglen, uint8_t *pk);

/* ==== MLDSA87_FIPS204_API =================================================== */
/* ML-DSA.Sign_internal (Alg. 7) on M' given verbatim. */
int32_t mldsa87_sign_internal(uint8_t *sig, uint8_t *mp, uint64_t mplen, uint8_t *sk, uint8_t *rnd);
/* ML-DSA-87 Sign with context ctx (ctxlen <= 255). Returns 0, -1 on bad lengths. */
int32_t mldsa87_sign_ctx(uint8_t *sig, uint8_t *m, uint64_t mlen, uint8_t *ctx, uint64_t ctxlen, uint8_t *sk, uint8_t *rnd);
/* External-mu signing: mu[64] = H(H(pk) || M', 64) supplied by the caller. */
int32_t mldsa87_sign_mu(uint8_t *sig, uint8_t *mu, uint8_t *sk, uint8_t *rnd);
/* HashML-DSA.Sign (Alg. 4) with SHA-512 computed inside. */
int32_t mldsa87_hash_sign_sha512(uint8_t *sig, uint8_t *m, uint64_t mlen, uint8_t *ctx, uint64_t ctxlen, uint8_t *sk, uint8_t *rnd);
/* HashML-DSA.Sign with oidph = DER(OID) || PH(M) supplied by the caller. */
int32_t mldsa87_prehash_sign(uint8_t *sig, uint8_t *oidph, uint64_t oidphlen, uint8_t *ctx, uint64_t ctxlen, uint8_t *sk, uint8_t *rnd);
/* ML-DSA.Verify_internal (Alg. 8) on M' given verbatim. 0 = VALID. */
int32_t mldsa87_verify_internal(uint8_t *sig, uint64_t siglen, uint8_t *mp, uint64_t mplen, uint8_t *pk);
/* ML-DSA-87 Verify with context. Returns 0 = VALID, negative = INVALID. */
int32_t mldsa87_verify_ctx(uint8_t *sig, uint64_t siglen, uint8_t *m, uint64_t mlen, uint8_t *ctx, uint64_t ctxlen, uint8_t *pk);
/* External-mu verification. 0 = VALID. */
int32_t mldsa87_verify_mu(uint8_t *sig, uint64_t siglen, uint8_t *mu, uint8_t *pk);
/* HashML-DSA.Verify (Alg. 5) with SHA-512 computed inside. 0 = VALID. */
int32_t mldsa87_hash_verify_sha512(uint8_t *sig, uint64_t siglen, uint8_t *m, uint64_t mlen, uint8_t *ctx, uint64_t ctxlen, uint8_t *pk);
/* HashML-DSA.Verify with oidph supplied by the caller. 0 = VALID. */
int32_t mldsa87_prehash_verify(uint8_t *sig, uint64_t siglen, uint8_t *oidph, uint64_t oidphlen, uint8_t *ctx, uint64_t ctxlen, uint8_t *pk);
/* low-level (1) */
void _mldsa87_sha512_oidph(uint8_t *m, uint64_t mlen);

/* ==== MLDSA65_REDUCE ======================================================== */
/* low-level (4) */
int32_t mldsa65_montgomery_reduce(int64_t a);
int32_t mldsa65_reduce32(int64_t a);   /* a:s32 */
int32_t mldsa65_caddq(int64_t a);   /* a:s32 */
int32_t mldsa65_freeze(int64_t a);   /* a:s32 */

/* ==== MLDSA65_NTT =========================================================== */
/* low-level (2) */
void mldsa65_ntt(int32_t *a);
void mldsa65_invntt_tomont(int32_t *a);

/* ==== MLDSA65_POLY ========================================================== */
/* low-level (10) */
void mldsa65_poly_zero(kp_mldsa65_Poly *p);
void mldsa65_poly_copy(kp_mldsa65_Poly *c, kp_mldsa65_Poly *a);
void mldsa65_poly_add(kp_mldsa65_Poly *c, kp_mldsa65_Poly *a, kp_mldsa65_Poly *b);
void mldsa65_poly_sub(kp_mldsa65_Poly *c, kp_mldsa65_Poly *a, kp_mldsa65_Poly *b);
void mldsa65_poly_shiftl(kp_mldsa65_Poly *a);
void mldsa65_poly_ntt(kp_mldsa65_Poly *a);
void mldsa65_poly_invntt_tomont(kp_mldsa65_Poly *a);
void mldsa65_poly_pointwise_montgomery(kp_mldsa65_Poly *c, kp_mldsa65_Poly *a, kp_mldsa65_Poly *b);
void mldsa65_poly_reduce(kp_mldsa65_Poly *a);
void mldsa65_poly_caddq(kp_mldsa65_Poly *a);

/* ==== MLDSA65_SAMPLE ======================================================== */
/* low-level (9) */
void mldsa65_stream128_init(kp_Shake128State *s, uint8_t *seed, uint64_t nonce);   /* nonce:u32 */
void mldsa65_stream256_init(kp_Shake256State *s, uint8_t *seed, uint64_t seedlen, uint64_t nonce);   /* seedlen:u32, nonce:u32 */
uint32_t mldsa65_rej_uniform(int32_t *a, uint64_t len, uint8_t *buf, uint64_t buflen);   /* len:u32, buflen:u32 */
void mldsa65_poly_uniform(kp_mldsa65_Poly *a, uint8_t *seed, uint64_t nonce);   /* nonce:u32 */
uint32_t mldsa65_rej_eta(int32_t *a, uint64_t len, uint8_t *buf, uint64_t buflen);   /* len:u32, buflen:u32 */
void mldsa65_poly_uniform_eta(kp_mldsa65_Poly *a, uint8_t *seed, uint64_t nonce);   /* nonce:u32 */
void mldsa65_polyz_unpack(kp_mldsa65_Poly *r, uint8_t *a);
void mldsa65_poly_uniform_gamma1(kp_mldsa65_Poly *a, uint8_t *seed, uint64_t nonce);   /* nonce:u32 */
void mldsa65_poly_challenge(kp_mldsa65_Poly *c, uint8_t *seed);

/* ==== MLDSA65_PACK ========================================================== */
/* low-level (40) */
void mldsa65_polyt1_pack(uint8_t *r, kp_mldsa65_Poly *a);
void mldsa65_polyt1_unpack(kp_mldsa65_Poly *r, uint8_t *a);
void mldsa65_polyt0_pack(uint8_t *r, kp_mldsa65_Poly *a);
void mldsa65_polyt0_unpack(kp_mldsa65_Poly *r, uint8_t *a);
void mldsa65_polyeta_pack(uint8_t *r, kp_mldsa65_Poly *a);
void mldsa65_polyeta_unpack(kp_mldsa65_Poly *r, uint8_t *a);
void mldsa65_polyz_pack(uint8_t *r, kp_mldsa65_Poly *a);
void mldsa65_polyw1_pack(uint8_t *r, kp_mldsa65_Poly *a);
void mldsa65_polyveck_add(kp_mldsa65_Polyveck *c, kp_mldsa65_Polyveck *a, kp_mldsa65_Polyveck *b);
void mldsa65_polyveck_sub(kp_mldsa65_Polyveck *c, kp_mldsa65_Polyveck *a, kp_mldsa65_Polyveck *b);
void mldsa65_polyvecl_add(kp_mldsa65_Polyvecl *c, kp_mldsa65_Polyvecl *a, kp_mldsa65_Polyvecl *b);
void mldsa65_polyveck_reduce(kp_mldsa65_Polyveck *a);
void mldsa65_polyvecl_reduce(kp_mldsa65_Polyvecl *a);
void mldsa65_polyveck_caddq(kp_mldsa65_Polyveck *a);
void mldsa65_polyveck_shiftl(kp_mldsa65_Polyveck *a);
void mldsa65_polyveck_ntt(kp_mldsa65_Polyveck *a);
void mldsa65_polyvecl_ntt(kp_mldsa65_Polyvecl *a);
void mldsa65_polyveck_invntt_tomont(kp_mldsa65_Polyveck *a);
void mldsa65_polyvecl_invntt_tomont(kp_mldsa65_Polyvecl *a);
void mldsa65_polyvecl_pointwise_acc_montgomery(kp_mldsa65_Poly *c, kp_mldsa65_Polyvecl *u, kp_mldsa65_Polyvecl *v);
void mldsa65_polyveck_pack_w1(uint8_t *r, kp_mldsa65_Polyveck *w1);
void mldsa65_polyveck_decompose(kp_mldsa65_Polyveck *v1, kp_mldsa65_Polyveck *v0, kp_mldsa65_Polyveck *v);
int32_t mldsa65_polyvecl_chknorm(kp_mldsa65_Polyvecl *v, int64_t B);   /* B:s32 */
int32_t mldsa65_polyveck_chknorm(kp_mldsa65_Polyveck *v, int64_t B);   /* B:s32 */
int32_t mldsa65_polyveck_make_hint(kp_mldsa65_Polyveck *h, kp_mldsa65_Polyveck *v0, kp_mldsa65_Polyveck *v1);
void mldsa65_polyveck_use_hint(kp_mldsa65_Polyveck *w, kp_mldsa65_Polyveck *v, kp_mldsa65_Polyveck *h);
void mldsa65_pack_h(uint8_t *r, kp_mldsa65_Polyveck *h);
void mldsa65_power2round(int32_t *a0, int32_t *a1, int64_t a);   /* a:s32 */
void mldsa65_decompose(int32_t *a0, int32_t *a1, int64_t a);   /* a:s32 */
uint32_t mldsa65_make_hint(int64_t z, int64_t r);   /* z:s32, r:s32 */
int32_t mldsa65_use_hint(int64_t a, uint64_t hint);   /* a:s32, hint:u32 */
int32_t mldsa65_poly_chknorm(kp_mldsa65_Poly *a, int64_t B);   /* B:s32 */
void mldsa65_poly_decompose(kp_mldsa65_Poly *a1, kp_mldsa65_Poly *a0, kp_mldsa65_Poly *a);
void mldsa65_poly_power2round(kp_mldsa65_Poly *a1, kp_mldsa65_Poly *a0, kp_mldsa65_Poly *a);
uint32_t mldsa65_poly_make_hint(kp_mldsa65_Poly *h, kp_mldsa65_Poly *a0, kp_mldsa65_Poly *a1);
void mldsa65_poly_use_hint(kp_mldsa65_Poly *b, kp_mldsa65_Poly *a, kp_mldsa65_Poly *h);
void mldsa65_pack_pk(uint8_t *pk, uint8_t *rho, kp_mldsa65_Polyveck *t1);
void mldsa65_unpack_pk(uint8_t *rho, kp_mldsa65_Polyveck *t1, uint8_t *pk);
void mldsa65_pack_sk(uint8_t *sk, uint8_t *rho, uint8_t *K_seed, uint8_t *tr, kp_mldsa65_Polyveck *t0, kp_mldsa65_Polyvecl *s1, kp_mldsa65_Polyveck *s2);
void mldsa65_unpack_sk(uint8_t *rho, uint8_t *K_seed, uint8_t *tr, kp_mldsa65_Polyveck *t0, kp_mldsa65_Polyvecl *s1, kp_mldsa65_Polyveck *s2, uint8_t *sk);

/* ==== MLDSA65_KEYGEN ======================================================== */
/* ML-DSA-65 KeyGen from a 32-byte seed xi: pk[1952], sk[4032]. */
void mldsa65_crypto_sign_keypair(uint8_t *pk, uint8_t *sk, uint8_t *xi);
#ifdef TAMGARUN_DEBUG
void mldsa65__dbg_keygen_step4(uint8_t *rho, uint8_t *rho_prime);
#endif

/* ==== MLDSA65_SIGN ========================================================== */
/* ML-DSA-65 external-mu signing: sig[3309] out, mu[64], rnd[32]. Returns 0, or -5 if none of the first 13107 attempts is accepted.
 * mu is computed by the caller: the library has no ML-DSA-65 function that takes a message. */
int32_t mldsa65_sign_mu(uint8_t *sig, uint8_t *mu, uint8_t *sk, uint8_t *rnd);

/* ==== MLDSA65_VERIFY ======================================================== */
/* ML-DSA-65 external-mu verification. 0 = VALID, negative = INVALID. */
int32_t mldsa65_verify_mu(uint8_t *sig, uint64_t siglen, uint8_t *mu, uint8_t *pk);   /* siglen:u32 */
/* low-level (1) */
int32_t mldsa65__vfy_unpack_h(kp_mldsa65_Polyveck *h, uint8_t *src);

/* ==== MLKEM_HASH ============================================================ */
/* out[32] = SHA3-256(data). */
void mlkem_sha3_256(uint8_t *out, uint8_t *data, uint64_t len);   /* len:u32 */
/* out[64] = SHA3-512(data). */
void mlkem_sha3_512(uint8_t *out, uint8_t *data, uint64_t len);   /* len:u32 */
/* low-level (2) */
void mlkem_sha3_core(kp_KeccakState *s, uint8_t *out, uint64_t outlen, uint64_t rate, uint8_t *data, uint64_t len);   /* outlen:u32, rate:u32, len:u32 */
void mlkem_shake256_2(uint8_t *out, uint64_t outlen, uint8_t *in1, uint64_t len1, uint8_t *in2, uint64_t len2);   /* outlen:u32, len1:u32, len2:u32 */

/* ==== MLKEM_POLY ============================================================ */
/* low-level (15) */
int64_t mlkem_mont_reduce(int64_t a);
int64_t mlkem_barrett(int64_t a);
int64_t mlkem_fqmul(int64_t a, int64_t b);
void mlkem_poly_reduce(int32_t *r);
void mlkem_poly_tomont(int32_t *r);
void mlkem_poly_add(int32_t *r, int32_t *a, int32_t *b);
void mlkem_poly_sub(int32_t *r, int32_t *a, int32_t *b);
void mlkem_poly_ntt(int32_t *r);
void mlkem_poly_invntt(int32_t *r);
void mlkem_basemul(int32_t *r, int32_t *a, int32_t *b, uint64_t o, int64_t zeta, uint64_t acc);
void mlkem_poly_basemul(int32_t *r, int32_t *a, int32_t *b, uint64_t acc);
void mlkem_poly_tobytes(uint8_t *r, int32_t *a);
void mlkem_poly_frombytes(int32_t *r, uint8_t *a);
void mlkem_poly_frommsg(int32_t *r, uint8_t *msg);
void mlkem_poly_tomsg(uint8_t *msg, int32_t *a);

/* ==== MLKEM_COMPRESS ======================================================== */
/* low-level (4) */
void mlkem_poly_compress(uint8_t *r, int32_t *a, uint64_t d);
void mlkem_poly_decompress(int32_t *r, uint8_t *a, uint64_t d);
void mlkem_polyvec_compress(uint8_t *r, int32_t *a, uint64_t k, uint64_t du);
void mlkem_polyvec_decompress(int32_t *r, uint8_t *a, uint64_t k, uint64_t du);

/* ==== MLKEM_POLYVEC ========================================================= */
/* low-level (7) */
void mlkem_polyvec_ntt(int32_t *v, uint64_t k);
void mlkem_polyvec_invntt(int32_t *v, uint64_t k);
void mlkem_polyvec_reduce(int32_t *v, uint64_t k);
void mlkem_polyvec_add(int32_t *r, int32_t *a, int32_t *b, uint64_t k);
void mlkem_polyvec_basemul_acc(int32_t *r, int32_t *a, int32_t *b, uint64_t k);
void mlkem_polyvec_tobytes(uint8_t *r, int32_t *a, uint64_t k);
void mlkem_polyvec_frombytes(int32_t *r, uint8_t *a, uint64_t k);

/* ==== MLKEM_NOISE =========================================================== */
/* low-level (2) */
void mlkem_cbd(int32_t *r, uint8_t *buf, uint64_t eta);
void mlkem_getnoise(int32_t *r, uint8_t *seed, uint64_t nonce, uint64_t eta);

/* ==== MLKEM_GEN_MATRIX ====================================================== */
/* low-level (1) */
void mlkem_gen_matrix(int32_t *a, uint8_t *rho, uint64_t transposed, uint64_t k);

/* ==== MLKEM_VERIFY ========================================================== */
/* low-level (2) */
uint64_t mlkem_verify(uint8_t *a, uint8_t *b, uint64_t n);
void mlkem_cmov(uint8_t *dst, uint8_t *src, uint64_t n, uint64_t cnd);

/* ==== MLKEM_INDCPA ========================================================== */
/* low-level (3) */
void mlkem_indcpa_keypair(uint8_t *pk, uint8_t *sk, uint8_t *d, uint64_t k, uint64_t eta1);
void mlkem_indcpa_enc(uint8_t *ct, uint8_t *msg, uint8_t *pk, uint8_t *coins, uint64_t k, uint64_t eta1, uint64_t du, uint64_t dv);
void mlkem_indcpa_dec(uint8_t *msg, uint8_t *ct, uint8_t *sk, uint64_t k, uint64_t du, uint64_t dv);

/* ==== MLKEM ================================================================= */
/* ML-KEM-512 KeyGen from coins[64] (d || z). Returns 0. */
int64_t mlkem512_keypair_derand(uint8_t *pk, uint8_t *sk, uint8_t *coins);
/* ML-KEM-512 Encaps with coins[32]: ct and ss[32] out. Returns 0, -1 if pk fails the FIPS 203 check. */
int64_t mlkem512_enc_derand(uint8_t *ct, uint8_t *ss, uint8_t *pk, uint8_t *coins);
/* ML-KEM-512 Decaps: ss[32] out (implicit rejection on a bad ct). Returns 0, -1 if sk fails the FIPS 203 check. */
int64_t mlkem512_dec(uint8_t *ss, uint8_t *ct, uint8_t *sk);
/* FIPS 203 7.2 encapsulation-key check. 0 = valid, -1 = invalid. */
int64_t mlkem512_check_pk(uint8_t *pk);
/* FIPS 203 7.3 decapsulation-key check. 0 = valid, -1 = invalid. */
int64_t mlkem512_check_sk(uint8_t *sk);
/* ML-KEM-768 KeyGen from coins[64] (d || z). Returns 0. */
int64_t mlkem768_keypair_derand(uint8_t *pk, uint8_t *sk, uint8_t *coins);
/* ML-KEM-768 Encaps with coins[32]: ct and ss[32] out. Returns 0, -1 if pk fails the FIPS 203 check. */
int64_t mlkem768_enc_derand(uint8_t *ct, uint8_t *ss, uint8_t *pk, uint8_t *coins);
/* ML-KEM-768 Decaps: ss[32] out (implicit rejection on a bad ct). Returns 0, -1 if sk fails the FIPS 203 check. */
int64_t mlkem768_dec(uint8_t *ss, uint8_t *ct, uint8_t *sk);
/* FIPS 203 7.2 encapsulation-key check. 0 = valid, -1 = invalid. */
int64_t mlkem768_check_pk(uint8_t *pk);
/* FIPS 203 7.3 decapsulation-key check. 0 = valid, -1 = invalid. */
int64_t mlkem768_check_sk(uint8_t *sk);
/* ML-KEM-1024 KeyGen from coins[64] (d || z). Returns 0. */
int64_t mlkem1024_keypair_derand(uint8_t *pk, uint8_t *sk, uint8_t *coins);
/* ML-KEM-1024 Encaps with coins[32]: ct and ss[32] out. Returns 0, -1 if pk fails the FIPS 203 check. */
int64_t mlkem1024_enc_derand(uint8_t *ct, uint8_t *ss, uint8_t *pk, uint8_t *coins);
/* ML-KEM-1024 Decaps: ss[32] out (implicit rejection on a bad ct). Returns 0, -1 if sk fails the FIPS 203 check. */
int64_t mlkem1024_dec(uint8_t *ss, uint8_t *ct, uint8_t *sk);
/* FIPS 203 7.2 encapsulation-key check. 0 = valid, -1 = invalid. */
int64_t mlkem1024_check_pk(uint8_t *pk);
/* FIPS 203 7.3 decapsulation-key check. 0 = valid, -1 = invalid. */
int64_t mlkem1024_check_sk(uint8_t *sk);
/* low-level (20) */
int64_t mlkem_check_pk(uint8_t *pk, uint64_t k);
int64_t mlkem_check_sk(uint8_t *sk, uint64_t k);
int64_t mlkem_keypair_internal(uint8_t *pk, uint8_t *sk, uint8_t *coins, uint64_t k, uint64_t eta1);
int64_t mlkem_enc_internal(uint8_t *ct, uint8_t *ss, uint8_t *pk, uint8_t *coins, uint64_t k, uint64_t eta1, uint64_t du, uint64_t dv);
int64_t mlkem_dec_internal(uint8_t *ss, uint8_t *ct, uint8_t *sk, uint64_t k, uint64_t eta1, uint64_t du, uint64_t dv);
int64_t jade_kem_mlkem_mlkem512_aarch64_uagl_keypair_derand(uint8_t *public_key, uint8_t *secret_key, uint8_t *coins);
int64_t jade_kem_mlkem_mlkem512_aarch64_uagl_enc_derand(uint8_t *ciphertext, uint8_t *shared_secret, uint8_t *public_key, uint8_t *coins);
int64_t jade_kem_mlkem_mlkem512_aarch64_uagl_dec(uint8_t *shared_secret, uint8_t *ciphertext, uint8_t *secret_key);
int64_t jade_kem_mlkem_mlkem512_aarch64_uagl_check_pk(uint8_t *public_key);
int64_t jade_kem_mlkem_mlkem512_aarch64_uagl_check_sk(uint8_t *secret_key);
int64_t jade_kem_mlkem_mlkem768_aarch64_uagl_keypair_derand(uint8_t *public_key, uint8_t *secret_key, uint8_t *coins);
int64_t jade_kem_mlkem_mlkem768_aarch64_uagl_enc_derand(uint8_t *ciphertext, uint8_t *shared_secret, uint8_t *public_key, uint8_t *coins);
int64_t jade_kem_mlkem_mlkem768_aarch64_uagl_dec(uint8_t *shared_secret, uint8_t *ciphertext, uint8_t *secret_key);
int64_t jade_kem_mlkem_mlkem768_aarch64_uagl_check_pk(uint8_t *public_key);
int64_t jade_kem_mlkem_mlkem768_aarch64_uagl_check_sk(uint8_t *secret_key);
int64_t jade_kem_mlkem_mlkem1024_aarch64_uagl_keypair_derand(uint8_t *public_key, uint8_t *secret_key, uint8_t *coins);
int64_t jade_kem_mlkem_mlkem1024_aarch64_uagl_enc_derand(uint8_t *ciphertext, uint8_t *shared_secret, uint8_t *public_key, uint8_t *coins);
int64_t jade_kem_mlkem_mlkem1024_aarch64_uagl_dec(uint8_t *shared_secret, uint8_t *ciphertext, uint8_t *secret_key);
int64_t jade_kem_mlkem_mlkem1024_aarch64_uagl_check_pk(uint8_t *public_key);
int64_t jade_kem_mlkem_mlkem1024_aarch64_uagl_check_sk(uint8_t *secret_key);

/* ==== CHACHA20 ============================================================== */
/* out[len] = in XOR ChaCha20 keystream(key[32], counter, nonce[12]). in and out may alias. */
void chacha20_xor(uint8_t *out, uint8_t *in, uint64_t len, uint8_t *key, uint64_t counter, uint8_t *nonce);   /* len:u32, counter:u32 */
/* low-level (4) */
uint32_t load32_le(uint8_t *src);
void store32_le(uint8_t *dst, uint64_t w);   /* w:u32 */
void chacha20_qr(kp_ChaChaState *state, uint64_t ai, uint64_t bi, uint64_t ci, uint64_t di);   /* ai:u32, bi:u32, ci:u32, di:u32 */
void chacha20_block(uint8_t *out, uint8_t *key, uint64_t counter, uint8_t *nonce);   /* counter:u32 */

/* ==== POLY1305 ============================================================== */
/* tag[16] = Poly1305(key[32], msg). */
void poly1305_mac(uint8_t *tag, uint8_t *key, uint8_t *msg, uint64_t msglen);   /* msglen:u32 */
/* low-level (3) */
void poly1305_init(kp_Poly1305State *st, uint8_t *key);
void poly1305_block(kp_Poly1305State *st, uint8_t *block, uint64_t hibit);
void poly1305_finalize(kp_Poly1305State *st, uint8_t *tag);

/* ==== CHACHA20_POLY1305 ===================================================== */
/* RFC 8439 AEAD: ct[ptlen] and tag[16] out; key[32], nonce[12]. */
void chacha20_poly1305_encrypt(uint8_t *ct, uint8_t *tag, uint8_t *key, uint8_t *nonce, uint8_t *pt, uint64_t ptlen, uint8_t *aad, uint64_t aadlen);   /* ptlen:u32, aadlen:u32 */
/* RFC 8439 AEAD: returns 0 and writes pt on a valid tag; returns -1 on a bad tag and does not write pt. */
int32_t chacha20_poly1305_decrypt(uint8_t *pt, uint8_t *ct, uint64_t ctlen, uint8_t *tag, uint8_t *key, uint8_t *nonce, uint8_t *aad, uint64_t aadlen);   /* ctlen:u32, aadlen:u32 */
/* low-level (2) */
void _aead_poly1305_pad_feed(kp_Poly1305State *st, uint8_t *data, uint64_t datalen);   /* datalen:u32 */
void _aead_poly1305_feed_lengths(kp_Poly1305State *st, uint64_t aadlen, uint64_t ctlen);   /* aadlen:u32, ctlen:u32 */

#ifdef __cplusplus
}
#endif
#endif /* TAMGARUN_H */

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ tamgarun.h ◇
║  kapsam ─ 40708 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  5ffce4035282dbc0d9309a6e2f21a800eb7f1c1d7a2adfd60896eb83f32ddb23473957cb5506875dc5be41765da9478f61e57dce5b28c5424b4e067bea8ee30d
║
║  aab83dd29bcf542f0520068392ee83d820da2e4a7cb55ea873d14c055988b32047a59b24ab580ea18edf53192d2e7e46dd65b51a91c1b2a1c23e9b99f3e9340c
║  aa71765731a6fcbecaa938bdc859142bb6521f66bbd43377af7c8c1dcd18a25c67a1ecf63ced3177b8f6fa31e5b732fca1158dc832c48ba374310e43bea311bc
║  6c2129e5a6333658da0b9e9944d5848c95974c6768b2579ad0b2cd61ca16350455f89794dfc2388c1b1dead0e29d3a09701b29fafde525245679cbaf5a7a1f66
║  0ae08dd2bd356a779141d7181bc3a211f9da2d668e290dd7f40e973012bc83adbf61789fc814d4821693571d42b88853755b8f0c554d939388a573fb86e12998
║  ddd28a9f729323bfa49831f5f72b3f8788863d346ea4a441d3a27cf14a3072cc2f711301d6cce418b32a73e8577dc08cac94e18bd958952b37e74c179258c2e3
║  b3c3bd915c8ec356249435cd827da6bfe116cc4678c4a094cac068b7aba7e81f31ff9deb1f2505cc2001cc3eb73135f628cbca1cde5809d4a1b4710319c9cc4b
║  b58740c1c9e4b1792fc6a835eedb94aaa55d499bdd1b50506732c6874efcd366674521989d58af51b0be972afcc85609eb2f446359f3aeec6312ff952ea20a88
║  a19ca860f41542b1aab06595a32c417144298ef04acce5429e5ea6adc2db6719d70cbb0c97960deb2df16f3f100383762d9ffb696c2cbd9473209e8c2c152b7b
║  71c6451cccee7ab1c4fcf08df501470c0b3cece77334a2e2c98482e209d9f0e6b427e7b4aad808bf0d75d988b09a380eb17385b29a7f94ece4551d6a99f25719
║  9eb270666369d199ab215553c8bbec74f90a9a0338485c96af11b941e39cb5a478013a8742803bacc2212f53413121b544e900d352676ea25ce1cef923252d47
║  e9cef7200468f52780d9001e8e13f7e7f7d5fe2b2d63407bf665bcd4a66acb8072e831d54153157e27363dc897f5606816105409a27ceb6ff951db86e48ed345
║  611232cc51db8bafc29669283b2196d835d722641e53e376a774f6ec6e9c410a4d5b9ef83eba5785ba61f0cd86accae44866276a050cb4ba5514f199e3be275c
║  83deb9bdf4e605151fb8c1de7bb2b03bb057c9189e88ac05f92b850d9efdf54830dadd37c38629f84d5f6669660522d3f8217eb1ff6be916acb0b46ce108eac5
║  29f435028666eb630ca2ffb7cbdb8551c1752968a3124f763e31f215fd62f75fc78d7cd3d027c77657b5b8e1ec57d22c811853edb6c82b7d747ea69d44293fd1
║  fc55f666df1b09901e892ebc08678a79de8c1812fde3c36319325bf0996ad949fd32a3b2f188ade68cca98cd6c25c6c846da84c6298fd424514a4f751e0ba2e5
║  ea263de2f33db6c95e138389f42aa1c77f96c54ea2548b866283443be4476263ad83ff58e76d4d8a65fce596564fe98e0d79e95b83f4016b676609c55a996301
║  b12614ff85cda8ad21f9320d0c09f01a3eefe7c3da0510114736a311fede8f4d7e59fc449c5602ee60db845fed63dd24257b20f218a8310dd99ad976883584f3
║  84d9927c7df9329b605213c4fae3a07c0cb6e78aed38b14e934cc1b25c39cd7beaabca73f0099a121a997dafedcd741cac25662810f3756da749c4ad531627d6
║  1a04e1e30339e0df0f42cee06ed4077d14bbd80f4d44521768cfb4799531963b74e6ac9735e27a80d69b9b3ab71366f5392150ca6ff2758db736473c94c6f578
║  0d308e1a3cb53ce37a916d4d2c7c1ab8aa7f77de10e6ff41ea874b888769374096db89180408285ba44f5af2a80e0b0627acebb1e306ac8d86b959db8474f21e
║  a94b7c04f24dff6d94ec6e1d0a3f85717e9b49315464f6b4af1665e986047bc41f6bcd2c89facb432eb5ba51248dc396b0848e6dcbabb314cde8fc00ee4db878
║  88422cb12ac0bdf4ac14f10824b4165d5aeb04978db0641552c0526eb404b2bb91559badb442a971876a9322dae99f92eb6ea1c6b3fc4881ffda1e9b288fb378
║  27b0b1efa6784dd64b811ee4555a4bb1df5a88a053753fe828bf3d4940a5e5522013b01e0568c08f0dfcdfd75f4bae5e1dfba00ed613c04d80a2bca779b636eb
║  24fe1cce6424b97015286b8de22749df773b59ff985f33822a65fbdb13a55908c21c259b550b777a572899775e53b202d56670d423116d5bc87a20f93ffa9a02
║  877581761d578fd3bb04d1e15e0ea0e971a762f710cd50a59301a8b1543c5f49a0f6dcd5a8011035a1f0ed526330f7a5c58e70824c497e14543be314edc3f3fb
║  bacf1d3836dcc696ac14b6ebe4c4f6c6e88e150353580cc2cefe35cd37143a1b8cdecfa0d8e0fbcc077bf55c87046f067cec5ea7c3e059509e1952182906a1be
║  6583f585df1e12468d36e0c19e92414e7706c29ddf77f3595549213767f5ca81ace2d7793ff5774a0f1a2c38cd26bd242e70244403604c1d13dc879280a981e4
║  d2109b4c87cb468f9279261cea4a99a1f40a1137c2022c3f1db266ffd330a0df615eb272c2043e80939f144b110251878978b0705aca35ef016e56bc8d3ec2c9
║  45fda77d70541c4a11d3e6ab8f7d7f1765bd735f4de960440e9f589aa6de840436c184ca4948466e40f265c36268f17759bc61f9c14386b9505f15757f84ed55
║  81f3f024472aa838798464e2289950d343b0dbf2fc58e2531c213af83e23270596fa73599ebeb9a43c80c7d515db022038882f15f82be43e8cdad9fc19822ba7
║  6c15e8c07d7fa1b07663752e1057f7934d6d4b5303a8e87dff9d3b5846f48b9422f55832022f4c93e984b0c945ecd164c840f6f49ff1d60a187cd9a4c70319ca
║  51552a047a8270d9ef606d5269458c1aeb3f0396de6c93c780aec7930da229974e86415bd5325e5f75a7c5a80b7806c356d351ccc88f4b714390c7702c41481d
║  802346dcb9eb24220b1313a1d1230289ec166c4756a3e648c13703e72d285e62a852a8eb28ef966182f076808ace122254121f37e6d94a646f74aa2ca6485002
║  593bc6dde7353c1b8adf10022ae5edfac7b8392fbc314f2a46c47ffc4265ce6a6d345edf13429d120920282c9fbd8a32f0b4d9e031a04bc233efd5b96bf4a25b
║  dcabc7796f3b915017d6a6d8b994ac359aea7cb678f2d10703dcc57420603f3be4c2f754a488fb1e6864eb6eb9a812e56103e04a93a0ee3ec3173da93e16fed7
║  9b9e742e735c9d5893609b958a02f876eea5110c075bc3f6f6145ebdca0705e22e44bbc96508a0ed12c7f6c8e7f18857fc2e860662b8acd7de60c052b9d8cc5a
║  653e4da017c01d829f771449b7c8860d30687a8bb916343e2d3dd3667d7ec515fb40044a6b7142743c3a1a16f033767e34f2b47053c22ed1c31667c7978df95f
║  f555ea31d1fa7d1d2d042594fb952ff5d0cad81ba18f2a9ec2e6078afcffc82198b5f6b21b3a74e03ff2f2bc51be7b307edd196f543817d677e92f003bfc3373
║  1da85cbad6b408418e0b1494c4c68ae92fa86f3be3f448e26b1b820f2a8a9eeff903bd091332d67bb2320d2c4a3c56cfbf8befc739e45e54d6edf5af89caab11
║  95958232a634289dd16f07fc531132b7b7dcdd5112d86f2a89cfb9857023551e2ab354ee0b4e7223f4405bae70bab93bb91731f54e0e1912ad30a50849990cfd
║  0a7be7eedf8df01bedb96b80cae02077568ac3156e54ab06508c45e980aaec4be1a5c247d9ddfa71afe51af04c0aaab0b193e3a5e991beed432aa81f30f6374b
║  8b8a01acb485f436f6eacb6c7d704e45fc5e8a9ad05549f2f5b269c68f830e2644564c86e3ac3eb17bf4669c75fca181d31129ec56ec822261dc0ae3dbc372c1
║  6e694bb7cd9ea054561ef39124ce20da222e711f81673a9e95f335146e9be64f27c4dbfbb779ab25e8627e68c7899f6d1d677cffd8ec08d029c36bffc8f93d71
║  4ae6d62ba79eb2c8f64a4eb1b6aff0286f97565e9f3253c2e88435aceb9e788ca7e9bd09c62cba9ca2d34fc95bf4ad273c8d3bbaaad37129d380927ba0245a4a
║  257ff2a26d330c91ee6574a08621d0311571da700c9cd489cb39d61549c31175e1f6e513abb4efa8847ed81f94af7f8c6a63385e3ea09b0fecf0f6e31ac0d719
║  72d67d97986a34ceb21d2c0556c69d74a636ae1b356cce47fec8deb29e1a4a030eea613affe78839ce1e03e9fed045ee2257c38330f9f944239a9b46e63d4875
║  dd3e5760e9573bcf8b7d83f37fbc7f2634a09f942d85d35da68dd74bb4b687c9e0659a12c1c3211a0e2dc03c6c6f75c0794062794dfcd141597ca69b7039e3fe
║  bc36aaedbbf7d466cf2ac2d950b7fa94b72b5a0e599c9be966946f2dd7ae1a6f5ae03da037d4fa6c711fdd3858bdb75e6c3aeab50892eba4b84732ab5f06f78f
║  ea0401e8507be9cb97f378f62d86e6de8c04ede6e6f147b1d867defdedd8a2a02fb69937bea02cd16ea53b13cc30d6e95d501372d26b8be29a9e7bc6f379ae22
║  30d63e0439e438cded2b1a710edee6f8d6cb67b8135c7a267e9b53a0ab61d3d9d48367e81be63345ef741a9ac7a3290d9eff2a38df29b3ab4b29d5f8eec383e2
║  af39f84815add12f64d59facb9b00383085599afe642a57ae9933457deb74e6c013ba20b3f947dc3c27676680278ec316fa4efd34df11cf861f64bc8c466855b
║  609f254601a1144279938ae5bfcaf23904c515d4f1bea36ce977cc9360343e4a32340431027f9b003ab7a26e9407717bfad0f612e33428a4fdb39920a33f8e7a
║  66a6abe79168eafb526bc2e06ceef134a20cfe2c0278a4b1839499ab8bbe205d0bc616f630308b80c701a0d02d104e138259630bcbd9eb516b078cb793d87e3d
║  c7206968cdd471e933f597a502da51ec465b7d1a191b618e3430947b897a9bd00e4a24f98e85c110acbdf0d47c89f6d69d214a105b6007c7e3b6a76ceb8c51d0
║  d7c18cd73e2e690456bc28327de468521bf56d167c0a3d08989ed059b4c2e2e677b5c694e015ce691c5cd274778c81a95f8e29bb94ae5f064febc1210fceec8e
║  26edfa3a21776d74332e436a126952f10a44ca4752563ad38e402dddec87004b4e8ab4bc139ed3c0b2cb61bd8f8036f835d16e6666bca9fb03ad2dc187ea38c3
║  3cb46435b93dbafe038c0229bdb19b38479aa1ce1afda7e7ff592bcfb0a8b4ef80af57e6c23889dcde6e4b64bcc4fa642499a92fa8ceba8635f7f1105ca6b9f8
║  5550f2d537cb89568c3260ceb595b8de267103e5104194844f07c97c3d64bd66af49356d0fd6acdc6034881df9fc8ff482149d97909f2e42102ddb12ff3b0714
║  08fbbc682f443bd8e64dd6ddf9e9b4e25f9e7346cb0f13b0a48c9e01500ba87e4ee4ef919f931f7224739d91871e2bc334879b66010034f89af57e0a0a06d101
║  76552f63d78d21fc787c6058c76c843367a262bb67d6a9d34407901beff0e65a286d892ad2478bd2adaa64d7ef04872263d69c137c54643c073bbb6f27a5005a
║  9507cade034184a0c60364aad5cba5fbfe0ddd611b9b08b52009f6a5fb1480712e184a9e4e7ad3bae62751817818047046343bf3ff58f6f16055cc9932440f90
║  71d6ab368f961e8ff75f254f471aa5c7ecfbc5b7e38d9aec62e9e749802a1c183cf7dddf6f1f7fc359f884d375587f3474124e4efa42c5b4b4efa346ca160453
║  05034d5afdd74124f087e19e6073f19a5dfab97ec31b7dfc55dffd1a2a661f1000094c732459485b0b9032eeb0b5bd69a122ceb04cbbb5d6254df35f544cdb50
║  087dbe506f432a43e08b59440d238937ce77218110f557fd227e16ac4be88db2a8cb59c4782fdc14174fbf11c595cf149b3cafa7c8f56e27254788e5392396a8
║  78d7a80d1619ec63b5debd36e8d4592f37bb7d89c66010dcb654bef065d40a10b780a92c2d95112429fe04fd07ab462c61ccd337e811879f77be1f088e105a09
║  2872e9601ab2bfdc5e8c473a73f49c87ca486c3e920cd6a6087c4b134080e9935cb7c2ed7903dd2fe763b82c8fae151590fee276cd1c39d6c65ca04ad92d8db2
║  377d21b8f28cb5c373cb462bc0984c431c1b75766d0778f30a854af09848f77a463e9248122846850695340df9cde42466cdb216d24791ba40e246d4996dcb92
║  5e052bf44f27c1df3fd9552bae0650d01fc1435834799bda4a00dd8aae36fa7a7cdc97893fc3afbbed69af3de97e27430a80fd4072d1a45ab652098bb06e01f8
║  bd2403d97b84fb9be7b552db9cbea160a4a781a74a1fa036586495c2f423b0dfc096ad7766c02b8dcf2c2b56080014463d4ce4abe74c42710f3f2ed494eb3650
║  5a1980565f6ce378dce32f5cabc799288dddf96506d80f3b4311d46c9dcbb69d283548bd48f071c6afba11e766586184b519005166fa034bd83bc7700589a53e
║  6c126de014bb880d637133196dcc5cc1a2c7928174f7e529c0887f34366c29217ddb3f116e6f14ecfd4d396c7a4b5785b0a3b12e3cba130ecf7844e10bb2a1fa
║  1215294b565f6c8fc1f1094e636f9eb5daeff10c112e465e68699fd9edef0e165c848d93bcd83c598eec1a364a8a8cc6cded5f6297a4b7f10e343a6f88929ba1
║  cde50000000000000000000a131e262a323842
╚═══ 1 ═══╝
*/
