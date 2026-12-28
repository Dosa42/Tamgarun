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
 *   source  src/primitives.uagl   sha256 04f002262952ff8e6aa85f11be39d1dc4f8a117891b64237a405117bff288d3a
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
 *  7. The signing functions take a secret key that the key generation functions made. They
 *     return -1 if a coefficient of s1 or s2 in it is outside [-eta, eta].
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
/* ML-DSA-87 Sign (FIPS 204 Alg. 2) with empty context. sig[4627] out, rnd[32] (zeros = deterministic). Returns 0, or -1 (mlen, or see 7 above). */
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
/* ML-DSA-87 Sign with context ctx (ctxlen <= 255). Returns 0, or -1 (lengths, or see 7 above). */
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
/* ML-DSA-65 external-mu signing: sig[3309] out, mu[64], rnd[32]. Returns 0, -1 (see 7 above), or
 * -5 if none of the first 13107 attempts is accepted.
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
║  kapsam ─ 40854 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  c82d59ed8c281ba08a3c3413ebd114a748f83642da4e11da10d1b51e18d44f5603aad4d708d7843039e8f098c46b215503c4e025f08b8304974e49c112bf4e04
║
║  713cf11b59b328f26fbbdd995892e5886c8e8dc03c9e59d45fa9362167aea2ccbc32852395fc714b48252a48b8f2b9c2295ec1178446a31478cc2d02d5f87ba2
║  eb39df210b9e63f087770acff2c88c17292a2deb8896da6fcf2014ee0497b375ad89b19580b93a702d0464d203a1f1a77759b6eeae1cbbd2909956f54c2f05dc
║  053e7e2a0896610a2bc2e31ea72282f1cbcde451a9899dcdc3f8f10f9e6e25300ae5e37907361dcbc39da3bb3e9b6414948d85e82d5646ecb01a647409a9675e
║  a09e464575a12a94a67af1b64a1fade7ad8c141581f98b0ccb62503b23cc69f9155400ad1c6e216b8cb59822af1c6fd07d5101c67fdc72cd051ba8defdc74f35
║  9593f1d8ab625d0eac5bc9061edc0ce3536e2ecfa74cee8f55984ba77c2f69f47a5b238967e7d5fa0b93b84dd8f13b2c120fdad7e9d59de58838a0137fe85f3f
║  0f3c0d9a9d9c38b102eabdfb3385ca54d7f545becbb20bd05c843c25dc1009dd208f779402a4b8886a6d6984c0a6fe11de300d2f5fd362e27e2af9e29fb77614
║  bb3a7840460dc679bebdbd4c64fab660237b8864d588006666c8542a785af3a694b0ed5d7cb32047963e699477ce375f4188da8224ba6f5c2b5261da48ad4a91
║  8877d383177b5f548de5d9f267d10c581a8411af1a8e1b331632fa253caf018bbc7ca7b9f08b23e8094a84db57c5c000b48005248947d5fadcc1ba2c018142f8
║  5bdb790872c823e2d7784bd7681b6018e59f0566f558471f654415bc5f424f2a576a4e79d1abb7a53636ef33bfabc8cbeaac638194e788357a4e282c7c44f1b8
║  faecf69b3271e2583407e85ed27dfa27a135f029f34b7d7c226b360feba7fb63b252ab9a73e84124129f3f313e354f046d95368b5af5c460d2c0f36db96653cf
║  f643afcfc7556e5105b15d25f93269e46c56af2d4ba2a0208af9073780daae6c07b572513c92eddb5b949affb3e978a04110a2d7bf0d6834ac9c9475123d9679
║  6bfa59708839626a272b7389ddeb6a8079040611b916e01b1276d1b996476a1d30e1b70ef00990f60c010a424a2860ca804a8ff897a58ff3e2ffeea3fd76c212
║  ecbd727b42605be5fdf7678755e91547778698f827b9f1babe76793d689846608b7497bc292abb1f20fd83b35a91d8e32848e029a2afb74c7e58e7e0c1fd2ffc
║  36fcc6ec3d88fa04eb80bf63d7f096d2dd303200d7f4824bb11fe239245dfb649071af573fe399b11b69b442f2b22b28d63c11812f5934bab77e33eea08125c6
║  8de65e6838584d11516a97a1baae8cd44883a947bd2334901d3a17c7620ae69561f353db21001e218f51052abc6fe339da8dc9879b51e0e9468cb093f7c162c1
║  b952dd2ef18ae50ec8480400dd39ddaaae1bf0f62289493568890abe98ce5bea656180a9c3c47a69a798734800da7c5227101f7afe69fca79abbc71b8623f871
║  0e35b29ce9037d7ec5876babda1c0444a809d6271e81ef6a458916de37169705eff4dd793743d1b4fa5bcc0341132d71f19a3c249f5efcb001ea27901ecb29cc
║  e861f83f1e271d2d696e27cf908b41c4b196f4580d53f98eed75a55c83a8f18cce5762de7e916e5c6e887d08f0f5da4bc3bb3b16611e9114be903e7877e419ff
║  b3b91122f8b7a7b1fec992aea90d317e87ea0c1cd47d19f049366e2182bacba0816f3fc84d3c8530a91fba8903b4250572cbfc8786d837f78813ff6059467c2e
║  88271061a660f696c888f09f2bf1072646dde086231eef25e56f51a51a3d4a9733dc5790e7609cc0889e7c527055105287a2e2f44697361bbb65441882a4b4f9
║  613d607befa9ebba4523b8856b3622767c212f2fe4a9aba0a4368bc7a441b1ad7fa10ac28cf5f5a5ac12b90bc9bf4108b43b4aedd8b967b0c88c25a1697528db
║  ed9484f44336c91b57576ec61cb07c7e34d2c8a1cf77585df6c76c8f4074c0686f33e42bce8e999d530bcd6a25dc55fe985fcd84098a4ff8bb64255300a77887
║  506f9c3a863c3ff9d7a6ea62f4677e3ff61f58f920a378038aa96775c9489fba8496f317c0926d28af66ab155938f01ef8b9b8321f50e8e981714f69105eb240
║  b5804b89a67b43c40fa613fc161bf2d08d1165f8332db867462412f9e643af10a44c21d0506e15ecf58260d2cdc659f47a3a3b15c1b1a2fdc52c05733be1d73d
║  6f578b1a80e37c18db705a2cc072f268f292c109d8ba4621b0b4937cc42b21e8eaf3ab2e281d9786e3a2aa97e31d692323f6c273486dd43d5ef5df9417217649
║  fc1e9362938010aa58bf3d4f43eb6a2c7739f9f6e175d8b3aa8338666ee241ac80bcea4259cba1e48f21f79b5e32b3f712f28ce727f92851fabfe8a5288fb554
║  9d0463fbec43920c11f41a4310b67648fc4db948627acbca791bbd5e21cffdb009aebb8ffb5b2e065212a947a8fbf00fe4cdba9ec3cf9996c116f20df74a01f8
║  e568254b0620e5c99e0099f2878dd3f63ded4ff869014ecfc2e559d5f075f5f888bf345509d2f3db840404d6e6d7d022bb3186fb05641c4405e8e7615edcaefc
║  db606659172a04055950963e897aea0a54c4ecc2f4d59b7c7068d8542bbc06814be7a3d07b6ce05d776365787012144e65d725df36c9997cea0d7c785295a99d
║  0a7dd4a0be527098e407167bc2977c717e7d03949a83ac1388570a94596875896601ddc06b1f7867791b67556bf8bd5da899e0fc9d58a78a2f095b40a46ed25e
║  310a7ca2fe0873250d2b0d6090fb5687afc8880768c833428932042f9e96842e806aaf25dc943c4882076b439f5e026aa3bc87f41daeae736ed35da8bbd25b2c
║  db64c268aae7cf391759cbaa9d386f6acd96a5f39abd7e94d6ab61cefa17e92da2619fdca59c2a8b0f620bef6b60d488bfa5669e018ff9bda5d174ea5ea0b521
║  13c6ac2f83e67aa8293fc19642c0569c996877c1053fd3806300946fc3ffb2fa0005cd40997491595c2c21e34e19824f55eedc302fe355b4c0cd61e0d7414ca0
║  cc1b2e7cb4ef063a2886cec4c31f48e7cef02ff57c7f4bb7455231feac544750a4d113b705100da1f7cfcce4683317ab7afd3da488ad01987473d218d4e7d0ca
║  bf30ca612e5ec85caf4eb318f02ffb0120a363ed2c22e2b1766a204d8c868b47596e59853f79d9bcd5c0422d3ac97038951358d7dbc1f25dd23034a87aca55fc
║  2d672ca3bd144868273a139b63a24cf32d16ce7f09b6c2145ffb1baf63ec114dbf83a347d005708b20cedfbcc6aaf9953c3e3e7bbcd91dcfad79e02bc611d6a7
║  3f6688c457e86bfd8a4691aeb39e5be2be0666108a76501155b0cfb891c0e45c45d5affa26116b2905d0e7d47ed41db584d7c230083c179db5170c4b1c002880
║  756460f68495f32d7c218683f19bad5cf3be7782377c0236ce0c87f59d6dcffcd3505f8f6ba88c84f35336c20d8b01fdfceccbb96097f061cb93e68a66112cb1
║  2e407c902733926615b16078c8640142cf62715447f7a094a5cdaa543ef4761d1d7b676c2c67b1777cb7116ec08c3fceb1e71c6ad5b5e1f5d57c38794acd9a7f
║  d78ade1879f282098b8ad2be3f040edec78274edddfd8eb2a1d2c53e37588b88282959cd1e1c9ddf7b2ab3386540ad21784ed1ee25f76cdf40a8376882a9c9d7
║  90f67d1223acf44a78bd7be3b6e97d492cd3b11924cd545df1ea1bb7fe1f9161127d565b55ad8a8d568d36caa6ebdf984a76d05d166be4f593d1b83af218b0d7
║  f371d169b3aa356074edbd22c702c10cff291288c35ab54ff73f18836da4665a9344b9fcdd5415b29f1d5e5add6ccbca325dc72b1cc89ba10a5b5c52cb15824c
║  6836cf172b2a65660fcd1fc12c4539a1c9a8551d818511c1d64b49a10ebb59e205e5b244fe425a88e9f51042155cd88af01314927f1a66c913c662b5b2c8ccaf
║  70ee6e8070fe2899ff9955e54cfe938aa2d2cc634469d5552c3f5404af87010dcd9bf4120f15cf3380fc1f89a20fe796c80fb5705bce7ac9dbb0c31debcf4e38
║  3e95abd2750bf3d12be308bfe1f47748f816390ddaaad75040f578657cc70d26fcb892d85cbe31ff7a5a1a3e5b4a2830ca8cb025b83a48553fe035acc29dc8fe
║  0d10b9f09bfc516ea8cb779f84bfc41d579e6bc2133a9526a8b06cf00b03a3319aca608802141b51d8d7468baf811d2713fd69d32533003934928a4ecc92cf4f
║  70b44163144e153d7bcbdde5151c8f2d887b29b5a32109f27f347214715e8cb44a7ecda295e96fafc8349c6ea00de90d447b11722ae3a58a8e375399969af2f5
║  3203ea558398273d3a92e783c60e204e7f270c100e493eedda78bd1e5477fa8601f1d93a5e45eb8f39619054006f56909c10f05e124761f41688d0f453c1f27e
║  fb699fb7463809a0e47e30d051968e8c340aee040cadcdada55bfceac16d0a259f4c14dcc80a76cc93649f333e883c161aca994174146f2177b371b71d576071
║  6ddc57fbf13cb39f923b92bfc8cf8f05e850580e2ee6ec722739dea38b2079eec9fff788e10b4bcb23e21d5b598c8ab365f9b3dd9b948030a81e15cf36377687
║  8ef1e99d2a6937f41358fe35002eca7987da50890e71863d1101afde5cfa9f660a6f1a8ebdc73b5ba8d652886e19692912602b1a06dbb4169c718306195cce81
║  e19141ebffa06fd354eb3180891d61017fcc2f3c01602da75f3572b97e76b8f4b254521ec8ab7ea8ed7106eecb8dabc0374a772e4594f6cebadc09d133511f67
║  64c797983e6f3c958d870c82f113622ab0f9655d997cd51500f595ce16126faa259ae62e089860a0cf8efd13dcd9b44edecd93d918727642b2c3ecfb24ec9d46
║  706f0b98a044109119c38268a60a5447f1b6d1a7e98b509841abee334c72d6fa68411343abc380dbbe1a254f64de1e0f9d3564971a609e2c4dd8f2e3716ee066
║  45e2c09a2d78f50f8fc1fb03903b32fab8d3574efac9934328fccd591b6c9ff5c54732d558ab3bf198884b78baf8c641e94c9a836ffbd005b6b99010c9537633
║  cabe3a6ef8ffe1331d852e2cdca0e408ef76a1a1d196b9f3cae74234d5ded78ab170ba8361bb65ae03ac73d9190ae879c2360e6baddae03558743aaca42f8d53
║  bc24b44433b55ac525e084bdaab85abc11e452819fd88f0d52e48be00d470124a220d01e259493e7fc63267e09111822bc9fc20d5532d51e54a34cd131aa5c2f
║  1bc5888a402ce8164830a1f0615ed1b54f6d7af76426cbc91fc5ce564a5cfc8e063379b92368820bc7d6800bf66cbafe7efce3bfeea82f7c1b6485d65fe1923a
║  b61789e6bb802253d124e48ef8da9e32e7d265d26bdfd8366bfa868cb42edd69f21a4bcb5cf31b7320529fa2401bf72d8d932c5eb6d6d6414db99e95324244ae
║  abebbb6d9907a44df6a70aae425aff29f45c4e803d4f338e33b00c568b60667a0d8149269f0d4199b38172e36d319cfbc2d92b5df7f8aeba9ff28d217923cdbb
║  28943e140cd07a10554dcfb331ca8290032d3d11f37b04b498c333ff9e7b45f5b11cd8d163885e1d10f39775f01bc851dcce4c671a96b3974f93b2215d39f87e
║  2f12212e411f615d662bee5246298bce1e0b13ddfbee2ef4c5f885e9bf75f87e6110bcb4272022a05959e34bd6457be9ab7bcdad296e021df49a2dd73c75cdc2
║  ceea8eeaefac133fd30c910dc7aaf89305e1fa1190e5a59ed5dd44e8141f04cfd2e5ae89f0dba631256304e5686057c419b9a373266176d7106104b471d7132f
║  5f3b4aab11f641b1deb9903eaf182b7e6775fba2ae3e071052f0ff1880a22178911cd561a03436c91ee42f85e3469bf798694e5122b2c0219c6dbd875cd656a1
║  32e90ba4b966641adfb50acb05de70bd0bfb16c50528fdc119f080d008646193485ec1cdbe7d0fbb96c454cc920f2608dc62d19310863178b340183bef6df501
║  27b06d5ad7f80a2e7539507796b761242e638c3660b07912037a5d58807248f6ae64b929109cfba14d3a8c39f39de61bfd707c9090560d648981725ba5f8e5b4
║  0ad2d92a06c0ac62d8c3253fa12a3ff1cc082bbb897d167cda2af2ff337af38981fbc2e1c8715cfb51b795184dba08934ef5150e951cc245401dad9ccdccadc6
║  740564141949c2314f5dc87b44ff0f33c4a1666be063e9aa01467d759bef71ee26eb7caf20e13d21c70fced6a574d961073753ca89a7d53a34a6e3bc486285ee
║  1c17faf5a219f89d8129e610c8f333f1b5e9c666f3a7a9fa3fd3e52b18dbccf98dd1525a349a53a8541434257c0b9a59ffad6679c43fda3d615a444c33582fb7
║  bd8245f5cacb897ca3126ee361f26ca6763dfb6bea2638e398239db9ff539bdbf27c078e184920022d17b30677ea7a5e2e52be8e1bb6a65101808ae3b9d9b44b
║  acdb227218596585881e1753b87a25ea7f5a8004d6e6fff66712d5aaf80ea547b27ada1e83a4cd270167d76d0def64537fa5f8d767ef5288362ff37c5e6115c6
║  0433384387a1a4acb4ccd0256d7a8081de2b59617d8d9ba0a2d52e8e9ca5c0c91157586c808f0872a9d2d8ebfb24386874b3b5d1dc0830464a767a88d8f60000
║  00000000000000000000000b111a20262d353e
╚═══ 1 ═══╝
*/
