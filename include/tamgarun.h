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
 *   source  src/primitives.uagl   sha256 50c78d50054216c8f48430129767ccd3836354f8d57465832f1506d7ec95cc1e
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
typedef struct { uint64_t l[16]; } kp_Fe;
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
/* Ed25519 verification. Returns 1 = VALID, 0 = INVALID (the opposite convention of ML-DSA, see the warning at the top). */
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
║  kapsam ─ 40700 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  ab7aa7ca54c5a444fba76145272ca0d3057fd804f6b57cae6b1622c37fef011eb6f5cfb9c029b7ba4b6fa70c46dd12ad39691e2dd4a2080844efbcb0d4db3803
║
║  0a1232248006d93a3fcde4d7b562493f2373be88ae749a2d1450323e0c2e2b95bfd4ee502f684d0544a0b1d2bfbe69350393303a35377149acbddc380846cbe5
║  58e1cabac4fd6d30c9fbe3e431127ea563cb2ecf0b8bcf76a17d092e9c58397cbb92d3f7e62c440d4c9f07ab44e5758c6f010882bc3507bc30e687b49e9a4be4
║  7f44edc8f8f63530ab19c3ac1cd1e8d0fbad43b8a8a32b50ce5ced2927ad18d40e16067db906730d601905dc18e0175572192b9cbcf71f961baf7c9b6eb12da9
║  5dc929c97a3d56eac167a8a52bfe699beebed2b94b14896d272b62cf22e0761278ba3a0d8e5311bcd4ba33a123d132bd89bfcf764849ac068e8213fd3aabd602
║  ccb4291da3e0c6e9ac662c8d00b7d032b20571132f7c8cf8d0e1b4207682ce0f1e99d163506dcfffc431149635cde8943c5071faaf9d4d50d054be8c32fe17fd
║  be006cd1116853a36acfbc649e0af15a85ba35faedc81de3735edac27f9dfd4ff76d6ffac9c5cb2493f9c1549588bb921218cd97a45fec2cf4a58566a086e85d
║  1f1dc8ef7cf0f38fbfdeba31d78b2b3bf3d2790b47dea1dd925bea549ad3f132dcbd0e4b8d151fc4ea654fed0dbd0790165d348a89d199a56662444c14962b93
║  0aef7c88f65d22d8491538d0a8ba6bdf4bd1d45e1ed5d055148ed6f185f5f8c5365f07b9267a121af129986652a60156abc8cd8fe58631382cc18d250f557d6e
║  d2e7afffa677a87b7f2aa663ea591b1e9bbdad08838de609e26ca9ab33f592dcdd8f86f6a35344c6d8a9fea9a4a9e8cc40cf2e5af02385cae38d481ea897e264
║  85c687b06b77a734cae5b3bf166855daaf118e11dcef062cba3d7a8e6c2e7d9c4771743616dcad617434aefc76416b790fb5b14765f3a28b6dff5aeccad97014
║  abae5e42177f93e9a504ae88e660b713148eb402bf31b077275ecd6202895ef364636e40ecf0df5ed33f2807acc1c6bbc6de1627350e32019130cd27ce8d1143
║  246a0f7f262d808be32e5de483a5aa087ff369c0d019ae07a71438fdbad98cf7b2d9320a82d2cb2fb44d131ef75a0d5d672eba32b781665b3974b250f198e882
║  36f36d7e1cbb25bbe9c907f92a26fb3e61ba837232dadbbcc41736f7ec7477fa9d99e39bc4b1d7fc1e16d77e834b575fe0e3ce0bf7b6add9719dfbcc97c07b4e
║  bfdac667ba0b4c658c4840a0ba1c3a4ac563bbf1e561502ff654c51e38615117506ab8ecb6d3817310349e0f72411193c70d7e4cae71389cfef0245bac769827
║  ce89ed6591f17aa9c75efad12e3ba420bf38ac77b388f8137e666a296bac8cb07bdfe707b231af212d3a429bb56a04bd0c71c25d2ea70109a1df23a869c1b199
║  4d6777f74f3de576761ae729962d120f6b261709d60854ec6bcda0a9efabbe4f21af696f5b302ed85a703e8e092113ff63938fce0ddc00fa6ab15bb5d5d411c8
║  f6d94e89ef22b26e1bbed0f45cbed69f15359a296d8d8b64150e4f7468a6f7cbb406579d74c024b10ee7aaf62012cd2050bda8f5c8b068cdc2b661a1044a3549
║  2f43b9e5e74cca6ae310115da1a7b29535dafeae57bcec5d14b34ea54cb31c5a4cfebfa743aafeed4506ffb67c748ac8a3788f00e41af73c3b432d22e6311a18
║  758b3d7e004999a28058e939f3e4cdd125452ed80615f5fb3271b10ffdb50953a240022808e681b958f5acfcbf1401f77566189a76cd78560d091179ee3f2399
║  cd73af1566f12dc821c2f20895fcd250c7856743df729714ff32a167173712a92ca3c71644873e625e15f308e1c66bf54465bbafd011e5dabd222ba4a738e8ad
║  634920ceffb50c13359d8b1e3d3a4306985820d89d6d09cf7dff79f4d92e18338a1ef855370298a5ea4de9470bc0f51df29a0b413cc514a54cb875d74ba854e8
║  fa7257be114001c24786c0df0c4c67de99c8f2ed14b0edb835008a7e6123e36704d33759662d5e8fd9523b8137c3f53184a2ef28b794693a4e19389352765392
║  128f0eb893e946f604c9106252e9e6ac621cf9cc645a7027a60e0e87404f3680b51eba1f7adf320a32649761aaf2e9784729be8dfde6784be9d64d869b2c32af
║  8fca17acd2aa76c07a01c830aa1a033932f2e11a0b79cfdc322157eac425bf2a07ae5583172ac19db51f1d38606c25d29eec557c0f9049bf765284f122e03f37
║  6dfa827260e5c1ee1bf9318e7bf3562af1fc13dd23ce4655c951ced6f7b8bd550c7c67797b4cd9de28111fdfadf068aa21b429de7247de2d1db26fa438eb6474
║  6b031bab17cf8fdfd8d7bde681fedf98544561ac97970261f9b4d209074f5951f9be3234b1efec0b6dc5260eef671db587a048e0537d0a302791867d904a9b90
║  460bd29f5089e3e08230db80cc7ef1e9d0843ee7102810aecb27c4a3e7bd0afe8cc14ec8f9476f6772d35431acc15faa1168544c982af961ca285b730ae9e526
║  d20cba5f5393ef4b4898d7fbd6327353f1b8df1b201245790f9eb2f42b4dd4a41f27ac1efba027fdf215b632576edd2e49cdd59f2f878a37704881160b52351d
║  146a429bd0cb165e4356768a401e0dfe8fe9b9702674d7454f46a8f4885dbd46d1e9b862404c92052f0ea1be0d251f944900361150a22716c10e6313401bb611
║  3e3cd0b0ce8dbfc85d4d981e7ffbaa22dcde4cd1b1af8735f4312c8cee43bd4f06d5ef4138056864b5d89a24c4ff0c2adf7eb4fe1101cd721106a4691490fac4
║  64c81372e86d07385ac21573ed98011e7e6d04e97c36c08fec7b2d2d8c5818dd1c4c0d4d400ffb2dda49f840e948d867ade192e48ac3ce0ac072cc8312bf1033
║  ce066bcc8000f1d11eb19e41f376c28434f516f5cbaa6ff2a7501719d76a9a42648ae9dd73accc68e2ec97665278fc85f0204335a8feac3e2cbea2a267ec55f0
║  105cc80428dff54e558f64ca9e5e75d5621387b07da5c9f59c5c0967a58e48d20c11a8df23f342509355e474b2796587cab542895449c07a32201f904f8a227c
║  ef9ce59b69f16beacc76ae11308153490759d5f901ed3f3a5c1b40085338cb65a07cd6b3ee05c6b0a0378adbc2b67871be02ebb6debc0facaecd6e0e453f5350
║  c74c8e0844bc74267d54c13b0e2f51fffc2c020aac8397258c288f5f4dfdd11c714d65993d26a813d363756688cc4dece8542e02315af8f11b01c53b3a56a893
║  b40156a7f26caf599ce38867a63b7878c0ea40db42adb14d6cd30cb5cd5bb189ebcf2ac55cf49f7af627280383849d2ebbf4699b278415672e1a4e8893d29d1d
║  5be5a86cf765aef61e3658657f4f90932c6f14979b01a844ce1af17d20caf3133d4e41fafd5e70bbc0c2f422c5504ea7b702297452d01c2048a4878f9ee2618a
║  e1ea0196a5791f689b7c6ce79e398b18dd0759c67d0555601f195d6cf750738d9a246b6fd4f35bff1526eb6508aa2338a97460d874d63d88b6283f1c3fca7f55
║  86164b4506db28ea166e50d9199080caab7324cd7baf5309c0edf5ad6eccf90aa951d3379e767c6b37c9e2b8b3d48bd7861e2defd8e250bbb560a15e86253ffc
║  f1205d89b2e0dbf122263405ba1d4d52ccbeb1bc58c855b6a94747d9a45fa76f40b946487e3a51c161c5630d1e92e8ffbc2e31075985c931d6fb8292563cd0f7
║  a941d2569b393b0bb605dc5d7874e8762039402d3af6dfd4e83c5999b895adb5aa42f3388bd32380e4679e0c998710162aeb76ab50177927361051e4b947a42f
║  e187a4ef6bfae19e73a228bcec5b76c209917f10526128b0bdf80595e62581a8467ee850ea689bdceb9fe45dab7e34936572ef18f5241fd57b3de93c198ff2f9
║  8844a8b3313e338235d52abb73a04b5d890a234b3ac8d004ccf44010673f32951ad93bba15a34e7a44f5de151d58da05d1613e3abf2eb3d750fcc4176cf44cff
║  443d3f65e55cf0203e02429f089c2904f6c23d906a4dcb48850c4c6d92efdacaeefeb99b7f21fb8ba7151bdcf8fe5bbbf7e29792ad300b4019aad1a1b43e4591
║  daed582db98205c6f7dc0a0a7d55a2fc4355c52f90bab351129486a2a0993982421a8f6a62cc4452c725f2e905928f80b8b622e03ade2a088f87f0d3d50de398
║  376fc202422adfc769e512b236344b985330af7d58412662c765e1e7c837d7b35cee8189f81bcddb34507aa161788b2c7a09d5180c89eb93567c27efe158007d
║  f1fb998327b57d36544d100d68c747993df678a713353cb9bdd57b455c3a24024c8c0991caf70ce8804e5c5008fcbe7690a21839a0569226339299904dcec9e3
║  fb23867bbc446725cbc28388dfadc1afcb60f12a75ae6ef41f3d527e95f1710c31bd1eb0c231fe372cfb779b6a8856e05f546e432f3a892e99531982bec44d55
║  6ae7af86c189da6791acd8aad459a2407f3d0e81873302694ddce092e80a4c7026022d766a96a5ff32beeb2c3ce430947bbf4a33abfb191faa441c0ed5590659
║  a6e0fdc6491c0076b9b8155d5781cd70a73cc6cb55cbf89678cadcd5f31536818a7544ee204e2abc10da8033ab0b36d7600a269db0622028b48a758f582a35f1
║  1bb8fe77edb19a6783d597f69fc6a37dc967a2a42dc54127a8f12579dcf3422986de14bd027e83a08a088dc76d272ff23a59c9001349c2acf1e1663f431ecc00
║  bdebe74f0002d507c87cdd351c57e9dbe70788d84fb98ac811c93ab479a646ee7df7a8e525d2e0289fae2e7f732f2c0d139fc70746e0de3af72760790aa56804
║  0ff6e989b86f3425298c41bec779c57bd6ae43086db31949024e9fd0d62a3576be21d8de10f6412f42cb2d7add0af306fa6b14f14314dea28eeba8cf44c6dad2
║  8921f49736c6f4c46fc5f7d1d884e5761a74c5764f438e13df4184dccba3585545b4f4d6c12481fcedf819a4ebdb18b205cabbabd65ae07138a7ca6ad290c4f2
║  abfbc1783d67949363b11c44f119354b5b32cd3fc0c742eadb0f26a32636f3a3afd53c2c78befcc35bfbe91e25337ebe60c59ca1f7a3cc0dd5526578557bdaa7
║  84a27570694fe0f96a55278e7dcf309f2479f7f7cd4337559b6a103961fd6870c3e47bb07d453e3fa68b27e8856a06ab647c9d6e5dfc6785ac3d2a71c7115f97
║  fae34d68db5426b32a703690533b22175354c6f06273eb972cade39c59f8caa3f2ca086b9e437fac3a88c7b289746994ca118ae5fe2e3abb161067bafb428284
║  cf6c5c6a55d0c1c19ff7842158328b59e98583373ecfb6fc41f7fe243c7f0abe2c5cd98402c858da4a9b70e055813e49cefecc47ba16e5ef86e8fd39dbae4350
║  2619865a9f5191d7deaa00e144b4e684cf882ba6fe68d6aecbf2d574432083e8430f8ad9eb5893676ccebb31fc54c08ffbd458533eef6f85ab0d9e59fafed1f9
║  5afa5ed091f5ba67fdaeac9ff8bcf3cfac9fc917ce18e155f20b58b5c58dec014d8181e18b6b70f265bc76baabb97f378509bae31805b2d895c2b5551e5fdb80
║  fa14d34da85a81372aa1e005c3b592ec37652ace8c40e43759b61998cdc5f81422ff650ac3d46e3f0669590f41ac5c17b9e59a90b1f7c545030fdfcf5a2224e9
║  fb12a85c92e3ac35962c61355922b75e808003b26830fe20ecec8c01bf933cc17301af125a96e748f9a25de559d719eae43dd818c4e76a5ffe7c8eac8f3f07a1
║  e2143c7c90a3a05531ea7089cce84db42e4ca06403f59d5b628cd76d7848470d3a58b91d2649eb4b641a4c22611fcb7b4ece72c4abd5aab8eb1242594ac47367
║  db624be8c133122da66cb72fc72048a2a3afe44fa68d66c927fe2b24b27f030e4ab9f2a28f39336b475a94ee9b3404d09d238797b028c8c4c1e93593c11f0ae9
║  ee9597e3fb807b345844cf8a69f7ccad052724f1fe4999ce688e347d34b805439f28136ac7b83a93d8bdbe03fe365a5851bee0c38a93f2173fc1036209f5e423
║  8b7b0a447656aaf7e5ee152a0dce89fec1d4b781cc367f0707b6fcad7efca05815b6ed21ae30bbf9a01991d9c3ada6732cbf64ddd3b349150bf05ae1b674bd4f
║  b2223e7850645ecbc9753cff70d450eb8caebf12c3eb4bb72aa4f9814e9a377a715ed97fde58fd76c16f8e7aefba07d34b8e30cfd54c7123a5e3eb6cbc33769c
║  09edfdcbe806598a22221dce7cea2f772f60f12795968521cfc3102272cce657a60b9aa440a3cfd219dd16622fb9a6270d2dbdbf9ae65c9b6f6f7aa1d8a66ea7
║  00fe6d4b3f16993074af47a2b5a69e9fb866fd32981b9ea9ce2ff84311a8bf43340787a6e2e04a41d2a91e76a4f5f570ee7b3ca45d54390ca332753e2715f6a3
║  8c0ec86756f89b2cee7048e1a1f1d7bd2518142aad095dcbbf11d9de05b1f309d8eee4a2147a43c28ce90ca5e28110bba25e06c5b14c268480ef5de026abe2bd
║  1cbbb4f2f877a5e5cdba6e6300211d0ebe06695432390434abde5d4f16f243b03ccd2de6e6c34400312c8ebea95a5511595aa4c05926afafa5b70a10e4d46645
║  012b4481dfeb27384350bce02543607b89a7a8b1ced7f403141a20646e7982a2c3e7f0f414286b6d9baeb0f41636517b8292ec01242e3863829beb1374788f97
║  bed5ed0000000000000000060c17242c333b43
╚═══ 1 ═══╝
*/
