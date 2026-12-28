/* tamgarun.h -- C interface to libtamgarun.a (UAGL primitives, AArch64)
 *
 * Generated from the UAGL source.
 *   source  src/primitives.uagl   sha256 342f7794242be2590ff6b908df7d764bce7d1d647e18cf37484fa125928df4c5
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
