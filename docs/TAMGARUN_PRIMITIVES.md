# TAMGARUN primitives (inventory)

TAMGARUN is, as of the owner decision of 2026-12-02 19:37 UTC, exactly two UAGL source files, concatenated in this order and assembled by the owner's assembler into one object (`build/tamgarun/fs/build_all.o`, which imports nothing):

| file | lines | sha256 | exported functions |
|---|---|---|---|
| `src/primitives.uagl` | 5742 | `18cade91f6588f40fbe9303210d6c777b96070c7b4a632775172f0582e823df1` | 183 |
| `src/mlkem1024.uagl` | 1638 | `d953b17449bbe0997e001ae226a581e5a8263a30cbb9ca5d9dfbdebe202b8a48` | 82 |

Total: 265 exported functions; every one is a global `T` symbol of `build_all.o` (265 global text symbols in the object). Integer parameters typed U8/U16/U32 are not extended at entry (docs/COMPILER_BUGS.md #77): C and Rust callers pass u64.

Moved out (not TAMGARUN, kept unchanged in `not-owner/`): `curve448.uagl` (X448, Ed448), `kdf512.uagl` (HMAC/HKDF-SHA512, HMAC_DRBG-SHA512), `composite.uagl` (composite KEM/signature, SHA3-256 one-shot), `seal_v1.uagl` (wire v1 envelope), `legacy/seal_v1_x25519_ed25519.uagl`, `tests/mlkem_slot_shim.c`. `primitives.uagl` assembles alone with no undefined symbol, so nothing in TAMGARUN depends on the moved files.

Covered by the silicon KAT bundle (`panel/kat/tamgarun.kat`, official vectors only): sha256, sha512, hmac_sha256, hkdf_sha256 (+ extract), shake128_* (incremental API), shake256, x25519, ed25519_publickey/sign/verify, aes256_gcm_encrypt_aad/decrypt_aad, the ML-DSA-87 FIPS 204 API family, mlkem1024_keypair_derand/enc_derand/dec. SHA3-256/SHA3-512 one-shots exist only as `mlkem_sha3_256`/`mlkem_sha3_512` inside the ML-KEM port (internal FIPS 202 layer, exercised through ML-KEM ACVP), not in `primitives.uagl`.


## `src/primitives.uagl`


### SHA256

| line | function | parameters | returns |
|---|---|---|---|
| 42 | `sha256_k_init` | - | `VOID` |
| 111 | `sha256_rotr` | `x: U64`, `n: U32` | `U64` |
| 115 | `sha256_load32_be` | `src: @U8` | `U64` |
| 127 | `sha256_store32_be` | `dst: @U8`, `u: U64` | `VOID` |
| 135 | `sha256_init` | `st: @Sha256State` | `VOID` |
| 150 | `sha256_compress` | `st: @Sha256State`, `block: @U8` | `VOID` |
| 255 | `sha256_update` | `st: @Sha256State`, `msg: @U8`, `mlen: U32` | `VOID` |
| 275 | `sha256_final` | `st: @Sha256State`, `out: @U8` | `VOID` |
| 333 | `sha256` | `out: @U8`, `msg: @U8`, `mlen: U32` | `VOID` |

### HMAC_SHA256

| line | function | parameters | returns |
|---|---|---|---|
| 359 | `hmac256_prepare` | `key: @U8`, `keylen: U32`, `kipad: @U8`, `kopad: @U8` | `VOID` |
| 407 | `hmac256_begin` | `inner: @Sha256State`, `kipad: @U8` | `VOID` |
| 413 | `hmac256_finish` | `out: @U8`, `inner: @Sha256State`, `kopad: @U8` | `VOID` |
| 429 | `hmac_sha256` | `out: @U8`, `key: @U8`, `keylen: U32`, `msg: @U8`, `mlen: U32` | `VOID` |

### HKDF_SHA256

| line | function | parameters | returns |
|---|---|---|---|
| 455 | `hkdf_sha256_extract` | `prk: @U8`, `salt: @U8`, `saltlen: U32`, `ikm: @U8`, `ikmlen: U32` | `VOID` |
| 472 | `hkdf_sha256_expand` | `okm: @U8`, `okmlen: U32`, `prk: @U8`, `info: @U8`, `infolen: U32` | `INT32` |
| 532 | `hkdf_sha256` | `okm: @U8`, `okmlen: U32`, `salt: @U8`, `saltlen: U32`, `ikm: @U8`, `ikmlen: U32`, `info: @U8`, `infolen: U32` | `INT32` |

### X25519

| line | function | parameters | returns |
|---|---|---|---|
| 568 | `x25519_fe_zero` | `h: @Fe` | `VOID` |
| 577 | `x25519_fe_one` | `h: @Fe` | `VOID` |
| 583 | `x25519_fe_copy` | `h: @Fe`, `f: @Fe` | `VOID` |
| 593 | `x25519_fe_cswap` | `swap: U64`, `f: @Fe`, `g: @Fe` | `VOID` |
| 612 | `x25519_fe_add` | `h: @Fe`, `f: @Fe`, `g: @Fe` | `VOID` |
| 624 | `x25519_fe_sub` | `h: @Fe`, `f: @Fe`, `g: @Fe` | `VOID` |
| 671 | `x25519_fe_reduce` | `h: @Fe` | `VOID` |
| 707 | `x25519_fe_carry` | `h: @Fe` | `VOID` |
| 749 | `x25519_fe_mul` | `h: @Fe`, `f: @Fe`, `g: @Fe` | `VOID` |
| 792 | `x25519_fe_sqr` | `h: @Fe`, `f: @Fe` | `VOID` |
| 797 | `x25519_fe_mul121665` | `h: @Fe`, `f: @Fe` | `VOID` |
| 814 | `x25519_fe_invert` | `out: @Fe`, `z: @Fe` | `VOID` |
| 905 | `x25519_fe_frombytes` | `h: @Fe`, `s: @U8` | `VOID` |
| 923 | `x25519_fe_tobytes` | `s: @U8`, `h: @Fe` | `VOID` |
| 972 | `x25519_debug_rt` | `out: @U8`, `u_coord: @U8` | `VOID` |
| 979 | `x25519_debug_mul` | `out: @U8`, `a_bytes: @U8`, `b_bytes: @U8` | `VOID` |
| 990 | `x25519_debug_sub` | `out: @U8`, `a_bytes: @U8`, `b_bytes: @U8` | `VOID` |
| 1001 | `x25519_debug_mul121665` | `out: @U8`, `a_bytes: @U8` | `VOID` |
| 1010 | `x25519_debug_mul_inplace` | `out: @U8`, `u_bytes: @U8` | `VOID` |
| 1022 | `x25519_debug_one_mul` | `out: @U8`, `u_bytes: @U8` | `VOID` |
| 1033 | `x25519_debug_mul_inv` | `out: @U8`, `u_bytes: @U8` | `VOID` |
| 1044 | `x25519_debug_u_sqr` | `out: @U8`, `u_bytes: @U8` | `VOID` |
| 1053 | `x25519_debug_2u_sqr` | `out: @U8`, `u_bytes: @U8` | `VOID` |
| 1064 | `x25519_debug_cswap` | `out: @U8`, `a_bytes: @U8`, `b_bytes: @U8`, `swap_byte: U64` | `VOID` |
| 1074 | `x25519_debug_invert` | `out: @U8`, `a_bytes: @U8` | `VOID` |
| 1082 | `x25519` | `out: @U8`, `scalar: @U8`, `u_coord: @U8` | `VOID` |
| 1176 | `x25519_dump_state` | `out_x2: @U8`, `out_z2: @U8`, `out_x3: @U8`, `out_z3: @U8`, `out_x1: @U8`, `scalar: @U8`, `u_coord: @U8`, `n_iters: U32` | `VOID` |

### AES256_GCM

| line | function | parameters | returns |
|---|---|---|---|
| 1331 | `aes256_key_schedule` | `rk: @AES256RoundKeys`, `key: @U8` | `VOID` |
| 1391 | `aes_sbox_bs` | `b: U8` | `U8` |
| 1679 | `aes_xtime` | `b: U8` | `U8` |
| 1688 | `aes256_sub_bytes` | `state: @AESBlock` | `VOID` |
| 1699 | `aes256_shift_rows` | `state: @AESBlock` | `VOID` |
| 1723 | `aes256_mix_columns` | `state: @AESBlock` | `VOID` |
| 1753 | `aes256_encrypt_block` | `out: @AESBlock`, `inp: @AESBlock`, `rk: @AES256RoundKeys` | `VOID` |
| 1799 | `ghash_mul` | `result: @AESBlock`, `x: @AESBlock`, `y: @AESBlock` | `VOID` |
| 1851 | `aes256_gcm_encrypt` | `ciphertext: @U8`, `tag: @U8`, `key: @U8`, `iv: @U8`, `plaintext: @U8`, `pt_len: U32` | `S32` |
| 1989 | `aes256_gcm_encrypt_aad` | `ciphertext: @U8`, `tag: @U8`, `key: @U8`, `iv: @U8`, `plaintext: @U8`, `pt_len: U32`, `aad: @U8`, `aad_len: U32` | `S32` |
| 2145 | `aes256_gcm_decrypt_aad` | `plaintext: @U8`, `key: @U8`, `iv: @U8`, `ciphertext: @U8`, `ct_len: U32`, `aad: @U8`, `aad_len: U32`, `tag: @U8` | `S32` |
| 2317 | `aes256_gcm_decrypt` | `plaintext: @U8`, `key: @U8`, `iv: @U8`, `ciphertext: @U8`, `ct_len: U32`, `tag: @U8` | `S32` |

### SHA512

| line | function | parameters | returns |
|---|---|---|---|
| 2559 | `sha512_rotr` | `x: U64`, `n: U32` | `U64` |
| 2566 | `sha512_k_init` | - | `VOID` |
| 2650 | `load64_be` | `src: @U8` | `U64` |
| 2662 | `store64_be` | `dst: @U8`, `u: U64` | `VOID` |
| 2670 | `sha512_init` | `st: @Sha512State` | `VOID` |
| 2686 | `sha512_compress` | `st: @Sha512State`, `block: @U8` | `VOID` |
| 2766 | `sha512` | `out: @U8`, `msg: @U8`, `mlen: U32` | `VOID` |
| 2828 | `sha512_update` | `st: @Sha512State`, `msg: @U8`, `mlen: U32` | `VOID` |
| 2851 | `sha512_final` | `st: @Sha512State`, `out: @U8` | `VOID` |
| 2889 | `sha512_oneshot` | `msg: @U8`, `mlen: U32`, `out: @U8` | `VOID` |

### ED25519_NACL

| line | function | parameters | returns |
|---|---|---|---|
| 2948 | `ed_fe_neg` | `h: @Fe`, `f: @Fe` | `VOID` |
| 2955 | `ed_fe_par` | `f: @Fe` | `INT32` |
| 2964 | `ed_fe_eq` | `a: @Fe`, `b: @Fe` | `INT32` |
| 2983 | `ed_pow2523` | `o: @Fe`, `i: @Fe` | `VOID` |
| 2998 | `ed_add` | `p: @EdPt`, `q: @EdPt` | `VOID` |
| 3028 | `ed_cswap` | `p: @EdPt`, `q: @EdPt`, `b: U64` | `VOID` |
| 3036 | `ed_pack` | `r: @U8`, `p: @EdPt` | `VOID` |
| 3053 | `ed_scalarmult` | `p: @EdPt`, `q: @EdPt`, `s: @U8` | `VOID` |
| 3072 | `ed_scalarbase` | `p: @EdPt`, `s: @U8` | `VOID` |
| 3082 | `ed_modl` | `r: @U8`, `x: @INT64` | `VOID` |
| 3143 | `ed_sc_reduce` | `r: @U8` | `VOID` |
| 3160 | `ed_enc_strict` | `s: @U8` | `INT32` |
| 3205 | `ed_unpackneg` | `r: @EdPt`, `p: @U8` | `INT32` |
| 3260 | `ed25519_publickey` | `sk: @U8`, `pk: @U8` | `VOID` |
| 3275 | `ed25519_sign` | `sig: @U8`, `msg: @U8`, `mlen: U32`, `sk: @U8`, `pk: @U8` | `INT32` |
| 3346 | `ed25519_verify` | `sig: @U8`, `msg: @U8`, `mlen: U32`, `pk: @U8` | `INT32` |

### KECCAK

| line | function | parameters | returns |
|---|---|---|---|
| 3457 | `rol64` | `a: U64`, `n: U32` | `U64` |
| 3467 | `keccak_state_init` | `s: @KeccakState` | `VOID` |
| 3476 | `keccak_f1600` | `s: @KeccakState` | `VOID` |
| 3537 | `load64_le` | `src: @U8` | `U64` |
| 3548 | `store64_le` | `dst: @U8`, `u: U64` | `VOID` |
| 3557 | `keccak_absorb_block` | `s: @KeccakState`, `block: @U8`, `rate: U32` | `VOID` |
| 3568 | `keccak_squeeze_block` | `s: @KeccakState`, `out: @U8`, `rate: U32` | `VOID` |
| 3579 | `keccak_xof_absorb` | `s: @KeccakState`, `buf: @U8`, `buf_pos: U32`, `rate: U32`, `data: @U8`, `len: U32` | `U32` |
| 3604 | `keccak_xof_finalize` | `s: @KeccakState`, `buf: @U8`, `buf_pos: U32`, `rate: U32` | `VOID` |

### SHAKE128

| line | function | parameters | returns |
|---|---|---|---|
| 3636 | `shake128_init` | `s: @Shake128State` | `VOID` |
| 3648 | `shake128_absorb` | `s: @Shake128State`, `data: @U8`, `len: U32` | `VOID` |
| 3653 | `shake128_finalize` | `s: @Shake128State` | `VOID` |
| 3661 | `shake128_squeezeblock` | `s: @Shake128State`, `out: @U8` | `VOID` |

### SHAKE256

| line | function | parameters | returns |
|---|---|---|---|
| 3684 | `shake256_init` | `s: @Shake256State` | `VOID` |
| 3697 | `shake256_absorb` | `s: @Shake256State`, `data: @U8`, `len: U32` | `VOID` |
| 3703 | `shake256_finalize` | `s: @Shake256State` | `VOID` |
| 3711 | `shake256_squeeze` | `s: @Shake256State`, `out: @U8`, `outlen: U32` | `VOID` |
| 3744 | `shake256` | `out: @U8`, `outlen: U32`, `in: @U8`, `inlen: U32` | `VOID` |

### DILITHIUM_REDUCE

| line | function | parameters | returns |
|---|---|---|---|
| 3816 | `montgomery_reduce` | `a: INT64` | `INT32` |
| 3832 | `reduce32` | `a: INT32` | `INT32` |
| 3842 | `caddq` | `a: INT32` | `INT32` |
| 3847 | `freeze` | `a: INT32` | `INT32` |

### DILITHIUM_NTT

| line | function | parameters | returns |
|---|---|---|---|
| 3897 | `ntt` | `a: @INT32` | `VOID` |
| 3928 | `invntt_tomont` | `a: @INT32` | `VOID` |

### DILITHIUM_POLY

| line | function | parameters | returns |
|---|---|---|---|
| 3974 | `poly_zero` | `p: @Poly` | `VOID` |
| 3983 | `poly_copy` | `c: @Poly`, `a: @Poly` | `VOID` |
| 3992 | `poly_add` | `c: @Poly`, `a: @Poly`, `b: @Poly` | `VOID` |
| 4001 | `poly_sub` | `c: @Poly`, `a: @Poly`, `b: @Poly` | `VOID` |
| 4010 | `poly_shiftl` | `a: @Poly` | `VOID` |
| 4019 | `poly_ntt` | `a: @Poly` | `VOID` |
| 4024 | `poly_invntt_tomont` | `a: @Poly` | `VOID` |
| 4029 | `poly_pointwise_montgomery` | `c: @Poly`, `a: @Poly`, `b: @Poly` | `VOID` |
| 4038 | `poly_reduce` | `a: @Poly` | `VOID` |
| 4047 | `poly_caddq` | `a: @Poly` | `VOID` |

### DILITHIUM_SAMPLE

| line | function | parameters | returns |
|---|---|---|---|
| 4067 | `stream128_init` | `s: @Shake128State`, `seed: @U8`, `nonce: U32` | `VOID` |
| 4077 | `stream256_init` | `s: @Shake256State`, `seed: @U8`, `seedlen: U32`, `nonce: U32` | `VOID` |
| 4091 | `rej_uniform` | `a: @INT32`, `len: U32`, `buf: @U8`, `buflen: U32` | `U32` |
| 4116 | `poly_uniform` | `a: @Poly`, `seed: @U8`, `nonce: U32` | `VOID` |
| 4149 | `rej_eta` | `a: @INT32`, `len: U32`, `buf: @U8`, `buflen: U32` | `U32` |
| 4179 | `poly_uniform_eta` | `a: @Poly`, `seed: @U8`, `nonce: U32` | `VOID` |
| 4204 | `polyz_unpack` | `r: @Poly`, `a: @U8` | `VOID` |
| 4227 | `poly_uniform_gamma1` | `a: @Poly`, `seed: @U8`, `nonce: U32` | `VOID` |
| 4244 | `poly_challenge` | `c: @Poly`, `seed: @U8` | `VOID` |

### DILITHIUM_PACK

| line | function | parameters | returns |
|---|---|---|---|
| 4316 | `polyt1_pack` | `r: @U8`, `a: @Poly` | `VOID` |
| 4336 | `polyt1_unpack` | `r: @Poly`, `a: @U8` | `VOID` |
| 4351 | `polyt0_pack` | `r: @U8`, `a: @Poly` | `VOID` |
| 4387 | `polyt0_unpack` | `r: @Poly`, `a: @U8` | `VOID` |
| 4420 | `polyeta_pack` | `r: @U8`, `a: @Poly` | `VOID` |
| 4446 | `polyeta_unpack` | `r: @Poly`, `a: @U8` | `VOID` |
| 4463 | `polyz_pack` | `r: @U8`, `a: @Poly` | `VOID` |
| 4481 | `polyw1_pack` | `r: @U8`, `a: @Poly` | `VOID` |
| 4492 | `polyveck_add` | `c: @Polyveck`, `a: @Polyveck`, `b: @Polyveck` | `VOID` |
| 4500 | `polyveck_sub` | `c: @Polyveck`, `a: @Polyveck`, `b: @Polyveck` | `VOID` |
| 4508 | `polyvecl_add` | `c: @Polyvecl`, `a: @Polyvecl`, `b: @Polyvecl` | `VOID` |
| 4516 | `polyveck_reduce` | `a: @Polyveck` | `VOID` |
| 4524 | `polyvecl_reduce` | `a: @Polyvecl` | `VOID` |
| 4532 | `polyveck_caddq` | `a: @Polyveck` | `VOID` |
| 4540 | `polyveck_shiftl` | `a: @Polyveck` | `VOID` |
| 4548 | `polyveck_ntt` | `a: @Polyveck` | `VOID` |
| 4556 | `polyvecl_ntt` | `a: @Polyvecl` | `VOID` |
| 4564 | `polyveck_invntt_tomont` | `a: @Polyveck` | `VOID` |
| 4572 | `polyvecl_invntt_tomont` | `a: @Polyvecl` | `VOID` |
| 4581 | `polyvecl_pointwise_acc_montgomery` | `c: @Poly`, `u: @Polyvecl`, `v: @Polyvecl` | `VOID` |
| 4596 | `polyveck_pack_w1` | `r: @U8`, `w1: @Polyveck` | `VOID` |
| 4606 | `polyveck_decompose` | `v1: @Polyveck`, `v0: @Polyveck`, `v: @Polyveck` | `VOID` |
| 4615 | `polyvecl_chknorm` | `v: @Polyvecl`, `B: INT32` | `S32` |
| 4629 | `polyveck_chknorm` | `v: @Polyveck`, `B: INT32` | `S32` |
| 4643 | `polyveck_make_hint` | `h: @Polyveck`, `v0: @Polyveck`, `v1: @Polyveck` | `S32` |
| 4654 | `polyveck_use_hint` | `w: @Polyveck`, `v: @Polyveck`, `h: @Polyveck` | `VOID` |
| 4662 | `pack_h` | `r: @U8`, `h: @Polyveck` | `VOID` |
| 4695 | `power2round` | `a0: @INT32`, `a1: @INT32`, `a: INT32` | `VOID` |
| 4704 | `decompose` | `a0: @INT32`, `a1: @INT32`, `a: INT32` | `VOID` |
| 4718 | `make_hint` | `z: INT32`, `r: INT32` | `U32` |
| 4732 | `use_hint` | `a: INT32`, `hint: U32` | `INT32` |
| 4746 | `poly_chknorm` | `a: @Poly`, `B: INT32` | `S32` |
| 4766 | `poly_decompose` | `a1: @Poly`, `a0: @Poly`, `a: @Poly` | `VOID` |
| 4779 | `poly_power2round` | `a1: @Poly`, `a0: @Poly`, `a: @Poly` | `VOID` |
| 4792 | `poly_make_hint` | `h: @Poly`, `a0: @Poly`, `a1: @Poly` | `U32` |
| 4806 | `poly_use_hint` | `b: @Poly`, `a: @Poly`, `h: @Poly` | `VOID` |
| 4821 | `pack_pk` | `pk: @U8`, `rho: @U8`, `t1: @Polyveck` | `VOID` |
| 4835 | `unpack_pk` | `rho: @U8`, `t1: @Polyveck`, `pk: @U8` | `VOID` |
| 4848 | `pack_sk` | `sk: @U8`, `rho: @U8`, `K_seed: @U8`, `tr: @U8`, `t0: @Polyveck`, `s1: @Polyvecl`, `s2: @Polyveck` | `VOID` |
| 4886 | `unpack_sk` | `rho: @U8`, `K_seed: @U8`, `tr: @U8`, `t0: @Polyveck`, `s1: @Polyvecl`, `s2: @Polyveck`, `sk: @U8` | `VOID` |

### DILITHIUM_KEYGEN

| line | function | parameters | returns |
|---|---|---|---|
| 4925 | `crypto_sign_keypair` | `pk: @U8`, `sk: @U8`, `xi: @U8` | `VOID` |
| 5023 | `_dbg_keygen_step4` | `rho: @U8`, `rho_prime: @U8` | `VOID` |

### DILITHIUM_SIGN

| line | function | parameters | returns |
|---|---|---|---|
| 5087 | `_mldsa87_mu` | `out: @U8`, `tr: @U8`, `hdr: @U8`, `hdrlen: U64`, `ctx: @U8`, `ctxlen: U64`, `m: @U8`, `mlen: U64` | `VOID` |
| 5100 | `_mldsa87_sign_core` | `sig: @U8`, `sk: @U8`, `rnd: @U8` | `S32` |
| 5323 | `crypto_sign` | `sig: @U8`, `m: @U8`, `mlen: U32`, `sk: @U8`, `rnd: @U8` | `S32` |

### DILITHIUM_VERIFY

| line | function | parameters | returns |
|---|---|---|---|
| 5361 | `_vfy_unpack_h` | `h: @Polyveck`, `src: @U8` | `S32` |
| 5423 | `_mldsa87_verify_core` | `sig: @U8`, `siglen: U64`, `pk: @U8` | `S32` |
| 5531 | `crypto_verify` | `sig: @U8`, `siglen: U32`, `m: @U8`, `mlen: U32`, `pk: @U8` | `S32` |

### MLDSA87_FIPS204_API

| line | function | parameters | returns |
|---|---|---|---|
| 5568 | `_mldsa87_sha512_oidph` | `m: @U8`, `mlen: U64` | `VOID` |
| 5588 | `mldsa87_sign_internal` | `sig: @U8`, `mp: @U8`, `mplen: U64`, `sk: @U8`, `rnd: @U8` | `S32` |
| 5599 | `mldsa87_sign_ctx` | `sig: @U8`, `m: @U8`, `mlen: U64`, `ctx: @U8`, `ctxlen: U64`, `sk: @U8`, `rnd: @U8` | `S32` |
| 5615 | `mldsa87_sign_mu` | `sig: @U8`, `mu: @U8`, `sk: @U8`, `rnd: @U8` | `S32` |
| 5623 | `mldsa87_hash_sign_sha512` | `sig: @U8`, `m: @U8`, `mlen: U64`, `ctx: @U8`, `ctxlen: U64`, `sk: @U8`, `rnd: @U8` | `S32` |
| 5641 | `mldsa87_prehash_sign` | `sig: @U8`, `oidph: @U8`, `oidphlen: U64`, `ctx: @U8`, `ctxlen: U64`, `sk: @U8`, `rnd: @U8` | `S32` |
| 5659 | `mldsa87_verify_internal` | `sig: @U8`, `siglen: U64`, `mp: @U8`, `mplen: U64`, `pk: @U8` | `S32` |
| 5674 | `mldsa87_verify_ctx` | `sig: @U8`, `siglen: U64`, `m: @U8`, `mlen: U64`, `ctx: @U8`, `ctxlen: U64`, `pk: @U8` | `S32` |
| 5694 | `mldsa87_verify_mu` | `sig: @U8`, `siglen: U64`, `mu: @U8`, `pk: @U8` | `S32` |
| 5702 | `mldsa87_hash_verify_sha512` | `sig: @U8`, `siglen: U64`, `m: @U8`, `mlen: U64`, `ctx: @U8`, `ctxlen: U64`, `pk: @U8` | `S32` |
| 5723 | `mldsa87_prehash_verify` | `sig: @U8`, `siglen: U64`, `oidph: @U8`, `oidphlen: U64`, `ctx: @U8`, `ctxlen: U64`, `pk: @U8` | `S32` |

## `src/mlkem1024.uagl`


### FIPS202

| line | function | parameters | returns |
|---|---|---|---|
| 77 | `mlkem_keccak_f1600` | `st: @U64` | `VOID` |
| 138 | `mlkem_keccak_init` | `st: @U64` | `VOID` |
| 147 | `mlkem_keccak_xor_byte` | `st: @U64`, `pos: U64`, `b: U64` | `VOID` |
| 159 | `mlkem_keccak_absorb` | `st: @U64`, `pos: U64`, `rate: U64`, `inp: @U8`, `inlen: U64` | `U64` |
| 179 | `mlkem_keccak_finalize` | `st: @U64`, `pos: U64`, `rate: U64`, `ds: U64` | `U64` |
| 192 | `mlkem_keccak_squeeze` | `st: @U64`, `pos: U64`, `rate: U64`, `out: @U8`, `outlen: U64` | `U64` |
| 215 | `mlkem_sha3_256` | `out: @U8`, `inp: @U8`, `inlen: U64` | `VOID` |
| 225 | `mlkem_sha3_512` | `out: @U8`, `inp: @U8`, `inlen: U64` | `VOID` |
| 235 | `mlkem_sha3_512_2` | `out: @U8`, `in1: @U8`, `len1: U64`, `in2: @U8`, `len2: U64` | `VOID` |
| 246 | `mlkem_shake128` | `out: @U8`, `outlen: U64`, `inp: @U8`, `inlen: U64` | `VOID` |
| 256 | `mlkem_shake256` | `out: @U8`, `outlen: U64`, `inp: @U8`, `inlen: U64` | `VOID` |
| 267 | `mlkem_shake256_2` | `out: @U8`, `outlen: U64`, `in1: @U8`, `len1: U64`, `in2: @U8`, `len2: U64` | `VOID` |

### MLKEM_POLY

| line | function | parameters | returns |
|---|---|---|---|
| 323 | `mlkem_mont_reduce` | `a: INT64` | `INT64` |
| 332 | `mlkem_barrett` | `a: INT64` | `INT64` |
| 339 | `mlkem_fqmul` | `a: INT64`, `b: INT64` | `INT64` |
| 351 | `mlkem_poly_reduce` | `r: @INT32` | `VOID` |
| 363 | `mlkem_poly_tomont` | `r: @INT32` | `VOID` |
| 375 | `mlkem_poly_add` | `r: @INT32`, `a: @INT32`, `b: @INT32` | `VOID` |
| 384 | `mlkem_poly_sub` | `r: @INT32`, `a: @INT32`, `b: @INT32` | `VOID` |
| 397 | `mlkem_poly_ntt` | `r: @INT32` | `VOID` |
| 433 | `mlkem_poly_invntt` | `r: @INT32` | `VOID` |
| 485 | `mlkem_basemul` | `r: @INT32`, `a: @INT32`, `b: @INT32`, `o: U64`, `zeta: INT64`, `acc: U64` | `VOID` |
| 517 | `mlkem_poly_basemul` | `r: @INT32`, `a: @INT32`, `b: @INT32`, `acc: U64` | `VOID` |
| 542 | `mlkem_poly_tobytes` | `r: @U8`, `a: @INT32` | `VOID` |
| 577 | `mlkem_poly_frombytes` | `r: @INT32`, `a: @U8` | `VOID` |
| 604 | `mlkem_poly_frommsg` | `r: @INT32`, `msg: @U8` | `VOID` |
| 627 | `mlkem_poly_tomsg` | `msg: @U8`, `a: @INT32` | `VOID` |

### MLKEM_COMPRESS

| line | function | parameters | returns |
|---|---|---|---|
| 670 | `mlkem_poly_compress` | `r: @U8`, `a: @INT32`, `d: U64` | `VOID` |
| 722 | `mlkem_poly_decompress` | `r: @INT32`, `a: @U8`, `d: U64` | `VOID` |
| 749 | `mlkem_polyvec_compress` | `r: @U8`, `a: @INT32`, `k: U64`, `du: U64` | `VOID` |
| 767 | `mlkem_polyvec_decompress` | `r: @INT32`, `a: @U8`, `k: U64`, `du: U64` | `VOID` |

### MLKEM_POLYVEC

| line | function | parameters | returns |
|---|---|---|---|
| 793 | `mlkem_polyvec_ntt` | `v: @INT32`, `k: U64` | `VOID` |
| 805 | `mlkem_polyvec_invntt` | `v: @INT32`, `k: U64` | `VOID` |
| 817 | `mlkem_polyvec_reduce` | `v: @INT32`, `k: U64` | `VOID` |
| 830 | `mlkem_polyvec_add` | `r: @INT32`, `a: @INT32`, `b: @INT32`, `k: U64` | `VOID` |
| 842 | `mlkem_polyvec_basemul_acc` | `r: @INT32`, `a: @INT32`, `b: @INT32`, `k: U64` | `VOID` |
| 859 | `mlkem_polyvec_tobytes` | `r: @U8`, `a: @INT32`, `k: U64` | `VOID` |
| 876 | `mlkem_polyvec_frombytes` | `r: @INT32`, `a: @U8`, `k: U64` | `VOID` |

### MLKEM_NOISE

| line | function | parameters | returns |
|---|---|---|---|
| 903 | `mlkem_cbd` | `r: @INT32`, `buf: @U8`, `eta: U64` | `VOID` |
| 968 | `mlkem_getnoise` | `r: @INT32`, `seed: @U8`, `nonce: U64`, `eta: U64` | `VOID` |

### MLKEM_GEN_MATRIX

| line | function | parameters | returns |
|---|---|---|---|
| 991 | `mlkem_gen_matrix` | `a: @INT32`, `rho: @U8`, `transposed: U64`, `k: U64` | `VOID` |

### MLKEM_VERIFY

| line | function | parameters | returns |
|---|---|---|---|
| 1070 | `mlkem_verify` | `a: @U8`, `b: @U8`, `n: U64` | `U64` |
| 1088 | `mlkem_cmov` | `dst: @U8`, `src: @U8`, `n: U64`, `cnd: U64` | `VOID` |

### MLKEM_INDCPA

| line | function | parameters | returns |
|---|---|---|---|
| 1122 | `mlkem_indcpa_keypair` | `pk: @U8`, `sk: @U8`, `d: @U8`, `k: U64`, `eta1: U64` | `VOID` |
| 1188 | `mlkem_indcpa_enc` | `ct: @U8`, `msg: @U8`, `pk: @U8`, `coins: @U8`, `k: U64`, `eta1: U64`, `du: U64`, `dv: U64` | `VOID` |
| 1260 | `mlkem_indcpa_dec` | `msg: @U8`, `ct: @U8`, `sk: @U8`, `k: U64`, `du: U64`, `dv: U64` | `VOID` |

### MLKEM

| line | function | parameters | returns |
|---|---|---|---|
| 1299 | `mlkem_check_pk` | `pk: @U8`, `k: U64` | `INT64` |
| 1315 | `mlkem_check_sk` | `sk: @U8`, `k: U64` | `INT64` |
| 1337 | `mlkem_keypair_internal` | `pk: @U8`, `sk: @U8`, `coins: @U8`, `k: U64`, `eta1: U64` | `INT64` |
| 1360 | `mlkem_enc_internal` | `ct: @U8`, `ss: @U8`, `pk: @U8`, `coins: @U8`, `k: U64`, `eta1: U64`, `du: U64`, `dv: U64` | `INT64` |
| 1389 | `mlkem_dec_internal` | `ss: @U8`, `ct: @U8`, `sk: @U8`, `k: U64`, `eta1: U64`, `du: U64`, `dv: U64` | `INT64` |
| 1438 | `mlkem_stack_scrub` | `z0: U64`, `z1: U64`, `z2: U64`, `z3: U64`, `z4: U64`, `z5: U64`, `z6: U64`, `z7: U64` | `VOID` |
| 1445 | `jade_kem_mlkem_mlkem512_aarch64_uagl_keypair_derand` | `public_key: @U8`, `secret_key: @U8`, `coins: @U8` | `INT64` |
| 1452 | `jade_kem_mlkem_mlkem512_aarch64_uagl_enc_derand` | `ciphertext: @U8`, `shared_secret: @U8`, `public_key: @U8`, `coins: @U8` | `INT64` |
| 1459 | `jade_kem_mlkem_mlkem512_aarch64_uagl_dec` | `shared_secret: @U8`, `ciphertext: @U8`, `secret_key: @U8` | `INT64` |
| 1466 | `jade_kem_mlkem_mlkem512_aarch64_uagl_check_pk` | `public_key: @U8` | `INT64` |
| 1472 | `jade_kem_mlkem_mlkem512_aarch64_uagl_check_sk` | `secret_key: @U8` | `INT64` |
| 1479 | `mlkem512_keypair_derand` | `pk: @U8`, `sk: @U8`, `coins: @U8` | `INT64` |
| 1485 | `mlkem512_enc_derand` | `ct: @U8`, `ss: @U8`, `pk: @U8`, `coins: @U8` | `INT64` |
| 1491 | `mlkem512_dec` | `ss: @U8`, `ct: @U8`, `sk: @U8` | `INT64` |
| 1497 | `mlkem512_check_pk` | `pk: @U8` | `INT64` |
| 1503 | `mlkem512_check_sk` | `sk: @U8` | `INT64` |
| 1510 | `jade_kem_mlkem_mlkem768_aarch64_uagl_keypair_derand` | `public_key: @U8`, `secret_key: @U8`, `coins: @U8` | `INT64` |
| 1517 | `jade_kem_mlkem_mlkem768_aarch64_uagl_enc_derand` | `ciphertext: @U8`, `shared_secret: @U8`, `public_key: @U8`, `coins: @U8` | `INT64` |
| 1524 | `jade_kem_mlkem_mlkem768_aarch64_uagl_dec` | `shared_secret: @U8`, `ciphertext: @U8`, `secret_key: @U8` | `INT64` |
| 1531 | `jade_kem_mlkem_mlkem768_aarch64_uagl_check_pk` | `public_key: @U8` | `INT64` |
| 1537 | `jade_kem_mlkem_mlkem768_aarch64_uagl_check_sk` | `secret_key: @U8` | `INT64` |
| 1544 | `mlkem768_keypair_derand` | `pk: @U8`, `sk: @U8`, `coins: @U8` | `INT64` |
| 1550 | `mlkem768_enc_derand` | `ct: @U8`, `ss: @U8`, `pk: @U8`, `coins: @U8` | `INT64` |
| 1556 | `mlkem768_dec` | `ss: @U8`, `ct: @U8`, `sk: @U8` | `INT64` |
| 1562 | `mlkem768_check_pk` | `pk: @U8` | `INT64` |
| 1568 | `mlkem768_check_sk` | `sk: @U8` | `INT64` |
| 1575 | `jade_kem_mlkem_mlkem1024_aarch64_uagl_keypair_derand` | `public_key: @U8`, `secret_key: @U8`, `coins: @U8` | `INT64` |
| 1582 | `jade_kem_mlkem_mlkem1024_aarch64_uagl_enc_derand` | `ciphertext: @U8`, `shared_secret: @U8`, `public_key: @U8`, `coins: @U8` | `INT64` |
| 1589 | `jade_kem_mlkem_mlkem1024_aarch64_uagl_dec` | `shared_secret: @U8`, `ciphertext: @U8`, `secret_key: @U8` | `INT64` |
| 1596 | `jade_kem_mlkem_mlkem1024_aarch64_uagl_check_pk` | `public_key: @U8` | `INT64` |
| 1602 | `jade_kem_mlkem_mlkem1024_aarch64_uagl_check_sk` | `secret_key: @U8` | `INT64` |
| 1609 | `mlkem1024_keypair_derand` | `pk: @U8`, `sk: @U8`, `coins: @U8` | `INT64` |
| 1615 | `mlkem1024_enc_derand` | `ct: @U8`, `ss: @U8`, `pk: @U8`, `coins: @U8` | `INT64` |
| 1621 | `mlkem1024_dec` | `ss: @U8`, `ct: @U8`, `sk: @U8` | `INT64` |
| 1627 | `mlkem1024_check_pk` | `pk: @U8` | `INT64` |
| 1633 | `mlkem1024_check_sk` | `sk: @U8` | `INT64` |
