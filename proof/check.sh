#!/bin/sh
# UAGL ─ check.sh
#
# Copyright (c) 2026 Samet Doğan
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
# Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
# Commercial use needs a separate licence from Samet Doğan.

# usage: sh check.sh [SOURCE.uagl ASSEMBLY.s]     default: the source and the assembly of this repository
#
# 1. extracts the models from the source and compares every function with the assembly; for the two signing cores,
#    whose theorems do not cover the range check of s1 and s2 yet, prints the difference from the proved program
# 2. checks the assembly of ML-KEM, ML-DSA and SHA-512 for branches, addresses, divisions and shifts that depend on a secret
# 3. compiles every file on its own: EasyCrypt does not re-check the proofs of a required file
full() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
SRC=${1:+$(full "$1")}; ASM=${2:+$(full "$2")}
cd "$(dirname "$0")" || exit 2
SRC=${SRC:-../src/primitives.uagl}; ASM=${ASM:-../asm/primitives.s}
TMP=$(mktemp -d) || exit 2
trap 'rm -rf "$TMP"' EXIT

python3 tools/uagl2ec.py "$SRC" extracted/Keccakf1600_UAGL.ec UKeccak keccak_f1600 --asm "$ASM" || exit 1
python3 tools/uagl2ec.py "$SRC" extracted/Mlkem_UAGL.ec UMlkem \
  mlkem_poly_reduce mlkem_poly_tomont mlkem_poly_ntt mlkem_poly_invntt \
  mlkem_poly_add mlkem_poly_sub mlkem_poly_basemul \
  mlkem_polyvec_ntt mlkem_polyvec_invntt mlkem_polyvec_reduce mlkem_polyvec_add \
  mlkem_polyvec_basemul_acc \
  mlkem_poly_tobytes mlkem_poly_frombytes mlkem_poly_frommsg mlkem_poly_tomsg \
  mlkem_polyvec_tobytes mlkem_polyvec_frombytes \
  mlkem_poly_compress mlkem_poly_decompress mlkem_polyvec_compress mlkem_polyvec_decompress \
  mlkem_cbd \
  --region r=256 --region a=256 --region b=256 --region 'v=256*k' \
  --region 'mlkem_polyvec_add.r=256*k' --region 'mlkem_polyvec_add.a=256*k' \
  --region 'mlkem_polyvec_add.b=256*k' --region 'mlkem_polyvec_basemul_acc.a=256*k' \
  --region 'mlkem_polyvec_basemul_acc.b=256*k' \
  --region mlkem_poly_tobytes.r=384 --region mlkem_poly_frombytes.a=384 --region msg=32 \
  --region 'mlkem_polyvec_tobytes.r=384*k' --region 'mlkem_polyvec_tobytes.a=256*k' \
  --region 'mlkem_polyvec_frombytes.r=256*k' --region 'mlkem_polyvec_frombytes.a=384*k' \
  --region 'mlkem_poly_compress.r=32*d' --region 'mlkem_poly_decompress.a=32*d' \
  --region 'mlkem_polyvec_compress.r=32*du*k' --region 'mlkem_polyvec_compress.a=256*k' \
  --region 'mlkem_polyvec_decompress.r=256*k' --region 'mlkem_polyvec_decompress.a=32*du*k' \
  --region 'mlkem_cbd.buf=64*eta' \
  --asm "$ASM" || exit 1
python3 tools/uagl2ec.py "$SRC" extracted/Sponge_UAGL.ec USponge \
  shake128_init shake128_absorb shake128_finalize shake128_squeezeblock shake256 \
  mlkem_sha3_256 mlkem_sha3_512 mlkem_shake256_2 \
  --use Keccakf1600_UAGL.UKeccak=keccak_f1600 \
  --region src=8 --region dst=8 --region 'block=1*rate' --region 'buf=1*rate' \
  --region 'data=1*len' --region 'out=1*outlen' --region 'keccak_squeeze_block.out=1*rate' \
  --region shake128_squeezeblock.out=168 --region 'shake256.in=1*inlen' \
  --region mlkem_sha3_256.out=32 --region mlkem_sha3_512.out=64 \
  --region 'in1=1*len1' --region 'in2=1*len2' --asm "$ASM" || exit 1
python3 tools/uagl2ec.py "$SRC" extracted/MlkemGen_UAGL.ec UMlkemGen mlkem_gen_matrix mlkem_getnoise \
  --use Sponge_UAGL.USponge=shake128_init,shake128_absorb,shake128_finalize,shake128_squeezeblock,mlkem_shake256_2 \
  --use Mlkem_UAGL.UMlkem=mlkem_cbd \
  --region 'a=256*k*k' --region r=256 --region rho=32 --region seed=32 \
  --region 'shake128_absorb.data=1*len' --region shake128_squeezeblock.out=168 \
  --region 'mlkem_shake256_2.out=1*outlen' --region 'in1=1*len1' --region 'in2=1*len2' \
  --region 'mlkem_cbd.buf=64*eta' --asm "$ASM" || exit 1
python3 tools/uagl2ec.py "$SRC" extracted/MlkemKem_UAGL.ec UMlkemKem \
  mlkem_check_pk mlkem_check_sk mlkem_keypair_internal mlkem_enc_internal mlkem_dec_internal \
  --use Sponge_UAGL.USponge=mlkem_sha3_256,mlkem_sha3_512,mlkem_shake256_2 \
  --use MlkemGen_UAGL.UMlkemGen=mlkem_gen_matrix,mlkem_getnoise \
  --use Mlkem_UAGL.UMlkem=mlkem_polyvec_ntt,mlkem_polyvec_invntt,mlkem_polyvec_basemul_acc,mlkem_polyvec_add,mlkem_polyvec_reduce,mlkem_polyvec_tobytes,mlkem_polyvec_frombytes,mlkem_polyvec_compress,mlkem_polyvec_decompress,mlkem_poly_tomont,mlkem_poly_invntt,mlkem_poly_add,mlkem_poly_sub,mlkem_poly_reduce,mlkem_poly_frommsg,mlkem_poly_tomsg,mlkem_poly_compress,mlkem_poly_decompress \
  --region 'pk=384*k+32' --region d=32 --region 'mlkem_indcpa_keypair.sk=384*k' --region 'mlkem_indcpa_dec.sk=384*k' \
  --region 'sk=768*k+96' --region 'mlkem_keypair_internal.coins=64' --region coins=32 --region msg=32 --region ss=32 \
  --region 'ct=32*du*k+32*dv' --region 'mlkem_verify.a=1*n' --region 'mlkem_verify.b=1*n' --region 'dst=1*n' --region 'src=1*n' \
  --region mlkem_sha3_512.out=64 --region mlkem_sha3_256.out=32 --region 'mlkem_shake256_2.out=1*outlen' \
  --region 'in1=1*len1' --region 'in2=1*len2' --region 'data=1*len' \
  --region 'mlkem_gen_matrix.a=256*k*k' --region rho=32 --region seed=32 \
  --region r=256 --region a=256 --region b=256 --region 'v=256*k' \
  --region 'mlkem_polyvec_add.r=256*k' --region 'mlkem_polyvec_add.a=256*k' --region 'mlkem_polyvec_add.b=256*k' \
  --region 'mlkem_polyvec_basemul_acc.a=256*k' --region 'mlkem_polyvec_basemul_acc.b=256*k' \
  --region 'mlkem_polyvec_tobytes.r=384*k' --region 'mlkem_polyvec_tobytes.a=256*k' \
  --region 'mlkem_polyvec_frombytes.r=256*k' --region 'mlkem_polyvec_frombytes.a=384*k' \
  --region 'mlkem_poly_compress.r=32*d' --region 'mlkem_poly_decompress.a=32*d' \
  --region 'mlkem_polyvec_compress.r=32*du*k' --region 'mlkem_polyvec_compress.a=256*k' \
  --region 'mlkem_polyvec_decompress.r=256*k' --region 'mlkem_polyvec_decompress.a=32*du*k' \
  --asm "$ASM" || exit 1
for L in "512 800 1632 768" "768 1184 2400 1088" "1024 1568 3168 1568"; do   # n, |ek|, |dk|, |c|
  set -- $L; J=jade_kem_mlkem_mlkem${1}_aarch64_uagl; A=mlkem$1
  python3 tools/uagl2ec.py "$SRC" extracted/Mlkem${1}_UAGL.ec UMlkem$1 \
    ${J}_keypair_derand ${J}_enc_derand ${J}_dec ${J}_check_pk ${J}_check_sk \
    ${A}_keypair_derand ${A}_enc_derand ${A}_dec ${A}_check_pk ${A}_check_sk \
    --use MlkemKem_UAGL.UMlkemKem=mlkem_check_pk,mlkem_check_sk,mlkem_keypair_internal,mlkem_enc_internal,mlkem_dec_internal \
    --region public_key=$2 --region secret_key=$3 --region ciphertext=$4 --region shared_secret=32 \
    --region pk=$2 --region sk=$3 --region ct=$4 --region ss=32 --region coins=32 \
    --region ${J}_keypair_derand.coins=64 --region ${A}_keypair_derand.coins=64 \
    --region 'mlkem_check_pk.pk=384*k+32' --region 'mlkem_check_sk.sk=768*k+96' \
    --region 'mlkem_keypair_internal.pk=384*k+32' --region 'mlkem_keypair_internal.sk=768*k+96' \
    --region mlkem_keypair_internal.coins=64 \
    --region 'mlkem_enc_internal.ct=32*du*k+32*dv' --region 'mlkem_enc_internal.pk=384*k+32' \
    --region 'mlkem_dec_internal.ct=32*du*k+32*dv' --region 'mlkem_dec_internal.sk=768*k+96' \
    --asm "$ASM" || exit 1
done
for S in 87 65; do
  P= ETA=96 W1=1024 HINT=83
  [ $S = 65 ] && P=mldsa65_ ETA=128 W1=768 HINT=61
  F=; for f in montgomery_reduce reduce32 caddq freeze ntt invntt_tomont \
    poly_zero poly_copy poly_add poly_sub poly_shiftl poly_ntt poly_invntt_tomont \
    poly_pointwise_montgomery poly_reduce poly_caddq \
    polyveck_add polyveck_sub polyvecl_add polyveck_reduce polyvecl_reduce polyveck_caddq polyveck_shiftl \
    polyveck_ntt polyvecl_ntt polyveck_invntt_tomont polyvecl_invntt_tomont \
    polyvecl_pointwise_acc_montgomery \
    power2round decompose make_hint use_hint \
    poly_chknorm poly_power2round poly_decompose poly_make_hint poly_use_hint \
    polyveck_decompose polyveck_make_hint polyveck_use_hint polyveck_chknorm polyvecl_chknorm \
    polyt1_pack polyt1_unpack polyt0_pack polyt0_unpack polyeta_pack polyeta_unpack \
    polyz_pack polyz_unpack polyw1_pack polyveck_pack_w1 pack_h _vfy_unpack_h; do F="$F $P$f"; done
  python3 tools/uagl2ec.py "$SRC" mldsa/extracted/Mldsa${S}_UAGL.ec UMldsa$S $F --region a=256 \
    --region ${P}power2round.a0=1 --region ${P}power2round.a1=1 \
    --region ${P}decompose.a0=1 --region ${P}decompose.a1=1 \
    --region ${P}polyt1_pack.r=320 --region ${P}polyt1_unpack.a=320 \
    --region ${P}polyt0_pack.r=416 --region ${P}polyt0_unpack.a=416 \
    --region ${P}polyeta_pack.r=$ETA --region ${P}polyeta_unpack.a=$ETA \
    --region ${P}polyz_pack.r=640 --region ${P}polyz_unpack.a=640 \
    --region ${P}polyw1_pack.r=128 --region ${P}polyveck_pack_w1.r=$W1 \
    --region ${P}pack_h.r=$HINT --region ${P}_vfy_unpack_h.src=$HINT \
    --asm "$ASM" || exit 1
done
for S in 87 65; do
  P= CT=64; [ $S = 65 ] && P=mldsa65_ CT=48
  python3 tools/uagl2ec.py "$SRC" mldsa/extracted/Mldsa${S}Gen_UAGL.ec UMldsa${S}Gen \
    ${P}stream128_init ${P}stream256_init ${P}rej_uniform ${P}rej_eta \
    ${P}poly_uniform ${P}poly_uniform_eta ${P}poly_uniform_gamma1 ${P}poly_challenge \
    --use Sponge_UAGL.USponge=shake128_init,shake128_absorb,shake128_finalize,shake128_squeezeblock,shake256_init,shake256_absorb,shake256_finalize,keccak_squeeze_block \
    --use Mldsa${S}_UAGL.UMldsa${S}=${P}polyz_unpack \
    --region ${P}stream128_init.seed=32 --region "${P}stream256_init.seed=1*seedlen" \
    --region 'a=1*len' --region 'buf=1*buflen' \
    --region ${P}poly_uniform.seed=32 --region ${P}poly_uniform_eta.seed=64 --region ${P}poly_uniform_gamma1.seed=64 \
    --region ${P}poly_challenge.seed=$CT --region 'shake128_absorb.data=1*len' --region 'shake256_absorb.data=1*len' \
    --region shake128_squeezeblock.out=168 --region 'keccak_squeeze_block.out=1*rate' --region ${P}polyz_unpack.a=640 \
    --asm "$ASM" || exit 1
done
for S in 87 65; do
  P= PK=2592 SK=4896 ETA=96; [ $S = 65 ] && P=mldsa65_ PK=1952 SK=4032 ETA=128
  python3 tools/uagl2ec.py "$SRC" mldsa/extracted/Mldsa${S}Enc_UAGL.ec UMldsa${S}Enc \
    ${P}pack_pk ${P}unpack_pk ${P}pack_sk ${P}unpack_sk \
    --use Mldsa${S}_UAGL.UMldsa${S}=${P}polyt1_pack,${P}polyt1_unpack,${P}polyt0_pack,${P}polyt0_unpack,${P}polyeta_pack,${P}polyeta_unpack \
    --region pk=$PK --region sk=$SK --region rho=32 --region K_seed=32 --region tr=64 \
    --region ${P}polyt1_pack.r=320 --region ${P}polyt1_unpack.a=320 \
    --region ${P}polyt0_pack.r=416 --region ${P}polyt0_unpack.a=416 \
    --region ${P}polyeta_pack.r=$ETA --region ${P}polyeta_unpack.a=$ETA --asm "$ASM" || exit 1
done
for S in 87 65; do
  P= PK=2592 SK=4896; [ $S = 65 ] && P=mldsa65_ PK=1952 SK=4032
  python3 tools/uagl2ec.py "$SRC" mldsa/extracted/Mldsa${S}Kg_UAGL.ec UMldsa${S}Kg ${P}crypto_sign_keypair ${P}_dbg_keygen_step4 \
    --use Sponge_UAGL.USponge=shake256 \
    --use Mldsa${S}Gen_UAGL.UMldsa${S}Gen=${P}poly_uniform,${P}poly_uniform_eta \
    --use Mldsa${S}Enc_UAGL.UMldsa${S}Enc=${P}pack_pk,${P}pack_sk \
    --use Mldsa${S}_UAGL.UMldsa${S}=${P}poly_copy,${P}polyvecl_ntt,${P}polyvecl_pointwise_acc_montgomery,${P}polyveck_reduce,${P}polyveck_invntt_tomont,${P}polyveck_add,${P}polyveck_caddq,${P}poly_power2round,${P}poly_pointwise_montgomery \
    --region pk=$PK --region sk=$SK --region xi=32 --region rho=32 --region rho_prime=64 --region K_seed=32 --region tr=64 \
    --region ${P}poly_uniform.seed=32 --region ${P}poly_uniform_eta.seed=64 \
    --region 'shake256.in=1*inlen' --region 'out=1*outlen' --asm "$ASM" || exit 1
done
for S in 87 65; do
  P= SK=4896 SIG=4627 ETA=96 W1=1024 H=83 CT=64 F=_mldsa87_sign_core; [ $S = 65 ] && P=mldsa65_ SK=4032 SIG=3309 ETA=128 W1=768 H=61 CT=48 F=mldsa65_sign_mu
  PROVED=mldsa/extracted/Mldsa${S}Sign_UAGL.ec
  python3 tools/uagl2ec.py "$SRC" "$TMP/Mldsa${S}Sign_UAGL.ec" UMldsa${S}Sign $F \
    --use Sponge_UAGL.USponge=shake256 \
    --use Mldsa${S}Gen_UAGL.UMldsa${S}Gen=${P}poly_uniform,${P}poly_uniform_gamma1,${P}poly_challenge \
    --use Mldsa${S}_UAGL.UMldsa${S}=${P}polyeta_unpack,${P}polyt0_unpack,${P}polyvecl_ntt,${P}polyveck_ntt,${P}poly_copy,${P}polyvecl_pointwise_acc_montgomery,${P}polyveck_reduce,${P}polyveck_invntt_tomont,${P}polyveck_caddq,${P}polyveck_decompose,${P}polyveck_pack_w1,${P}poly_ntt,${P}poly_pointwise_montgomery,${P}polyvecl_invntt_tomont,${P}polyvecl_add,${P}polyvecl_reduce,${P}polyvecl_chknorm,${P}polyveck_sub,${P}polyveck_chknorm,${P}polyveck_add,${P}polyveck_make_hint,${P}polyz_pack,${P}pack_h \
    --region sig=$SIG --region sk=$SK --region rnd=32 --region mu=64 \
    --region ${P}polyeta_unpack.a=$ETA --region ${P}polyt0_unpack.a=416 --region ${P}poly_uniform.seed=32 \
    --region ${P}poly_uniform_gamma1.seed=64 --region ${P}poly_challenge.seed=$CT --region ${P}polyveck_pack_w1.r=$W1 \
    --region ${P}polyz_pack.r=640 --region ${P}pack_h.r=$H \
    --region 'shake256.in=1*inlen' --region 'out=1*outlen' --asm "$ASM" || exit 1
  sed '1,/^\*)/d' "$PROVED" > "$TMP/proved"; sed '1,/^\*)/d' "$TMP/Mldsa${S}Sign_UAGL.ec" > "$TMP/source"
  echo "$F, < proved in $PROVED, > extracted from the source:"
  diff -w "$TMP/proved" "$TMP/source" | grep '^[<>]'
done
for S in 87 65; do
  P= PK=2592 SIG=4627 W1=1024 H=83 CT=64 F=_mldsa87_verify_core; [ $S = 65 ] && P=mldsa65_ PK=1952 SIG=3309 W1=768 H=61 CT=48 F=mldsa65_verify_mu
  python3 tools/uagl2ec.py "$SRC" mldsa/extracted/Mldsa${S}Vf_UAGL.ec UMldsa${S}Vf $F \
    --use Sponge_UAGL.USponge=shake256 \
    --use Mldsa${S}Gen_UAGL.UMldsa${S}Gen=${P}poly_uniform,${P}poly_challenge \
    --use Mldsa${S}_UAGL.UMldsa${S}=${P}polyt1_unpack,${P}polyz_unpack,${P}_vfy_unpack_h,${P}polyvecl_chknorm,${P}poly_ntt,${P}polyvecl_ntt,${P}polyvecl_pointwise_acc_montgomery,${P}polyveck_shiftl,${P}polyveck_ntt,${P}poly_pointwise_montgomery,${P}polyveck_sub,${P}polyveck_reduce,${P}polyveck_invntt_tomont,${P}polyveck_caddq,${P}polyveck_use_hint,${P}polyveck_pack_w1 \
    --region sig=$SIG --region pk=$PK --region mu=64 \
    --region ${P}polyt1_unpack.a=320 --region ${P}polyz_unpack.a=640 --region ${P}_vfy_unpack_h.src=$H \
    --region ${P}poly_uniform.seed=32 --region ${P}poly_challenge.seed=$CT --region ${P}polyveck_pack_w1.r=$W1 \
    --region 'shake256.in=1*inlen' --region 'out=1*outlen' --asm "$ASM" || exit 1
done
python3 tools/uagl2ec.py "$SRC" extracted/Sha512_UAGL.ec USha512 sha512_init sha512_update sha512_final sha512_oneshot \
  --region sha512_compress.block=128 --region 'msg=1*mlen' --region out=64 --region load64_be.src=8 --region store64_be.dst=8 --asm "$ASM" || exit 1
python3 tools/uagl2ec.py "$SRC" mldsa/extracted/Mldsa87Api_UAGL.ec UMldsa87Api \
  crypto_sign mldsa87_sign_internal mldsa87_sign_ctx mldsa87_sign_mu mldsa87_hash_sign_sha512 mldsa87_prehash_sign \
  crypto_verify mldsa87_verify_internal mldsa87_verify_ctx mldsa87_verify_mu mldsa87_hash_verify_sha512 mldsa87_prehash_verify \
  --use Sponge_UAGL.USponge=shake256_init,shake256_absorb,shake256_finalize,shake256_squeeze,shake256 \
  --use Sha512_UAGL.USha512=sha512_init,sha512_update,sha512_final \
  --use Mldsa87Sign_UAGL.UMldsa87Sign=_mldsa87_sign_core --use Mldsa87Vf_UAGL.UMldsa87Vf=_mldsa87_verify_core \
  --at _sign_mu,_dsa_mu_st,_dsa_ph_st,_dsa_hdr,_dsa_ph=Mldsa87Sign_UAGL._sign_A --at _vfy_tr,_vfy_mu=Mldsa87Vf_UAGL._vfy_A \
  --region sig=4627 --region pk=2592 --region sk=4896 --region rnd=32 --region mu=64 --region tr=64 --region out=64 \
  --region 'hdr=1*hdrlen' --region 'ctx=1*ctxlen' --region 'm=1*mlen' --region 'mp=1*mplen' --region 'oidph=1*oidphlen' \
  --region 'msg=1*mlen' --region 'data=1*len' --region 'shake256.in=1*inlen' --region 'shake256.out=1*outlen' \
  --region 'shake256_squeeze.out=1*outlen' --asm "$ASM" || exit 1
python3 tools/uaglct.py "$SRC" "$ASM" || exit 1

FILES="vendor/jasmin-eclib/JUtils.ec
vendor/jasmin-eclib/JWord.ec
vendor/jasmin-eclib/JArray.ec
vendor/jasmin-eclib/JMemory.ec
vendor/jasmin-eclib/JModel_common.ec
vendor/jasmin-eclib/JWord_array.ec
vendor/jasmin-eclib/JByte_array.ec
vendor/jasmin-eclib/Jslh.ec
vendor/jasmin-eclib/AES.ec
vendor/jasmin-eclib/SHA.ec
vendor/jasmin-eclib/JModel_x86.ec
vendor/libjade/core/eclib/CoreUtils.ec
vendor/libjade/core/eclib/ListExtra.ec
vendor/libjade/core/eclib/MinMaxSimplify.ec
vendor/libjade/core/eclib/JWordList.ec
vendor/libjade/core/eclib/EclibExtra.ec
vendor/libjade/core/eclib/JWordExtra.ec
vendor/libjade/core/eclib/List_extra.ec
vendor/libjade/core/eclib/CircuitBindings.ec
vendor/libjade/core/eclib/CircuitBindingsExtra.ec
vendor/libjade/core/eclib/Listred.ec
vendor/libjade/core/eclib/JArrayExtra.ec
vendor/libjade/core/xwords/XWord12.ec
vendor/libjade/core/xwords/XWord13.ec
vendor/libjade/core/xwords/XWord4.ec
vendor/libjade/core/xwords/XWord10.ec
vendor/libjade/core/xwords/XWord20.ec
vendor/libjade/arrays/Array4.ec
vendor/libjade/arrays/Array5.ec
vendor/libjade/arrays/Array24.ec
vendor/libjade/arrays/Array25.ec
vendor/libjade/arrays/Array32.ec
vendor/libjade/arrays/Array33.ec
vendor/libjade/arrays/Array64.ec
vendor/libjade/arrays/Array128.ec
vendor/libjade/arrays/Array160.ec
vendor/libjade/arrays/Array168.ec
vendor/libjade/arrays/Array200.ec
vendor/libjade/arrays/Array256.ec
vendor/libjade/arrays/Array384.ec
vendor/libjade/arrays/Array960.ec
vendor/libjade/arrays/Array1152.ec
vendor/libjade/arrays/Array1408.ec
vendor/libjade/arrays/Array1536.ec
vendor/libjade/arrays/WArray200.ec
vendor/libjade/arrays/WArray512.ec
vendor/libjade/arrays/WArray1024.ec
vendor/libjade/core/eclib/Agree.ec
vendor/libjade/core/eclib/Rejstream.ec
vendor/libjade/core/xarrays/XArray256.ec
vendor/libjade/core/ntt/NttTree.ec
vendor/libjade/core/ntt/NttResidue.ec
vendor/libjade/core/stdlib/algebra/ZModPCentered.ec
vendor/libjade/core/stdlib/algebra/TypeWithBot.eca
vendor/libjade/core/stdlib/algebra/MaxBigop.eca
vendor/libjade/core/stdlib/datatypes/Nneg.ec
vendor/libjade/core/stdlib/algebra/PolyReduceZpCentered.ec
vendor/libjade/core/stdlib/structure/Periodic.ec
vendor/libjade/mlkem/spec/GFq.ec
vendor/libjade/mlkem/spec/Rq.ec
vendor/libjade/mlkem/spec/properties/NttRing.ec
vendor/libjade/mlkem/spec/Parameters.ec
vendor/libjade/mlkem/spec/VecMat.ec
vendor/libjade/mlkem/spec/Serialization.ec
vendor/libjade/mlkem/spec/properties/Compress.ec
vendor/libjade/fips202/spec/Keccak1600_arrays.ec
vendor/libjade/fips202/spec/FIPS202_Keccakf1600.ec
vendor/libjade/fips202/spec/properties/Keccakf1600_Spec.ec
vendor/libjade/fips202/spec/FIPS202_SHA3.ec
vendor/libjade/fips202/spec/properties/FIPS202_SHA3_Spec.ec
vendor/libjade/fips202/spec/properties/Keccak1600_Spec.ec
vendor/libjade/fips202/spec/properties/Keccakf1600_Perm.ec
vendor/libjade/fips202/spec/properties/Keccak1600_Orbit.ec
vendor/libjade/mlkem/spec/Symmetric.ec
vendor/libjade/mlkem/spec/Sampling.ec
vendor/libjade/mlkem/spec/properties/SamplingCBD.ec
vendor/libjade/mlkem/spec/KPKE.ec
vendor/libjade/mlkem/spec/MLKEM.ec
vendor/libjade/mlkem/spec/properties/EncDec.ec
theories/UAGL_Sem.ec
theories/Array80.ec
theories/SHA512_Spec.ec
proofs/UAGL_Lib.ec
extracted/Keccakf1600_UAGL.ec
proofs/Keccakf1600_UAGL_Proof.ec
extracted/Mlkem_UAGL.ec
extracted/Sponge_UAGL.ec
extracted/MlkemGen_UAGL.ec
extracted/MlkemKem_UAGL.ec
extracted/Mlkem512_UAGL.ec
extracted/Mlkem768_UAGL.ec
extracted/Mlkem1024_UAGL.ec
proofs/MlkemReduce_UAGL_Proof.ec
proofs/MlkemNtt_UAGL_Proof.ec
proofs/MlkemInvNtt_UAGL_Proof.ec
proofs/MlkemBasemul_UAGL_Proof.ec
proofs/MlkemMul_UAGL_Proof.ec
proofs/MlkemPolyvec_UAGL_Proof.ec
proofs/MlkemEncode_UAGL_Proof.ec
proofs/MlkemCompress_UAGL_Proof.ec
proofs/MlkemVecSpec_UAGL_Proof.ec
proofs/MlkemCbd_UAGL_Proof.ec
proofs/Sponge_UAGL_Proof.ec
proofs/MlkemSample_UAGL_Proof.ec
proofs/MlkemKpke_UAGL_Proof.ec
proofs/MlkemKpkeEnc_UAGL_Proof.ec
proofs/MlkemVerify_UAGL_Proof.ec
proofs/MlkemKem_UAGL_Proof.ec
proofs/Mlkem512_UAGL_Proof.ec
proofs/Mlkem768_UAGL_Proof.ec
proofs/Mlkem1024_UAGL_Proof.ec
extracted/Sha512_UAGL.ec
proofs/Sha512Spec_Proof.ec
proofs/Sha512Kat_Proof.ec
proofs/Sha512_UAGL_Proof.ec
proofs/Sha512Digest_UAGL_Proof.ec
mldsa/vendor/libjade/spec/Parameters.ec
mldsa/vendor/libjade/spec/properties/ZqRounding.eca
mldsa/vendor/libjade/spec/GFq.ec
mldsa/vendor/libjade/spec/Rq.ec
mldsa/vendor/libjade/spec/MLDSA_W32_Rep.ec
mldsa/vendor/libjade/spec/Decompose.ec
mldsa/vendor/libjade/spec/VecMat.ec
mldsa/vendor/libjade/spec/MLDSA_W32_Vec.ec
mldsa/vendor/libjade/spec/Conversion.ec
mldsa/vendor/libjade/spec/Serialization.ec
mldsa/vendor/libjade/spec/Symmetric.ec
mldsa/vendor/libjade/utils/Leakage.ec
mldsa/vendor/libjade/spec/Sampling.ec
mldsa/vendor/libjade/spec/MLDSA.ec
mldsa/vendor/libjade/spec/Spec87.ec
mldsa/vendor/libjade/spec/Spec65.ec
mldsa/spec/MLDSA87_External.ec
mldsa/extracted/Mldsa87_UAGL.ec
mldsa/extracted/Mldsa65_UAGL.ec
mldsa/extracted/Mldsa87Gen_UAGL.ec
mldsa/extracted/Mldsa65Gen_UAGL.ec
mldsa/extracted/Mldsa87Enc_UAGL.ec
mldsa/extracted/Mldsa65Enc_UAGL.ec
mldsa/extracted/Mldsa87Kg_UAGL.ec
mldsa/extracted/Mldsa65Kg_UAGL.ec
mldsa/extracted/Mldsa87Sign_UAGL.ec
mldsa/extracted/Mldsa65Sign_UAGL.ec
mldsa/extracted/Mldsa87Vf_UAGL.ec
mldsa/extracted/Mldsa65Vf_UAGL.ec
mldsa/extracted/Mldsa87Api_UAGL.ec
mldsa/proofs/MldsaReduce_UAGL_Proof.ec
mldsa/proofs/MldsaNtt_UAGL_Proof.ec
mldsa/proofs/MldsaInvNtt_UAGL_Proof.ec
mldsa/proofs/MldsaPoly_UAGL_Proof.ec
mldsa/proofs/MldsaPolyvec_UAGL_Proof.ec
mldsa/proofs/MldsaRound_UAGL_Proof.ec
mldsa/proofs/MldsaRoundPoly_UAGL_Proof.ec
mldsa/proofs/MldsaRoundVec_UAGL_Proof.ec
mldsa/proofs/MldsaPack_UAGL_Proof.ec
mldsa/proofs/MldsaUnpack_UAGL_Proof.ec
mldsa/proofs/MldsaPackSpec_UAGL_Proof.ec
mldsa/proofs/MldsaPackVec_UAGL_Proof.ec
mldsa/proofs/MldsaPackHint_UAGL_Proof.ec
mldsa/proofs/MldsaUnpackHint_UAGL_Proof.ec
mldsa/proofs/MldsaStream_UAGL_Proof.ec
mldsa/proofs/MldsaRej_UAGL_Proof.ec
mldsa/proofs/MldsaUniform_UAGL_Proof.ec
mldsa/proofs/MldsaExpand_UAGL_Proof.ec
mldsa/proofs/MldsaChallenge_UAGL_Proof.ec
mldsa/proofs/MldsaKeyEnc_UAGL_Proof.ec
mldsa/proofs/MldsaKeyDec_UAGL_Proof.ec
mldsa/proofs/MldsaKey_UAGL_Proof.ec
mldsa/proofs/MldsaMem_UAGL_Proof.ec
mldsa/proofs/MldsaKeygenSpec_UAGL_Proof.ec
mldsa/proofs/MldsaKeygenW_UAGL_Proof.ec
mldsa/proofs/MldsaKeygen87_UAGL_Proof.ec
mldsa/proofs/MldsaKeygen65_UAGL_Proof.ec
mldsa/proofs/MldsaKeygenDbg_UAGL_Proof.ec
mldsa/proofs/MldsaSignSpec_UAGL_Proof.ec
mldsa/proofs/MldsaSignW_UAGL_Proof.ec
mldsa/proofs/MldsaSignMod_UAGL_Proof.ec
mldsa/proofs/MldsaSignMem_UAGL_Proof.ec
mldsa/proofs/MldsaSignHint_UAGL_Proof.ec
mldsa/proofs/MldsaSignSet87_UAGL_Proof.ec
mldsa/proofs/MldsaSignTry87_UAGL_Proof.ec
mldsa/proofs/MldsaSignTst87_UAGL_Proof.ec
mldsa/proofs/MldsaSignEnd87_UAGL_Proof.ec
mldsa/proofs/MldsaSignAtt87_UAGL_Proof.ec
mldsa/proofs/MldsaSign87_UAGL_Proof.ec
mldsa/proofs/MldsaSignSet65_UAGL_Proof.ec
mldsa/proofs/MldsaSignTry65_UAGL_Proof.ec
mldsa/proofs/MldsaSignTst65_UAGL_Proof.ec
mldsa/proofs/MldsaSignEnd65_UAGL_Proof.ec
mldsa/proofs/MldsaSignAtt65_UAGL_Proof.ec
mldsa/proofs/MldsaSign65_UAGL_Proof.ec
mldsa/proofs/MldsaVfySpec_UAGL_Proof.ec
mldsa/proofs/MldsaVfyW_UAGL_Proof.ec
mldsa/proofs/MldsaVfyMem_UAGL_Proof.ec
mldsa/proofs/MldsaVfyEnc_UAGL_Proof.ec
mldsa/proofs/MldsaVfy87_UAGL_Proof.ec
mldsa/proofs/MldsaVfy65_UAGL_Proof.ec
mldsa/proofs/MldsaVfyAcc_UAGL_Proof.ec
mldsa/proofs/MldsaApiMu87_UAGL_Proof.ec
mldsa/proofs/MldsaApiMem87_UAGL_Proof.ec
mldsa/proofs/MldsaApiOid87_UAGL_Proof.ec
mldsa/proofs/MldsaApiSign87_UAGL_Proof.ec
mldsa/proofs/MldsaApiSignSpec87_UAGL_Proof.ec
mldsa/proofs/MldsaApiVfyMem87_UAGL_Proof.ec
mldsa/proofs/MldsaApiVfy87_UAGL_Proof.ec
mldsa/proofs/MldsaApiVfySpec87_UAGL_Proof.ec"

command -v easycrypt > /dev/null || { echo "steps 1 and 2 passed; step 3 needs easycrypt, see README.md, Check" >&2; exit 2; }
OUT=$TMP/out
pass=0; fail=0
for f in $FILES; do
  if easycrypt compile -no-eco "$f" > "$OUT" 2>&1; then
    echo "PASS $f"; pass=$((pass + 1))
  else
    echo "FAIL $f"; tr '\r' '\n' < "$OUT" | grep -E "critical|error" | head -3
    fail=$((fail + 1))
  fi
done
echo "checked $((pass + fail)) files: $pass PASS, $fail FAIL"
OWN="theories/*.ec extracted/*.ec proofs/*.ec mldsa/spec/*.ec mldsa/extracted/*.ec mldsa/proofs/*.ec"
echo "admit in theories, spec, extracted, proofs: $(cat $OWN | grep -c -E '(^|[^A-Za-z_])admit([^A-Za-z_]|$)')"
echo "axiom in theories, spec, extracted, proofs: $(cat $OWN | grep -c -E '^[[:space:]]*(declare[[:space:]]+)?axiom[[:space:]]')"
echo "NttTreeT axioms: $(grep -c '^axiom' vendor/libjade/core/ntt/NttTree.ec), realized in MlkemNtt_UAGL_Proof.ec: $(grep -c '^realize' proofs/MlkemNtt_UAGL_Proof.ec), in MldsaNtt_UAGL_Proof.ec: $(grep -c '^realize' mldsa/proofs/MldsaNtt_UAGL_Proof.ec)"
[ "$fail" -eq 0 ]

# ╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
# ║  dosya ─ check.sh ◇
# ║  kapsam ─ 24432 bayt ◇
# ║  tarih ─ 2026-12-28 ◇
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  1c5bcb120d45bbd14507f29fd9fa0ff3ad7d0e1e6e0c076faa16bd666e08b43e0f6c5c882d4f3a82b90b6ee709774c3d2242a71cb8c5252d4dc4c69613f57603
# ║
# ║  06b5b5aa2876855a75a4d30094c660ef22d0935e12fae24df32728cf31b83bb00b467bd8ceebe11b92f6e7c2a8e8917785f56557ab62d9dc38e7b7953fa90df5
# ║  16833944a9cbe4a0a490cc45c1655b09048a3bcecbcbd534497533873667a343f6abbc7519e8b075332e14538ebd77a3aafb50dc2eac037a30a15ecebe813242
# ║  656df0f6e57db86f4f9ef1afd4216bcec6d252f443d55de8e5053dce333616f7b4a23c75aae5743edf2218c30a070499896541cdac611420fb19fbf9c5b11414
# ║  b63160b6c73e06dc69280c5e268541e1e4ca7caf15f527d0a3f082b3bf35b52bbf4cbc46dc15d8fffa5b8853d23622803fabe517795668833a3608f862c8e5b8
# ║  99e935299592f37792a019a6b5ef0ca3e8f8dac94e0f2c11a836e709463c57af9e1b42be00987c0508829fcd06538234aa840ac29f482e1a251d307d168d110b
# ║  21a0d58f3215024eeb04ae346cd8dd0c80fac3d30fb7916cb2bb2e088b555e2821ef44e5cd27416721eeccd73f41305a6b61c24de883e9d915509b6adbeecd23
# ║  ee3d4878b8349d1f486f460dcfaa1b9c899fcd7fab82d8ba52d656da7d6ac88833a10b5a1e4825903786f3ebf6d5237175c2fae45d456fdd555b54ad46cd0c99
# ║  36a3062d2d2019409664fbaf30e8e06e4e8e708c9201425411bfbaabddc593a79a88ead6fc4cb90c7309f4e2c2680135b2033fe30a29339d7f854c1786efd143
# ║  02d305b081e50c225941940377b2243374f5e4bf6d4987445fbd28100757bfdf26c2dd2968b21a2d781b274a34112249433fb084ab89e03c97d655a07bcdf985
# ║  9c121412e56c501d60bf3a78a99e55a611fbbd0d816c8e5794bb5d087907d67b312ffbe2e9a22fef48fa6e801d6f85ec884e39c75badb671d18b50a1240894c2
# ║  74b9312fd98657b312e0435a75bf7d203596b97d7ce1e5ede3cd70b540e093abd8d5343874f8e7c75b7c3493d27bec4ae2954a0e7c24c8afc29f285a7e55ec02
# ║  b05a45c0063d390a68cc5608c7942e50b565696a8dc3349da5d2c0592f5339b1c810d9e23bd9fae7883c52660c42947547682f6794fa745d64715f5d4e3d9fc3
# ║  31e56411f0ff1a3d910f1431dc7eaf1a7b9e8a3c28aacad4bea36ad05bfc6d56aa71e97fc9f0d12abae5cf68affad17f566035387c78b6927ff11aca39c82488
# ║  486d0a8e613e72b79a4778e72de35b76823609df74a3c5090bf191d17b7e076d1c18a167eb98321eea86c4993aa5b5e5a93913f90dd983390a88aba7c14c49bb
# ║  734f85c964d926585d091a93112d453c0ae2fc0f3b680984a7e6bdc4900913c486cb186785f34e9f2317501933637d2d1b2f11301441cbc4d29798dc505ee357
# ║  0f3ce57988e748f91e5b3231ceb777b32e19fdf32ed380fbdb404097dd7fb5d2e54adceb00e1d5ed0d7243e64f20ec1c1bd96c0f42e33ae64a31569a24c6c672
# ║  99fda490343f5aee9b15af49895ef71ffa630a3caeffe26103a2da5f9ff4560d5ffed72e308eeea13c9aaddb50e1b0208477f4825423d0f83920b6ffedade6cf
# ║  d77395a3b6b179aed9ed115a53d8aa9035d97e60ea6dc1f60172a3a803b0d7396ca0974aa0ac99226bf4765c497ff5c0496996d335d0303eb46ee755635fa57f
# ║  4426b856ad7bc61e9a8bae48b86e57dbbb60c4e8787b0bc3c3addf5201a1871eab0e13a6579d1da6b21896ef17205c173fd15b011e94279aa73075ac7c4fbab0
# ║  9aba76cdeeae9d872b12c5b2b38d44083c6ea09324595a89caf3daba02c2dce398f566d7e6d282e355324b26e91fc631f05224f29253c52c7c29ed2a273fa3dd
# ║  00a2d414412bc6af227804f4c442946ec278a1404868786ae165c5c2ea45779a81174323fc16764752b5c8181fabb96ae4f9f0c494d67d670df4fca88f72c75a
# ║  260f40f9f57d482e733438df9e43e71280dce0a1e018abb21f90c4a6d487016d9426587de209189c062f560ae961eb3a0eabee8b360f0f5ec3b67ab27b37bf93
# ║  9625fc3a3bba364aaf7b9258c0721642d197260079eda83b215a5bf8ba290916c0e47b800c26bab167d4383a327ae59c52a2d645b6f243410b511f312729c844
# ║  91bc7560396b6e0ea1a6f928f17966814dbd4f877396a5575b1dfd883008bd3b63275969ef42934049f2659f506450547fa2e07ad78b3ab4d150210258a8fc42
# ║  db7c240e5fc8ab51d7e263efac50df4104547e0bf8288b302de4d43024ae585407236436b2517d60956dc365f2e18a45379a4bbd6540189c937e5fc74cb5d15f
# ║  c13bae0f7f0a756472ef2537c8bc3f98c993070378b9d637b8268f04bb5aaa815effc8e8b5f825b9005c45c22786ec7ee8eed02b51cdc9f20d3451294a30510b
# ║  cb4985af2fb73b2aa3238adae59e2630857901139767e565e6a67e64eb925767d54fc600cc510c80f2330e7a9c415b6f29a340e1f7f7997d41e1a3b83bba1a98
# ║  dd3fff7324621b820571c1b367d10d7621e9ae56f05d676cea56aa0f24224a23800e4e08894cbe41b95112a0807ff06387e08e28d6495458aa6e71a0ccce9596
# ║  fb9fa9a6192010d2243cf99a5cfd83a6c8747c29a0832c89233ede60d1f37a7759158323b2b49ab53b4a25e59d9b5ade85e740eab5bb39312bcc0b5aacbec336
# ║  7a54b8b05483d1c5155eb69fcb4823dcb99d1e46c86013fd76c94df88692c59e61b28f0e4663d5c59c34d935dd095719be4caa3d697bc291070e9b442387028e
# ║  50ee84d23697315a1f33059bb3f5e9cfd81e33d3562ef76c4044abac8f040c62a66932072fc57306e045bcbe441f9df616e37c1ad1f86219c117c53083bcca16
# ║  56bdc5874da613ab9ed5d651cf6eaa7bd141db39d452c09ebd13ca98fd1adab8d78ec978373d29454e43fef474e6b0ffef4c958f5f1902f56064f59b2f071e18
# ║  6431900ef0a13155fc579e9ae76de5df5aef03fbf06d72d63cf44feaf85d4e328c447ffc1c23236978a969b02439a5ce8407c4ee126781ea6d6311b40f18d8d8
# ║  dbb0254800cafdd2b890bac6cfe961613711213111ede51a09b29acc875e8f3b39708b204409d13f74ac48a2bb6ff8a0f82f85f1fd89391f5c3727e49c686078
# ║  6e4c08342486fa49401a37e555dbd3f0d634c979862f9900381e5e668161c9bf300baed756dc433f2a90a815d745dd90fd82b3f35df9b60c8d69462371dbb8f9
# ║  5fdd0522eedec0775797501e37e757765a84e97b60a52a03611045d384a1e17a679f7f5e558cc55eb093e29e35ddfe0e902d4d38ec382b26fbf277886eb251d8
# ║  60b296d246cd47531efdac0be8d451e6cd0087bf256de79bfb10f9610da25f0a2b9310f991e114c1143894bfceff2df4374f323029c43e655816ddac399b4e28
# ║  c32246b8bc57fc5f3d92b13b2b349a951fae7bd5960a7ffdfeb2fe549e21295e36049d243a484185f8bc7d52a9b076e5f7adfa9b6d76f1f76abe3655ed9f96f7
# ║  a7f147c318e823294469bfd91ea40cdd126d126ce8a347798a24f46d45253cfbf54c6af45ec9ce35710643507d65470124b69b760177412fa1c2c1950e291f03
# ║  f44601e004591d59721fc0a97e2b673cc21b566faf203b8318b6d976d172e4a413b9cd0266b5a4d173e5a51a92fe6f0295834431189359e35ca4336dcb51d04b
# ║  a722ac70f927cda3163f92a0bbd7cab0cbb7c5a4ff3ac678cba9fb552ffeee1fd5dc02a764d79c38be907e152b05f5ca2f6d1ff6b26e9a2ef796d001b85262be
# ║  fcf16668f55c92bff773b9a2aff1f70729c612b7c82e662e2f34f86704368abaeb07e4d5bc58da7b876dca2ecbde21fb18207c5c7e000cd22b76c68948b4d0b6
# ║  63f86cb9223b2bb107b70733f108c8a0a70a33e9278069ab3138a881043da36b4a61459232bc6f6d67ef64b8ac30e07e3f1867c72b658d2bcb37e5d57301de6f
# ║  d1f162fa20c39b321c3b13e43222ddeebd155e3b6deb4aa064126bb69ec7bac0aeeb987e4c21c90fd474136b87949fc4ddd1b453cb72d104cbc8959eb55ce76a
# ║  f62551bd2848f6a67ea6ed2bb9cf36bfcbd5f404c79df9c46f45a4d281be2e6bb28c25075ed28e2bea0d95e6461b2d44e2d8bf1e9d2189aa636b7e4254116393
# ║  be7b6e59eeeaef19cca7bc10fdd2a67f2508306947620d29010e0fba34c6acc77d89199b1b61f63f4b15cb7031a522a13b1a4c474ceaf227df1fe26881456308
# ║  14ce71696273cdbb011091f0f4859cb03eb3dbbd958d656ca2fe366ea6c55bf7714f26e34af98c534e90f35b7f55f27a071daac1ffbb9d738f11f446696ef064
# ║  acc3d3cd98b31a096a93fd5f1189a4db43e537198d54013e90b738f5b9e589c08f25f943901986ec5214e64cad38935e445f688cfd9a1ed45e73457d60cf6018
# ║  29b9a058c437265635a0f55288390d94570cfa5430ced9e4d30c028cd75fd2483eeefd29ef62c817979822fbfb5a69077dd9486436a187bf7d6309d3a124b9d1
# ║  acde8d16eac897d4152f62808d05101ab6b020e01e7133561dc42d8c6a3227470acf27f8a016f1984db8f43d7164f872b5e1be9cf3d41861322559019c55e39d
# ║  0fbedd42d849bcad827eb574f5146cf690ca7df7fa0c83d4f658f0f7cdbae9b4a77a3f659c34d955745b16bef0f2a32b600edec4d774fc4cd9d6c08b52451ba1
# ║  90fcd15ea3c162fe379272804e53f42521ea9d9bf304605d0a542f835344ac15e157bf239c399b5056fb9f538216ea9581e848cc17ef0be6ddef0194000b783e
# ║  6c6d9d2b5d87f88fc9413103efc8b2c58ac10fdf32aa1923f9eddfc9242fe7b84091ab88a0d9704814bbd2a74dd522b569a39828264cb48564b8d6c9ec5aa21c
# ║  3f046d75f09c317a9d7ac79ce06cd42ad2f5bc7e395cf6a0bcd65fb0df2328e961efd548083c173174d5b9fec6661b1da8971fc98b54ac6245c94fe051b2da88
# ║  f9f5260a0e24a86917a0dc04e3abd30be5ec0d48b49d773c17a69c26613c6cc5c7304ec0c3efcb1348b334168af39c2ace7fc7c5953849369ef5cd3ac90bccaa
# ║  06b05f30f1f8fa153520b07c8adc9a1a29f4ede4290db3a4ff4ee46ae3f64897390b70d8293bd96e6c5e2576a90e6984516f6b65f1dadfccc3d5fe5fca38a691
# ║  7f02823db6f0fae4c4588bc949f0fae9ce86bc68c45c1431ce7aff4f602352374a0f0ddc590a53dae99a793ce54aae3eb5a7e91efd4ab61e64fc829147584030
# ║  a86af15b462211cdc6a83f5fa9c616891db530835f38b08b08d6bc55ae55dd884e53c846e735c60af8dbeb643df10bdc0fe26b8a532996effeb582ef38d488bc
# ║  24879d55810d2ef258f8f86dc4c11a5d16684adc7a17412f37b4ce48b810d73cae20dcfbd27bc10f22f68065116c3de0264557793af68cd7bf3d5bdbc2b0489a
# ║  a9b9d594a5199d82ca8cc4307fabf2231ea9e5d4bfee77313c69c32492149db7f92df6ff684ce4fa8af6e453abd3115d5358fb63e69281a6f174a5ac6b0026a0
# ║  f0f0a4a321f60d01bcc04b481540f1220a7415058f73d86eaef155faf19056b90687d7c64e5ea0e91df0f6cde1194deea467c30bcd62769996974dde1d36d591
# ║  df9d571de98d619fd84854e9342e8d27f5b18bce1b7265417c826da928957f73cb9cfbd3cf568c62fa5e64f02e41034757739a56904f37edee62faf9f8a3270d
# ║  fd14122d0816651c4074ecdb17b6dca17f5347facfc42b5ec4e549fae9afaf983ba3a340df1400642156205caf1c671286bb7d2491b0b8b02fc82be8a643ba83
# ║  4fb4d7c034645c56e38500e5d689b6c551b2058927481ba9d636057ac9a67d54db3ced64b74cb3b2eed4a745b0fbb408d8b2dd2584188ba1e4c75c62cd6a2c46
# ║  c75a345e99ff907656801ff864cec493e4f779bc3ce1a7c698e14e6f448768d24a51aaa8e4ff1e333d855c0d3b5259b4097bc7f8d2f873d550575e7e298bbfb0
# ║  dafcbb4b794f46ce4b8838d78824dc271dd766374e28df17c389c98c127b432a39625a01b3870a430f4f423510e419f43669c1f50c2accd68cc128e8ef886baa
# ║  15889476097d86d76a234724d60db2f00ca79d5bc4ba20512ccb1c284e722233fb141ad25443adb7fecbcb0c2d0021da3fe8ca2795a3b7ac38cf877cce7b7e19
# ║  187ed5a0d54e2d82d9a541098c7cf25c75338f30219eb96cb63b72a7b5be1e035c28a700d56243f32bfb932e5a8b6935157ef8be56ccbb7ba94148e5393c8fa1
# ║  6a7ea03d22728905d6d7504f61eee8f93065757b79552d9a22c798a738e946539915c144f57c5ba31f3614c92bb0ab76b6dbd157039e987a1f4ea34d7cff7ddf
# ║  754446db87e31c40df69ca7e2e8cfe44245179157f2a6e7fb3f554e50623e784d7893f77fcb5097fa9746ecc719232832c7cddb6f012f2f0bf0347afd825728a
# ║  f6d095d15d3a71d8331ca0d14263976858fb69043079fd2b6679cc4d2e3e002c185df1318d1f53e1f67272bd1fa063dba210ace13cf438d91fb346fd1207bacb
# ║  0913445fd6dcfd0a0d1fabc1e42c303d49fd13494fab2b3e55596c9fa9afdb2f43495254648eb40c39628de0eafe012430506070c8f100000000000000000000
# ║  0000000000000000000000070d12161f272e36
# ╚═══ 1 ═══╝
