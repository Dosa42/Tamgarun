#!/bin/sh
# UAGL ─ check.sh
#
# Copyright (c) 2026 Samet Doğan
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
# Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
# Commercial use needs a separate licence from Samet Doğan.

# usage: sh check.sh [SOURCE.uagl ASSEMBLY.s]     default: the source and the assembly of this repository
#
# 1. extracts the models from the source and compares every function with the assembly
# 2. checks the assembly of ML-KEM, ML-DSA and SHA-512 for branches, addresses, divisions and shifts that depend on a secret
# 3. compiles every file on its own: EasyCrypt does not re-check the proofs of a required file
full() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
SRC=${1:+$(full "$1")}; ASM=${2:+$(full "$2")}
cd "$(dirname "$0")" || exit 2
SRC=${SRC:-../src/primitives.uagl}; ASM=${ASM:-../asm/primitives.s}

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
  python3 tools/uagl2ec.py "$SRC" mldsa/extracted/Mldsa${S}Sign_UAGL.ec UMldsa${S}Sign $F \
    --use Sponge_UAGL.USponge=shake256 \
    --use Mldsa${S}Gen_UAGL.UMldsa${S}Gen=${P}poly_uniform,${P}poly_uniform_gamma1,${P}poly_challenge \
    --use Mldsa${S}_UAGL.UMldsa${S}=${P}polyeta_unpack,${P}polyt0_unpack,${P}polyvecl_ntt,${P}polyveck_ntt,${P}poly_copy,${P}polyvecl_pointwise_acc_montgomery,${P}polyveck_reduce,${P}polyveck_invntt_tomont,${P}polyveck_caddq,${P}polyveck_decompose,${P}polyveck_pack_w1,${P}poly_ntt,${P}poly_pointwise_montgomery,${P}polyvecl_invntt_tomont,${P}polyvecl_add,${P}polyvecl_reduce,${P}polyvecl_chknorm,${P}polyveck_sub,${P}polyveck_chknorm,${P}polyveck_add,${P}polyveck_make_hint,${P}polyz_pack,${P}pack_h \
    --region sig=$SIG --region sk=$SK --region rnd=32 --region mu=64 \
    --region ${P}polyeta_unpack.a=$ETA --region ${P}polyt0_unpack.a=416 --region ${P}poly_uniform.seed=32 \
    --region ${P}poly_uniform_gamma1.seed=64 --region ${P}poly_challenge.seed=$CT --region ${P}polyveck_pack_w1.r=$W1 \
    --region ${P}polyz_pack.r=640 --region ${P}pack_h.r=$H \
    --region 'shake256.in=1*inlen' --region 'out=1*outlen' --asm "$ASM" || exit 1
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
OUT=$(mktemp) || exit 2
trap 'rm -f "$OUT"' EXIT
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
# ║  kapsam ─ 24014 bayt ◇
# ║  tarih ─ 2026-12-28 ◇
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 342f7794 ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 342f7794 ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  c6ab7b2e8209649a86230e400849a54f7feac66bc341b5fc02eef87e9b4bc1b2f844801fcac3a704b9121eecd7febbea5639f37560a2c46f5ad8ded1eb7fab07
# ║
# ║  b27bc43b967f6aade976fff8353db80f48c7c6a47dc22b22e67c87c21cc24b53c423f50c66a2e4b547404b2c7b8a86491fe4eb6e6b7cc25f85b64252674f0ee7
# ║  d99b49e4108b59eab115ecf03ff1812e5013cdfcefc8d47085b9b1a2de63f7d62d204d9b1e62e92b5708c6f5cfa7b44ff58b480a9436251e5e6f8d91f20c4b84
# ║  36fc434832847ae38a7a9d4424fa8e73ef907556de6370d03e2956a020a1e967a75396ca12a67c74f20c4e7ba790b4c7034e9104551d11811a30078c2830009b
# ║  dc5d886774a9e160dc7059d5d1a0e5aa92551af68e0685c5b7a3c3cf3766f1fbe5977624aa528a4bdb376613b092ffcf2f4672d380fd71197c3107074690921e
# ║  829e914ece74bc1174996cf7ba2e0192649e148142f1ceab000df6ef7744c5aea0a9456c0acda2b7ae0beea915d010903abd8945bac3ca20f9d245e45b1142a3
# ║  de63949f554c3734b7dba154b278c31f6bdc615b08bf42c1dfe6049858aef85543a4d5fc8e9b72d4e068a613a7ee8bb6de6f19a17455658011a4ec3df984593b
# ║  5865a39b4575bdf66a4d541095ba6d18f316603848c52d7aba78c73064c22b82e255c178dd355f91cd66b21666cb9de02e888c9ab6790a65cc5eed9ac10cb9e9
# ║  2afeceb1c9bcb31418e7a40a3257fb8f8115207e5a5f20706572ab181b011792ee291c15b9ccef6a6b5e1619fec43c9a0e0e054ec34a78b15f0a23f344aaca0b
# ║  e83d7d56e5995f260fbafba5458dc2b275f2ffce76134b17eb39fe3fbb3e5d7ffa7a6820e53c4e133022a80a4a7b08c6ccd797ad19b85b0c7b5abebc8acbc804
# ║  05f83b6e081eef75f447e7b9cdacb5adc57cb5daeb6ce01af42d702803405d456af75e5c9f2fdf3d862f48c35c271179d507d3497fcd3cebd9a72f928a9d8219
# ║  8c67897ca7be7c47115759955d38b1ee48e6695366a58a20fc759969ff39bcfbbe86e471608869eea8c5e6eca5d0680ca0c6e35b0fadc8ed4ed3e9fa622c95f1
# ║  b8b0b3b7f85128bc9cfaf6c0a722b6888e6edb5052ed0fc1be904efab55c3832a07f2ae567f67c814df01179624372341cd63621f1dfea0b533c9cb18e7f77eb
# ║  49cec7f6aa2e64e5739fbe76b5bed13958c81e1e8e2ef03338a2d1bf7008d530b6305f39dfb68de90446824fc1d7e7aa146726a23c02ca237a015683e29d9e76
# ║  df8c069e54f74721ca3897edea9cc240f1adfc36be589dd2e87e928fc89892b52cbe49cd5a562ed725102b60d6a7f4492a5d09c3405182fe164e9b0b12e158d4
# ║  c111e39f94db9439856c51ae5b38580fd0bf749910f5235a05055da1eb6dc534ab95cdbecf2627db97c8c7cd9ed3924701d36c35bb6c67e8a2742b103cde8204
# ║  7e4133e9255cd05978173beef4c54b8b882ab1988d6c61ab47f6a80622aabc0e2c90bb12ab7609cbd5f8aa56850b2795e0fffc7caf2a98e5c5448565d384f18c
# ║  c245ff51650b9232df03504d6e550717f19dca427d87ecb76289a00a51134486ee76b22dcaaf00de28612f08422070fe12cad5886103c45155b6d2ffb4035576
# ║  f4c9a73bc6a479f39b14ae2510250a95734c102001a158c81eaeb1ed1d74003d97b8378bdbb36ff861ca2dcab9cddff7a69a4d988dd1e988a378bfd16e7eb418
# ║  603240a33c4afbcb7f6c2d76705c9b1a717d3ad0f3bf8f9e0ed6833fd7e67ec62a5489697e0bbdf6788d0eb54def26b15c31066875ea537fe331e72e5f98f466
# ║  4cc83a44f3b3180adefe10932f1a6af086bc6e529e724fba00847f10381ff62dc28eb412e2490fac66514307bae15915e304da4571d3e14d0a5fba7c6ec84d3d
# ║  6093aa1c4001e1cc7ead5e19313dbcadb04ed9ea6db60ae95cfab9c922b25bbfeccbafedb7aaa2c394f2fc0951d4943ae017a7a35cd5822149af550209dabf67
# ║  c783191d1d8e71df38c2139d2f537fe531c7d0068a03c9c903080cf7450e46914eee480b12a792cd29819d29715c3adb4b02868d8aaf3bf009e3d0818a352d04
# ║  5c3ea8e4a66c15905be1cfeae539b71ef890dd2e731e751e499c0b394e921e37ed9fd891527dffdf8813b96b67c619815d40c9d5d41bc5408a44e7ffc6d0a539
# ║  3051c79eade597290d9a2c9c52bd046c0842ea76f2db4b66cb980e5d05139b8790701e4a3fa33f454ebfcf0503854968ca5e5f989ce80b843b834fa4b4d81314
# ║  70481a57283e8996a82f42cfe070e40c2186543f35b7e54521a175b6041f9a20c12730d9abc697fe0f18c2f6f62089758a8011270faa2c9dfebef67bffe1b10f
# ║  af08959fa0f53f2f823f9ffbd5c7852ef0f6affec1d24ec5bc29537783b644c26e919485de5e39be62168e42cbca6d317dd48aee9f0069f5fdf739b58b82d377
# ║  aafe3e927224261fcaaf5e8569307e8d06bec52437f978a7f44011baca8b9642fee4768b6906963e171d33dde70cb22ff324ea960bf39ee55a1a0d771734e9a9
# ║  f54a1f52a074c895f06e57771b520d52c1adb57ea9bb0af44585ce760e2a5cdac0de711fa5c80334d78507abc30cea70495eead65e67e0ffd1aa8eabe4a9702f
# ║  fbad6feede44e685d5c67c1eb0061a74aae7c5bc1961be1b9e9d790c15776731c568d2b44c7581bb4a49b22ed998575f02286e917f72470b27487f1aca510807
# ║  38eae07c49b25ff7c35497584198ac03b92dc5d56bd971f3cc6c65eda7d994a96c08cd060cdad70dbc5adeaf1544b5da89752d8ad05db09aa49514da24e6fc7b
# ║  5443c1140bbdd964ba2bf5821f5c0fec5c36617b20874086df8f3fae0160b03e916be6b522b347910f8942b0f710342a899c028196b77d5945677109c967a24e
# ║  efceae8dcae47dd411b2524eea45dd9af1854e20d5cba9fdc75841b0a0e7338f6bc9f759ce7c7ed7bba39835b898e94365afb30e4660fd9b8995d97eed166548
# ║  33eae2342dc00e36e1202a7001f40f568935e0367ffd9d6fe45224be8a3b4d6780f8db5500d58ca8cb31c70d25db99dd15b14a6f18be5c4ad7bdc1dacc0be60a
# ║  ea65c4decbd02db9e4a601614f428f869ae4763b9edcded958fe09c858ef4be3b8cef2749237c70cc0e6dea86e565bc3ef022b7d761722d8bc92e66a71179320
# ║  0149738ef6b10b233bd82a242173d7d9574db441891cf8eae8d615f862936ee5f649de395b9a8cfd6399fabba56e245482d4f92e226d84423acf4f1535a83412
# ║  db49accfd8e5acd9ec029115a3d96c8f61cb0cc9964b5e6edb904b0891e3ee3739abdfae9c93d08eea0ce7f79d917db6786c475582ba6571dc6a95f73eca6e14
# ║  4ecfb544863839498a13ff04f94c9d3111191c40add2c895698e012767b15cedfb92e406de8183ec5896cdee5587cfeb666fe9a4f38c02cc4b185fefc009599b
# ║  2b33da09c98a4dc1eb7e9cce11be40e1718da0b2784ed6a390fa96ffb90aad7adb5275a440ec509d5b4520eb0ac6662e24f3745d60b8ffb48487bab65f1ab818
# ║  e70045fdb4c8548e001a1c71e2ddb6b5708178dc9ec9ca5bc0aa8cd35cd9827bc7c1d38558d26139441f45061a196a44ddf7f80705f3f8b9035ffa256183ebef
# ║  07a39a6d963f514ab6b818f90b6fb535e5441a263218cb37286f1f8bc61bc0ef90b24d172b29df50413e2942562a708eb743bd87a0d1b3661d69270dad7f904c
# ║  55fcbae6b77006d1ca6facf41651aeac1aa22c7f472b7fb2ae41167f9f180fb13fd4f18ff1aede0eb5352ccdbeffb9a601ea293ff40660492f1f843aa3b0b3ae
# ║  af0edba7d446a8452055b4ea4ccd4d81edd06484da4471195f6def0a668be7dc50e9d4f44c7482166ca1d2f4ecf9561ea553468b68b22e72c00d5b4edec1761d
# ║  62de6567b73467f53db3aaaa9cfffffd3d738c6fd546612fdb2ccb80eca0fed5f70a9b51e62d9b6112dcc75ae36d29955198615abace3de8d130e4a066f4354d
# ║  6eb98d378a551f4e67b94dde2963946bf2db81b87639f43553f9f4836274665c2d1b4c899f9a8ad3bdb94ee6a953bd60e8d44196d345f390b3f0cc03fcaa66b7
# ║  d06822890f45b9b3f2e1ba5b21c302c331bd2eaef95cb3cd20c92150b7cb68bfcb07f4178d739b8ea7485bd94814b21c5b89cc82adfe119929eca529777c7337
# ║  755eba5b5fa1dc4e2921b1e616cb9ab7adf1eaf7cbd188805966c0127b643d186ad32ee33e7281512f9bbd111a5c9c0eae55663a7fbac2e94dc67e0371aca42e
# ║  e9a8548a1a7412da46a57e1547ff52eed82d5068c311fc822597d26da188a7a0eed1cfe8c0a852384ccddece696040ceec1b3872bd71426af9035cba4e01ad9d
# ║  dc9dd28ffd274b4bd87a33bdd15cf76276f1621caa2f11d5ebe6d3a82cbf9418bb0b5480d1aae9ab352a2331c126fe09b38906b899944aff2f88d3990df1bb30
# ║  08ed180982a7387063a5ffe3e741c3a58355caa8feb3563711c6bbdbb00abc78921c15cb122d35fd10b258a776d06a5f28a97b9eadd54082d63a3689ad6aad81
# ║  6b1819dacb2793e4b0cee347e6f3e045c5e9c49f311d16cb58cd09ec1b8b30af1adcfe0a97e7670ee2af8ecdbdb67fb4d24101d2545c8475544b916bad5e474b
# ║  b5899fbffa2e092b6765a1b9c9146db6808e31f582cc4ccb90742c44303cba02e849b590736564aea86bacad3c84ab19f546a3e60e90165e78b57dec4d15dd45
# ║  0ad7d0b907bd5ec2490b7175434dcbbb6be383ee8f2baebdf9591cdad517d5c8fae1d39da2dc81d95f021836b3afba099084286cea573cf6a68582fdab10a2b1
# ║  5dcf09f5b040e6c52494e6cf92483b6c585d9cd56fd9cd14a6261656867807258831a407e9ee181db4e90209135ab12d508fef92a13b7938a4dfc9aae24c670f
# ║  a077d55dc6d8b353024c552a9b17d168c7ebb1888d722a6e1820415303187bbf9558e14835c7570ffecf5ea80b1925e68c9421b19ebed2faa2f8eb6ebbddc63f
# ║  7bd7bf608fdfe3465b6a420bea581027bfadefee9db4e4cd5dac9747c0719a603d05247d6d0ef55d9193eafcf67b04ce86b82bedbd21528f4f904566cb11291d
# ║  104e6621a37e6df26f6208d589ead92e8d6010cb8d4b2929f91e24afb9adb4965d4f2a0ca630f1a3b455e04e61a73dfe914434df37fdd1055eb45527e5dd8471
# ║  4fc304b658aa0d9a7fb75ffc4f13aa256d0c26bf7ecf02027b2f1cf598af9df4270c37ee6270ed900892062b910dc283d1cbc811d8d3810732d6735fe7fa9867
# ║  8b6da936c2f09fab59ae1b359a0a08a338cd317674f7df0c8b340664751282439f6003b061a59d56e99c97e1d45030540bf877b257de79612959befdf48f1dd7
# ║  8cbfcb0111d0cf85009985afec1bd17487e91192da0cdc3b9e08c7acc3ce42f847faea5aa27776ab22c9e38a4eb09f6358e19574bba706951fb02ffaee40b85f
# ║  27b14c0e0a70881d69fd489a8b4e177eee1b7ef26d3db31e105ead02930572bd8e99631f15a4e3ec9b97da41db7dbedfca14458359885100887a47b428b79adc
# ║  9f4985baf06a1c56e186f6469619aa3e0fa6a1c564c9aa91a731dcb0a2bbd3e514a3374f4aaca0f6e646a78ef37fba4ef2865d4465bf1b9520c4d60a713af08d
# ║  294da19f81e116d140df752f2d3eca0554965d54a13c13c0fbebcc8d3b8d09258473533d0c17c7edfecdcb03d9ca7d1583f9a4ddcd135d7e392879c64cdbd754
# ║  ff4b3fd9452fd4d4de205aa33ea890cd0006df5dec63ee74d0427d215972f016a0d7bbcc00886e2b78d489c0e8569b215058286fbb1b7013f0fcec9ef42d0883
# ║  6e1c7d03bed355379d9da204bfebd2191abe4c6a5695a979b14fd641576eb5c8a1a72852e3daa10844a5943f3e409b4d964c6cc4aa67ad330df79df8a674f93e
# ║  7196188e1a23aa76a8802f6d11926d750a30399ab1bc9188671b989270432beb589371c54b59f48c480eff4752b3290b5a27043122b84b47ae2f98f25a8fd109
# ║  48816c51f751db99ddc754e1c47db021f30a775818272e90ffab770c834b1740e89be6fab67f8d927f97f5aba2c40843ca3b7fabbbc062cfee344dd573898d9b
# ║  689d2266a449310fbc37a2e2d3754909e2ca2337eb375ae5d56bc5a0cf4d6ef4f486ea8a82817d92eb5bddf0ad6c00899ac31936bb862f6493f89a585af4887c
# ║  bb93e81bc0bc558f09571f684c39f3051f20056498db96d26e2464857859a59f71c443ba289cf1ca70861bcd245d951533863d7a8e1e0c4325e3ac54bd5b02e9
# ║  3be6a808d62c9ee3bb6672ad35ab2081821a301b40413a090c620769c47df9c99e599b3c17a1a4876ff12b2921da79ba8a03ad6f61c941582474d51b7178bc3d
# ║  f5445c0247bc213e3e2bbb5c41e8920207303fff0c3941a4395c22fcb5d28375557681b46cbcfa9ae9f397bcef35e266d2892af2ac38396bf298ade6448bc051
# ║  186689c8b67576015fec1d6973a83971370fe0377c09d2e6d45edad72c3e4d956733f9ad34dbf1d9d2efcc806292a492ff379ca8d55d2f238a68324a02eb7af1
# ║  1052587d84b6bfc7e9020a131c2f3e487ebbc22f636a84acb4bcc1c2f6203473779ecbfd1a1e39439ebccef90b0d151c2b2e2f3b48788da1b0b203242a324551
# ║  7486eef31620297ea3cdfa09131d242c3a444b
# ╚═══ 1 ═══╝
