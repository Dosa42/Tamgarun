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
# ║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL f2ba03c0 ◇
# ║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL f2ba03c0 ◇
# ║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
# ║
# ║  9e07e01713f83bbff5e998eadf429e88ca4c378a4adca0898d7ea32fc4e1b94e937601891be7ad2ac401f9ecda82ceabe78e7bf1edd4707e2a56db7a59d68807
# ║
# ║  b171390b8dfda078feec0342f501bfec81b55da0766d580ee1c7af6714342c5d5f16a55ca913aa724cdd83faad69975c741ec0009bc845c453cd55a550e6f41f
# ║  07dc4984cabd2cc71a70f18c13666a072af0f31f19f80e63d9eb2c043ae11a363b29d263096941c20918f474b1411afacb0a3b66c4827783fd7acd130ec79eb6
# ║  e25559c634060442234f5e9668c6aece203c7826430a76dca28d6c8d99ad8652e6d3a94b9558b8c044c4707e6f4f3929b64212436c0d72718a4d82959c02c072
# ║  d3d683d13dd574f5009429850e7c02358db259a488cb30e3c71a0dded1f679a89ac6b98719eed1560bbbe3a23684dca8d26aa1a770034ebca88712b4b2c60920
# ║  205d96b4f4bffb78c99c7467c9f7175530c4852643e9918230dab5f581b79abd98440e83c00506fd82aa137b818f1965e2c584e3698ae8b4e752feecd4e72cee
# ║  d0cef9c5a589ce0fd3894efd214a6375b7baff68a021dddb0715b17e80ce8741262262f968cdbf963c9ab0c00c6fb6f49ca536801399e157d1c128834bf2c8ba
# ║  990d61f87d7ab7cf175def6a90546373cde7e9119740c87c6d9a7050a62b0c2632458fc012eecb010a8686b7c78043631bfa037f86922c68114388b1a7473674
# ║  fbd782c58ab07936e6c4ce5414e8940b14d51f68df51b043afaf67243a175db04abf7681aea188aaab3302dc2aafae9fb6144f92e981a44cf8b076e8735a6f0c
# ║  578b663819e1d24f96ce3bc465ea0922e3bc74acdd7538a5cb1360626b8674e31075ad8eb0d10498b40d1465dc98470e57716e8b8908da6ba6aedfc37c6e85b0
# ║  ad41f1991d27f7df481121d019785d9adcf26f4c28a49f223452f247bc5ac27c56390e517342c9a998ff77a23ee1d7688c4822cb7797a5cd19fa12c3b6a0233b
# ║  715d58dafbf912192dd21b1c901126a89de0472cd551b22dc72ccb942fc44e701500c2e3d41d357c2f52dba89ab324189256c857c869b1921ada4fb4afd907d0
# ║  debf42265de1721bab64df8acdbe59e2631ab7fb2d2803e915c7e19b42b590b94f09f14828c6e9671714fcf0c3fbad64efe9b212abf62bbe7fc68200b0c9d98f
# ║  d0647bc0c04e0baa26f62614288adbee437d31c96fe95b5c2e985d955069d034797e5dd48e56d03f850f2f53a25c92a5845ea7718fe044d228dabbbff547551a
# ║  dbc789ca0bb80bf52d73a8e412e0834e30ea9e7a507a723de5e31b8161742524522b53ef808b91038c0b7597a929161863fda2ef5276daf111f56475dfd28d7b
# ║  d960e1bea0b71975417f695f35e83f237d35234d1f62e3ac3fde97b0a9588057f9ab310f4a75179595782dafa5e850ef4345aaa4d8bd9ee674440254e377cb32
# ║  7b5e69fdf49528f0d1e6a96c8709f46f01d80ce1a7e07d97d0212a473196298864c2b7896b39f7dc6f463476705d94fdd2609b795d314da9ba18a5c9c463e6c1
# ║  b1cc439de6f96145616e3a32bcfa812cc750f380b6503deef28228cf6a303d04bda2c7c6fe5034dc0f1433623d36c04b38f76b453b957d702bf0e8a6ffa80f04
# ║  7780aaa8e6f8f73ea01aa5fdca8bf353c418f2abcf9829fdaf6651f6119ec371a2aef23a915976db85044fadf8f406d40e9e6aa1c661c063b9e4e662d629b4ea
# ║  696d2a0b60f1f54d80c6fe6d4a9509612b9872b1d983227ee5353b78e3f6b4d677dca436831da466a40314c338204d0951833177aaba558e33ed475c37ec9f4a
# ║  3d7085c45a84f6677d033cd3af7c18a6099b2c7e850ffbe3984158e55106b5a2415b4daa599b392cec2a5e73a3c1f171ee1a480529b4275f55ebe8e68a42d86f
# ║  f892e85f4be9afe68d0e4c7bf10aa7be2f26aa65f47572ad6de6e93374a03662d41b5edab177b94230cb32ca8aac717cca99c85c805f0798763fb97a3f1247ed
# ║  b799f2016bfcde972b007945b83161f91c773fe90eb00ae767de57bfd7f655b3eb069591fa2dd9644be2997bc5044666683fe66c318519bada433de1a3e6aee2
# ║  fa4f8253abb256910aa77db63487ba6726294d73253906d0b255cc05ea05a01cb774d5ee140eebd3165822855c2b51e6f6c9c62bea6c60da15a3bf4a8fa5b5dd
# ║  c20539cef0cb327259e5acfc8c53c2abe4e0e4db3aff078f9d3fcdf39f1cea85f523629d8506529ab2c945fa524c7ad0db490ebd7d39e357c434b703034fb8a5
# ║  9c2a1b38a637c95d3cef2aaf573ea95ee0b7161a5042d111ad3b55a69dcd2501c298496d60a3ae3a94cf61761f9036a71730402159d11edcf7fe583b72220daf
# ║  0e12a54db2a4adc0cdd408fb250fa9413eb354ccb0ca880e0b3894b5e972181f23d13cfb483e3d10a9c147401013209bda44bc66df96c5c94f6e33630b414efd
# ║  9ca0130a2f9fe9110cd34709fff6048db22be45157a82cd1a6a89cf90c00d0dfd31dd19e32a6b98f65d71559cb70fd7335e442b46de7ef1fb325b684b312846c
# ║  6cb7d38899b2fa4ab9ba16926d2a009a14463c08809b5254922597456951548aaf4534da9ea56081abef02b8dba62820200bdc0939d7b23db9a94076cc5b7c16
# ║  c17efa66ecc59db6699e18422a5ecc646666bf482500a36b23b1945334f805cbe18546536e0806fd343a68077a66f175d618c4ad66ee2ec31aa17219c2f51788
# ║  03690383f79ec3c353d8c617897171a851072a1559b1c2fd99bfadbcb80eefc0646a6cd5ecd3cc119deb1137978d5c393e70b2ddb47c7daaf97dda614b2d7046
# ║  cd05e56920d9e66c5a65db8fe9625a34e4356f9dc5604594d5197035e2ce98f7abbf8280c3c686a5038cce6511b8c7dd5bd72d90128e972be0a190346aa88faf
# ║  5361c0c7e235fb8cc02604454d9c0fb6efb7c61b8bf08b234602eaa336441d514fd1931d949a143d9cb067e6306d18072ddf1f6882e5b1b694c89d71e02f79dd
# ║  e4b00cacb1a4cf5f3f2e820485be73b17e7db07e0ec36ad5a310c6f4e7013445893f9765bc6b2dac9d739ddf89f6c486975334f13e7524bd29f8d4ac3d52566c
# ║  58321909209b0c72a174146276598d21363ff74385b8ea3d01d2dc17d371f8120d12ce7b83f2992a91efa3e07b4ccf4957aafbc45b2daceed296013dcde900b4
# ║  244fe49cbd7d5789701161a22a63dcc4137ff80880a5e18bc29c629440f75e450fd86df0e8a0b553b3eb34908554a5039fc23fc0a121ebb68744302c0a0d10f0
# ║  a096cbd71a8c402e95c924186081c01dc3fec76afcacdb388e20750299a9b63f53cadaa381b34c2d65b124ee80cbc2ae68a0285f58c1df6d2616e0a65a0837ed
# ║  12870a760ca9fcaa124ad0476257a8886fa5e92b9275916354f4c7850d2e8c8df022e741e076791f84f35c85bb3bf6e4684af280c2a585b3131e589903fe499e
# ║  4820873486546d5dbb7ce388fe85b6803e1374b18e35b9bdc00f80a77a5bf4093116ddb7a04aadd9d3476ea131891557c82a524991aed8e12cc302c8fa7135e7
# ║  e7773fb1cc70285196d5b4d8785d32f56fda410ecbfbfe11cf2ae72348ff2fd8a48a1034167cc0975e2a3414c9a6c9762a5346c7827824bd6bbf8e1886b7176b
# ║  dfbe21730211a8ab547151f36fa34b31c3b9ca28895f2a5192f980bfaf080960f4c6dbe33c4094939a42a64701cb3b5cc378495610d2612d4191d3862081885a
# ║  7b40188bd280e8a2673368d016f216da5fbd1b55f15098dd4d97c97dfb8f38b9eccc8d319c5ad04ad383f6c0fb719e69201454a5d2973b6e3fa70e634618f499
# ║  c9eb9e8781d6d4fd507571a3af0e293157e427b29b7b6b89e119d853ec13455ac9735ed119c576047f06ce8d6042632842170654919eceb27bd428164d99640e
# ║  76dd7ca9394b5cac1ca80ac9dff8733dc33f05076ece11edd5eeb06ab0cc08655ab4ad86fb4a32f9f6cf4c614d5202ad6f39de9e0d9565af20af0092296ed6bc
# ║  e1152fa085c26c868d6e9106381ac37a8051243995480f31ebdc3a6b153b4bc5a216809c44a5f4b07d4997894b4dc1049916e64949decc81c089a9c2962c7847
# ║  39c4ae6c15c313723f87ae0a4c42969e612184cae6d5a23323d49d42f4daa648b35c3e1c786eac5d8483b899d60ffca28d2c475ff099136c43e7a038951ac87f
# ║  2e44d39b2202d813779c451edd446705d676952b4b1590b1e40c22ff7428acf658e48385be945d2d5e8ac6afba65a232612258883adc54ab8ce0ff8f2e73574b
# ║  655b4dd926e681cf88a897d72621d997faea378620a99cbdda7a5dd03091c53a733bf703d4e1723a0f464e31315c94297384adf10faf85a860b9f65da5d237f5
# ║  2946e73b4a5da386d0f8548cc487253994cab164a802874811250af8baeea3b755a8c1a312cadcf43c0dce90278760041e1d32cbbd074020364fa51f387d93bf
# ║  70cdfbf49ec3a7b8c229a0c76a4361d3825457b8abf5c36e0067942550fcbae29527ef1c8d73fc5d781687b4a564c23aa399487d87da045569941d0d2dbcb4a9
# ║  708a34d2d94952a62c1b395bba72357d24aa93d03e8b845ba413f453343638af50e1db40df4f25d002b372c06fb47928c5d8b69a787a9c54cb38766f03228cec
# ║  9db8951d922f08ab6ab4be74972e829286ba97c63a44340f317353c81a4860f25a0de1604fbf7300365a8280bf4ec972e98e33bed5e08ae833a0232828a47537
# ║  adf55973775c312c0c5195eb786ad1b4a59184be6df42bb2677ed9eb34073386526b07fbaa2f5d58fa3f36afd9b9d9c911657ba1bde5957f5627eaffd771e7c3
# ║  8a96882665a7bc1b86ac9ba97b6cb8bb72c8d79189c409b8b54efbfd9c26c9fd08d9ea3ef486769cf7eef12545223cee7405ec6e64f8986682ac2a5535d35bbb
# ║  86f9906c729aa9207cff533d1ddb065d2bbd8b4d2759aa4b3bb56144a2717bd35ebf95cf3471a3b734700b8749814f6089b6a007ddb7b42a2f3594d3d3ec5e86
# ║  13337e19c30de1ecc396a942eb570d7061b18fb639e4960493450c1fdf38a3aae11ece449d56362a7a876c6f2cb7710de94d29219070f41ab4a1b2488a13f3ea
# ║  14ce5059d118847c4678c035ff1af8d73f48f1ec3c7166ae788dae4479c7c5230419cc03228adfdb320f55903145e82de1354f972ac4e63636f4483e6b3dec37
# ║  bce6c382ec0678149b838cc103674d91ddd9afd39971e0c02d372f91bdfe394667c09daee507ab442e320454b12ea2914b14a56b85fe7f518cef8f80259ed70f
# ║  1b9febb10a9759fc43338abd2b8bd7c5cab2604dcb12bd3b013a16de20429f1df7eb3335af59e29b52d2213dea6544866a9e34f12a71c6e42934ed17b58383cb
# ║  b5d7e2cf26aebd072496c20f025e8baa8e82f3790741045fce74f85544aea0f7d9d16d2922d29c86680ab3780e900d814ab7366584a3cde76aa4684b9f8a5869
# ║  e13befe65477c77511151753294caa8d0a3b186687a302193dabd16f96e07deb3371d75073fe7b6109afbd62df713ab54e1bd6ca0151f175bcc6a8f3ca7bd1b5
# ║  9e91a1ba01e4665d805425004850b5be4606be2c86a0072c2e99228b1a7a595191a1536bb94adbc7bdbf2e08abb724c2d641a277f63959d0875f1e899ed34936
# ║  f3e73462acfe96d015d36c41a7aec753bc9608d8cd8262a4b402621afd36a1d97ea0e1d80d04624d028f1227c69ca7bd3bdca51e6d15ae7436442958080ecd7e
# ║  6e42d7d548008d88b24f7c3d22229ac9d63037985da2d515e34e67e1b66272413a53d4657aac5a8f91b59d95c507948f44d45c9c1cdcd085045e0fa0cadd8b2c
# ║  ab16beec09cc2444d1ba4c4054190eb3447eead73605cd2e32d391d7f7cd5811d7b8452e1d06a55a5ccadb6fbf46223ebe51049f0b9daa53473242d3611e829b
# ║  f8b5b53437261f98d8a85b57f76ebc8bff0613d57e2b27cf588eb149a100ae7fe6fb0291a5424c44cd04590aa8617f2d0fa7e1427fdcaaaf3029dbb345400386
# ║  5709f390f12cf119bfd285c2ef08af64d840d0a1bb5a05ab2fb5aaac3dc51ea1ac56b5eecdac083d87a2c3a15e4eff18611667a02baa1afc0777b5243c60a357
# ║  c17f91814fdf1b2d582df9b4def125cf3447c169707b61b6f5d5b8f7a73bd6aa4a42f8a6fd7de094e53797d273dca21134bc3a531920c4656c5dbec52fc30d61
# ║  f25776f6553891a7d348b7097e2c67b7504adb8bc6379d43a4308592eea36f53676059377ad87c0e7ef99a32772ddca76009c5615e2fad0ecb8f6a522eab64db
# ║  cab2e4f767bf4de75d5d1705a04921c672428ed202afb59e0567ad8e343555e39fe130e7e4936a11e30d10d82c8dcbd4a73dda4d38829081ff74c22e1e225d7c
# ║  25549116fe5ac6be46d0a534c34c09d48ab17553c8397bfa1c793c18383655a8307480ca18f50535cd330344e3de52b4560b4858ec244bcc30b5d900a59dbdee
# ║  34adbdd3f022c41fad0c5a81a90fff9a2674509721d8bd089e7177c709e48c0aaa8a9be6d0d4977301c8cd06737316fde93ac72be1f61267e605369bd7aadf61
# ║  475e8d90e2102331aa15575ba6bbec02050b43a6b3f00d153f40434f7fb3fc17c0ddf40112205c7299b2b4c2c6f0183eb4c2d000000000000000000000000000
# ║  000000000000000000000005090f161f232e33
# ╚═══ 1 ═══╝
