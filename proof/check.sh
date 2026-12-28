#!/bin/sh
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
