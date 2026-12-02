/* x86-64 ORACLE ONLY: maps the ML-KEM-1024 slot names onto libjade (formosa) mlkem1024 amd64 AVX2.
   libjade returns int (-1 on modulus/hash check failure, outputs zeroed); widened to uint64_t here. */
#include <stdint.h>
#include "mlkem1024.h"
uint64_t mlkem1024_keypair_derand(uint8_t*pk,uint8_t*sk,const uint8_t*c){return (uint64_t)(int64_t)jade_kem_mlkem_mlkem1024_amd64_avx2_keypair_derand(pk,sk,c);}
uint64_t mlkem1024_enc_derand(uint8_t*ct,uint8_t*ss,const uint8_t*pk,const uint8_t*m){return (uint64_t)(int64_t)jade_kem_mlkem_mlkem1024_amd64_avx2_enc_derand(ct,ss,pk,m);}
uint64_t mlkem1024_dec(uint8_t*ss,const uint8_t*ct,const uint8_t*sk){return (uint64_t)(int64_t)jade_kem_mlkem_mlkem1024_amd64_avx2_dec(ss,ct,sk);}
uint64_t mlkem1024_check_pk(const uint8_t*pk){return (uint64_t)(int64_t)jade_kem_mlkem_mlkem1024_amd64_avx2_check_pk(pk);}
uint64_t mlkem1024_check_sk(const uint8_t*sk){return (uint64_t)(int64_t)jade_kem_mlkem_mlkem1024_amd64_avx2_check_sk(sk);}
