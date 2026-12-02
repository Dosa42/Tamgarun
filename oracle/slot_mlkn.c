/* x86-64 ORACLE ONLY: ML-KEM-1024 slot names + check_pk/check_sk on mlkem-native v1.3.0 (prefix mlkref). */
#include <stdint.h>
int mlkref_keypair_derand(uint8_t*pk,uint8_t*sk,const uint8_t*c);
int mlkref_enc_derand(uint8_t*ct,uint8_t*ss,const uint8_t*pk,const uint8_t*c);
int mlkref_dec(uint8_t*ss,const uint8_t*ct,const uint8_t*sk);
int mlkref_check_pk(const uint8_t*pk);
int mlkref_check_sk(const uint8_t*sk);
uint64_t mlkem1024_keypair_derand(uint8_t*pk,uint8_t*sk,const uint8_t*c){return (uint64_t)(int64_t)mlkref_keypair_derand(pk,sk,c);}
uint64_t mlkem1024_enc_derand(uint8_t*ct,uint8_t*ss,const uint8_t*pk,const uint8_t*c){return (uint64_t)(int64_t)mlkref_enc_derand(ct,ss,pk,c);}
uint64_t mlkem1024_dec(uint8_t*ss,const uint8_t*ct,const uint8_t*sk){return (uint64_t)(int64_t)mlkref_dec(ss,ct,sk);}
uint64_t mlkem1024_check_pk(const uint8_t*pk){return (uint64_t)(int64_t)mlkref_check_pk(pk);}
uint64_t mlkem1024_check_sk(const uint8_t*sk){return (uint64_t)(int64_t)mlkref_check_sk(sk);}
