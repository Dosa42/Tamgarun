#include <stdio.h>
#include <stdint.h>
int64_t wk_mont(int64_t); int64_t wk_neglit(int64_t); int64_t wk_neglit2(int64_t); uint64_t wk_mask32(uint64_t,uint64_t);
static int16_t c_mont(int32_t a){ int16_t t=(int16_t)a*(int16_t)-3327; return (int16_t)((a-(int32_t)t*3329)>>16);}
int main(void){ int bad=0; uint32_t s=12345;
 for(int i=0;i<200000;i++){ s=s*1103515245u+12345u; int32_t a=(int32_t)(s%(2u*3329u*32768u))-3329*32768; if(wk_mont(a)!=c_mont(a)){ if(bad<3) printf("mont mismatch a=%d got=%lld C=%d\n",a,(long long)wk_mont(a),c_mont(a)); bad++;} }
 printf("mont masked-idiom: %d mismatches / 200000 (|a| < q*2^15)\n",bad);
 printf("a * -3 (a=5): got=%lld expect=-15\n",(long long)wk_neglit(5));
 printf("a * (0 - 3) (a=5): got=%lld expect=-15\n",(long long)wk_neglit2(5));
 printf("(a*b)&0xFFFFFFFF (0xFFFFFFFF*2): got=%llu expect=4294967294\n",(unsigned long long)wk_mask32(0xFFFFFFFFu,2)); }
