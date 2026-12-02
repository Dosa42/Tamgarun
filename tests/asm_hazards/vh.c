#include <stdio.h>
#include <stdint.h>
uint64_t vb_and3(uint64_t,uint64_t,uint64_t), vb_baresub(uint64_t,uint64_t), vb_ult(uint64_t,uint64_t), vb_closer(uint64_t), vb_mul64(uint64_t,uint64_t), vb_inc(uint64_t);
int32_t vb_i32ld(int32_t); uint64_t vc_and2(uint64_t,uint64_t), vc_and3cmp(uint64_t,uint64_t,uint64_t);
int main(void){
 printf("vb_and3(1,1,1)=%llu (expect 1)\n",(unsigned long long)vb_and3(1,1,1));
 printf("vb_and3(1,1,2)=%llu (expect 1)\n",(unsigned long long)vb_and3(1,1,2));
 printf("vb_and3(1,0,2)=%llu (expect 0)\n",(unsigned long long)vb_and3(1,0,2));
 printf("vc_and2(1,1)=%llu (expect 1) vc_and2(1,0)=%llu (expect 0)\n",(unsigned long long)vc_and2(1,1),(unsigned long long)vc_and2(1,0));
 printf("vc_and3cmp(1,1,1)=%llu (expect 1) (1,1,0)=%llu (expect 0) (0,1,1)=%llu (expect 0)\n",(unsigned long long)vc_and3cmp(1,1,1),(unsigned long long)vc_and3cmp(1,1,0),(unsigned long long)vc_and3cmp(0,1,1));
 printf("vb_baresub(10,3)=%llu (expect 7)\n",(unsigned long long)vb_baresub(10,3));
 printf("vb_ult(1,1<<63)=%llu (expect 1, unsigned)\n",(unsigned long long)vb_ult(1,1ULL<<63));
 printf("vb_closer(1)=%llu (expect 7)\n",(unsigned long long)vb_closer(1));
 printf("vb_mul64(2^33+1,2^33+3)=%llx (expect %llx)\n",(unsigned long long)vb_mul64((1ULL<<33)+1,(1ULL<<33)+3),(unsigned long long)(((1ULL<<33)+1)*((1ULL<<33)+3)));
 printf("vb_inc(41)=%llu (expect 42)\n",(unsigned long long)vb_inc(41));
 printf("vb_i32ld(-5)=%d (expect 0)\n",vb_i32ld(-5));
}
