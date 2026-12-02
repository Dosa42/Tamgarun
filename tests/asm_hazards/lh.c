#include <stdio.h>
#include <stdint.h>
uint64_t lg_tuple(uint64_t); int64_t lg_mul64(int32_t,int32_t); uint64_t lg_u32ld(uint64_t,uint64_t); uint64_t lg_ne(uint64_t,uint64_t); uint64_t lg_else(uint64_t);
int64_t l2_st(int64_t); extern int16_t l2_i16[4]; extern uint64_t l2_guard;
int main(void){
 printf("lg_tuple(100)=0x%016llx (expect 0x0000000e00000002)\n",(unsigned long long)lg_tuple(100));
 printf("lg_mul64(100000,100000)=%lld (expect 10000000000)\n",(long long)lg_mul64(100000,100000));
 printf("lg_u32ld(2,0x1FFFFFFFF)=0x%llx (expect 0xffffffff)\n",(unsigned long long)lg_u32ld(2,0x1FFFFFFFFULL));
 printf("lg_ne(3,4)=%llu lg_ne(3,3)=%llu (expect 1,0)\n",(unsigned long long)lg_ne(3,4),(unsigned long long)lg_ne(3,3));
 printf("lg_else(3)=%llu lg_else(4)=%llu (expect 10,20)\n",(unsigned long long)lg_else(3),(unsigned long long)lg_else(4));
 l2_guard=0x1111111111111111ULL;
 printf("l2_st(0x7FFF)=%lld; l2_i16={%d,%d,%d,%d} l2_guard=0x%llx (guard was 0x1111111111111111)\n",(long long)l2_st(0x7FFF),l2_i16[0],l2_i16[1],l2_i16[2],l2_i16[3],(unsigned long long)l2_guard);
}
