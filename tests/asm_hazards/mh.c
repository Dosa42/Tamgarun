#include <stdio.h>
#include <stdint.h>
uint64_t mm_u32mul(uint64_t,uint64_t); typedef uint64_t (*f1)(uint64_t); uint64_t mm_u8(uint8_t);
int main(void){ f1 g=(f1)mm_u8;
 printf("U32 local x*y (0xFFFFFFFF*2) returned as U64 = 0x%llx (uint32_t semantics: 0xfffffffe)\n",(unsigned long long)mm_u32mul(0xFFFFFFFFu,2));
 printf("U8 param, caller leaves x0=0x1FF (ABI: only low 8 bits defined) -> 0x%llx (uint8_t semantics: 0xff)\n",(unsigned long long)g(0x1FF)); }
