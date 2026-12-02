#include <stdio.h>
#include <stdint.h>
typedef uint64_t (*f1)(uint64_t);
uint64_t sl_u32ret(uint32_t); uint64_t sl_small(uint64_t);
int main(void){ f1 g=(f1)sl_u32ret;
 printf("sl_u32ret(5) via uint32_t proto = %llu\n",(unsigned long long)sl_u32ret(5));
 printf("sl_u32ret with garbage upper W bits (x0=0xDEAD00000005) = 0x%llx (C semantics: 5)\n",(unsigned long long)g(0xDEAD00000005ULL));
 printf("sl_small(1)=%c\n",(int)sl_small(1)); }
