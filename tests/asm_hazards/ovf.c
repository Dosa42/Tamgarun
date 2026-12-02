#include <stdio.h>
#include <stdint.h>
uint32_t hz_store_u16(uint32_t);
extern uint16_t hz_b16[4]; extern int16_t hz_i16[4];
int main(void){ for(int i=0;i<4;i++) hz_i16[i]=0x7777;
 hz_store_u16(0xAAAABBBB);
 unsigned char *p=(unsigned char*)hz_b16; printf("bytes hz_b16..+24: "); for(int i=0;i<24;i++) printf("%02x ",p[i]); printf("\nhz_i16={%x,%x,%x,%x}\n",(uint16_t)hz_i16[0],(uint16_t)hz_i16[1],(uint16_t)hz_i16[2],(uint16_t)hz_i16[3]); }
