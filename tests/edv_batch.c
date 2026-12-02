/* Batch Ed25519 verify harness: each stdin line "sighex pkhex msghex|-" -> prints verify result. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
int ed25519_verify(const uint8_t*sig,const uint8_t*m,uint32_t ml,const uint8_t*pk);
static long hx(const char*h,uint8_t*o){long n=0;if(!strcmp(h,"-"))return 0;for(;h[0]&&h[1];h+=2){unsigned v;sscanf(h,"%2x",&v);o[n++]=(uint8_t)v;}return n;}
int main(void){static char s[300],p[300],m[20000];static uint8_t sb[64],pb[32],mb[10000];
 while(scanf("%299s %299s %19999s",s,p,m)==3){if(hx(s,sb)!=64||hx(p,pb)!=32)return 3;long ml=hx(m,mb);
  printf("%d\n",ed25519_verify(sb,mb,(uint32_t)ml,pb));}return 0;}
