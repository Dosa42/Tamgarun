#include <stdio.h>
#include <stdint.h>
#include "mlkem1024.h"
static uint8_t pk[1568],sk[3168],ct[1568],ss[32],ss2[32],c[96];
static void px(const uint8_t*b,int n){for(int i=0;i<n;i++)printf("%02x",b[i]);printf("\n");}
int main(void){ if(fread(c,1,96,stdin)!=96) return 2;
 int r1=jade_kem_mlkem_mlkem1024_amd64_avx2_keypair_derand(pk,sk,c);
 int r2=jade_kem_mlkem_mlkem1024_amd64_avx2_enc_derand(ct,ss,pk,c+64);
 int r3=jade_kem_mlkem_mlkem1024_amd64_avx2_dec(ss2,ct,sk);
 px(pk,1568);px(sk,3168);px(ct,1568);px(ss,32);px(ss2,32);
 ct[5]^=1; jade_kem_mlkem_mlkem1024_amd64_avx2_dec(ss2,ct,sk); px(ss2,32);
 fprintf(stderr,"%d %d %d\n",r1,r2,r3); return 0;}
