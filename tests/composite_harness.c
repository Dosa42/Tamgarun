/* Batch harness for the UAGL IETF composite layer. stdin lines -> stdout lines (hex, '-' = empty). */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
uint64_t tmgr_kem_pub(uint8_t*ek,const uint8_t*dk);
uint64_t tmgr_kem_encaps(uint8_t*ct,uint8_t*ss,const uint8_t*ek,const uint8_t*m,const uint8_t*eph);
uint64_t tmgr_kem_decaps(uint8_t*ss,const uint8_t*ct,const uint8_t*dk);
void tmgr_sig_pub(uint8_t*pk,const uint8_t*sk);
int32_t tmgr_sig_sign(uint8_t*sig,const uint8_t*m,uint64_t ml,const uint8_t*ctx,uint64_t cl,const uint8_t*sk,const uint8_t*rnd);
int32_t tmgr_sig_verify(const uint8_t*sig,const uint8_t*m,uint64_t ml,const uint8_t*ctx,uint64_t cl,const uint8_t*pk);
static long hx(const char*h,uint8_t*o){long n=0;if(!strcmp(h,"-"))return 0;for(;h[0]&&h[1];h+=2){unsigned v;sscanf(h,"%2x",&v);o[n++]=(uint8_t)v;}return n;}
static void px(const uint8_t*b,long n){if(!n)printf("-");for(long i=0;i<n;i++)printf("%02x",b[i]);}
static char t[8],a[20000],b[20000],c[20000],d[20000];
static uint8_t A[10000],B[10000],C[10000],D[10000],O1[8000],O2[64];
int main(void){
 while(scanf("%7s",t)==1){
  if(!strcmp(t,"KP")){scanf("%19999s",a);hx(a,A);uint64_t r=tmgr_kem_pub(O1,A);printf("%llu ",(unsigned long long)r);px(O1,1624);}
  else if(!strcmp(t,"KE")){scanf("%19999s %19999s %19999s",a,b,c);hx(a,A);hx(b,B);hx(c,C);uint64_t r=tmgr_kem_encaps(O1,O2,A,B,C);printf("%d ",r?1:0);px(O1,1624);printf(" ");px(O2,32);}
  else if(!strcmp(t,"KD")){scanf("%19999s %19999s",a,b);hx(a,A);hx(b,B);uint64_t r=tmgr_kem_decaps(O2,B,A);printf("%d ",r?1:0);px(O2,32);}
  else if(!strcmp(t,"SP")){scanf("%19999s",a);hx(a,A);tmgr_sig_pub(O1,A);px(O1,2649);}
  else if(!strcmp(t,"SS")){scanf("%19999s %19999s %19999s %19999s",a,b,c,d);hx(a,A);long cl=hx(b,B);long ml=hx(c,C);hx(d,D);int r=tmgr_sig_sign(O1,C,ml,B,cl,A,D);printf("%d ",r);px(O1,r?0:4741);}
  else if(!strcmp(t,"SV")){scanf("%19999s %19999s %19999s %19999s",a,b,c,d);hx(a,A);long cl=hx(b,B);long ml=hx(c,C);hx(d,D);printf("%d",tmgr_sig_verify(D,C,ml,B,cl,A));}
  else return 3;
  printf("\n");fflush(stdout);}
 return 0;}
