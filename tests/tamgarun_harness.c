/* Batch harness for TAMGARUN v1 seal/open (stdin lines -> stdout lines, hex; '-' = empty). */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
int32_t tmgr_recipient_pk(uint8_t*rpk,const uint8_t*rsk);
void tmgr_sender_pk(uint8_t*spk,const uint8_t*ssk);
int32_t tmgr_seal(uint8_t*out,const uint8_t*pt,uint64_t ptlen,const uint8_t*ssk,const uint8_t*rpk,const uint8_t*ent);
int32_t tmgr_open(uint8_t*pt,const uint8_t*w,uint64_t wlen,const uint8_t*rsk,const uint8_t*spk);
static long hx(const char*h,uint8_t*o){long n=0;if(!strcmp(h,"-"))return 0;for(;h[0]&&h[1];h+=2){unsigned v;sscanf(h,"%2x",&v);o[n++]=(uint8_t)v;}return n;}
static void px(const uint8_t*b,long n){if(n<=0){printf("-");return;}for(long i=0;i<n;i++)printf("%02x",b[i]);}
#define BIG (1<<21)
static char t[8],*a,*b,*c,*d;static uint8_t *A,*B,*C,*D,*O;
int main(void){a=malloc(BIG);b=malloc(BIG);c=malloc(BIG);d=malloc(BIG);A=malloc(BIG);B=malloc(BIG);C=malloc(BIG);D=malloc(BIG);O=malloc(BIG);
 while(scanf("%7s",t)==1){
  if(!strcmp(t,"RP")){scanf("%s",a);hx(a,A);int r=tmgr_recipient_pk(O,A);printf("%d ",r);px(O,1624);}
  else if(!strcmp(t,"SP")){scanf("%s",a);hx(a,A);tmgr_sender_pk(O,A);px(O,2649);}
  else if(!strcmp(t,"SEAL")){scanf("%s %s %s %s",a,b,c,d);hx(a,A);hx(b,B);hx(c,C);long n=hx(d,D);int r=tmgr_seal(O,D,(uint64_t)n,A,B,C);printf("%d ",r);px(O,r);}
  else if(!strcmp(t,"OPEN")){scanf("%s %s %s",a,b,c);hx(a,A);hx(b,B);long n=hx(c,C);int r=tmgr_open(O,C,(uint64_t)n,A,B);printf("%d ",r);px(O,r);}
  else return 3;
  printf("\n");fflush(stdout);}
 return 0;}
