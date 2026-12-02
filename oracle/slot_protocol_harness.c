/* TAMGARUN ML-KEM-1024 slot protocol harness (stdin/stdout, line oriented).
 *
 * Drives ANY implementation that exports the three slot names of docs/MLKEM_SLOT_CONTRACT.md:
 *   uint64_t mlkem1024_keypair_derand(uint8_t pk[1568], uint8_t sk[3168], const uint8_t coins[64]);
 *   uint64_t mlkem1024_enc_derand(uint8_t ct[1568], uint8_t ss[32], const uint8_t pk[1568], const uint8_t m[32]);
 *   uint64_t mlkem1024_dec(uint8_t ss[32], const uint8_t ct[1568], const uint8_t sk[3168]);
 * Build it for the target (aarch64) and run tests/vectors/check_mlkem_impl.py against it.
 *
 * PROTOCOL (all byte strings are lowercase/uppercase hex, fields separated by one space, one
 * request per line, one response line per request, responses flushed in order):
 *   K <d:32> <z:32>      ->  <rc> <pk:1568> <sk:3168>   keypair_derand(coins = d || z)
 *   E <pk:1568> <m:32>   ->  <rc> <ct:1568> <ss:32>     enc_derand
 *   D <sk:3168> <ct:1568>->  <rc> <ss:32>               dec
 *   CPK <pk:1568>        ->  <rc>    only if built with -DSLOT_HAS_CHECKS (mlkem1024_check_pk)
 *   CSK <sk:3168>        ->  <rc>    only if built with -DSLOT_HAS_CHECKS (mlkem1024_check_sk)
 *   I                    ->  ID <name> <checks:0|1>   (identification / handshake)
 * <rc> is the raw return value printed as unsigned decimal; 0 = success, anything else = failure.
 * Output buffers are zero-filled before every call and printed whatever the call left in them;
 * on rc != 0 a validator must only look at rc. Malformed request -> "ERR <reason>". Unknown
 * command -> "ERR unsupported". EOF ends the process with exit status 0.
 */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#ifndef SLOT_NAME
#define SLOT_NAME "slot"
#endif
uint64_t mlkem1024_keypair_derand(uint8_t*pk,uint8_t*sk,const uint8_t*coins);
uint64_t mlkem1024_enc_derand(uint8_t*ct,uint8_t*ss,const uint8_t*pk,const uint8_t*m);
uint64_t mlkem1024_dec(uint8_t*ss,const uint8_t*ct,const uint8_t*sk);
#ifdef SLOT_HAS_CHECKS
uint64_t mlkem1024_check_pk(const uint8_t*pk);
uint64_t mlkem1024_check_sk(const uint8_t*sk);
#endif
enum{PK=1568,SK=3168,CT=1568,SS=32};
static char line[2*(SK+CT)+64];
static uint8_t pk[PK],sk[SK],ct[CT],ss[SS],co[64];
static int hv(int c){return c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:c>='A'&&c<='F'?c-'A'+10:-1;}
/* parse exactly n bytes of hex starting at *p, followed by ' ' or end; advance *p past separator */
static int field(char**p,uint8_t*out,int n){char*s=*p;for(int i=0;i<n;i++){int a=hv(s[2*i]),b=hv(s[2*i+1]);if(a<0||b<0)return -1;out[i]=(uint8_t)(a<<4|b);}
 s+=2*n;if(*s==' ')s++;else if(*s!=0)return -1;*p=s;return 0;}
static void px(const uint8_t*b,int n){static const char*h="0123456789abcdef";putchar(' ');for(int i=0;i<n;i++){putchar(h[b[i]>>4]);putchar(h[b[i]&15]);}}
int main(void){
 while(fgets(line,sizeof line,stdin)){
  size_t L=strlen(line); while(L&&(line[L-1]=='\n'||line[L-1]=='\r'))line[--L]=0;
  if(!L)continue;
  char*p=strchr(line,' '); char*arg=p?p+1:line+L; if(p)*p=0;
  uint64_t rc;
  if(!strcmp(line,"I")){
#ifdef SLOT_HAS_CHECKS
   printf("ID %s 1\n",SLOT_NAME);
#else
   printf("ID %s 0\n",SLOT_NAME);
#endif
  }else if(!strcmp(line,"K")){
   if(field(&arg,co,32)||field(&arg,co+32,32)||*arg){puts("ERR K args");}
   else{memset(pk,0,PK);memset(sk,0,SK);rc=mlkem1024_keypair_derand(pk,sk,co);printf("%llu",(unsigned long long)rc);px(pk,PK);px(sk,SK);putchar('\n');}
  }else if(!strcmp(line,"E")){
   if(field(&arg,pk,PK)||field(&arg,co,32)||*arg){puts("ERR E args");}
   else{memset(ct,0,CT);memset(ss,0,SS);rc=mlkem1024_enc_derand(ct,ss,pk,co);printf("%llu",(unsigned long long)rc);px(ct,CT);px(ss,SS);putchar('\n');}
  }else if(!strcmp(line,"D")){
   if(field(&arg,sk,SK)||field(&arg,ct,CT)||*arg){puts("ERR D args");}
   else{memset(ss,0,SS);rc=mlkem1024_dec(ss,ct,sk);printf("%llu",(unsigned long long)rc);px(ss,SS);putchar('\n');}
#ifdef SLOT_HAS_CHECKS
  }else if(!strcmp(line,"CPK")){
   if(field(&arg,pk,PK)||*arg)puts("ERR CPK args");else printf("%llu\n",(unsigned long long)mlkem1024_check_pk(pk));
  }else if(!strcmp(line,"CSK")){
   if(field(&arg,sk,SK)||*arg)puts("ERR CSK args");else printf("%llu\n",(unsigned long long)mlkem1024_check_sk(sk));
#endif
  }else puts("ERR unsupported");
  fflush(stdout);
 }
 return 0;}
