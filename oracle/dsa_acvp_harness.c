/* TAMGARUN ML-DSA-87 ACVP harness for the UAGL exports (aarch64; link with build/all.o).
 * Protocol, one request per line, hex fields, '-' = empty byte string. Sign replies "<rc> <sig:4627>",
 * verify replies "<rc>" (rc printed as signed 32-bit decimal).
 *   G <xi:32>                        -> <pk:2592> <sk:4896>   crypto_sign_keypair            (Alg. 6)
 *   S <sk> <rnd> <msg>                                        crypto_sign  (legacy, empty ctx)
 *   V <pk> <sig> <msg>                                        crypto_verify(legacy, empty ctx)
 *   I <sk> <rnd> <M'>                                         mldsa87_sign_internal          (Alg. 7)
 *   J <pk> <sig> <M'>                                         mldsa87_verify_internal        (Alg. 8)
 *   C <sk> <rnd> <ctx> <msg>                                  mldsa87_sign_ctx               (Alg. 2)
 *   D <pk> <sig> <ctx> <msg>                                  mldsa87_verify_ctx             (Alg. 3)
 *   U <sk> <rnd> <mu:64>                                      mldsa87_sign_mu   (external mu)
 *   W <pk> <sig> <mu:64>                                      mldsa87_verify_mu (external mu)
 *   H <sk> <rnd> <ctx> <msg>                                  mldsa87_hash_sign_sha512       (Alg. 4, PH=SHA-512 in UAGL)
 *   K <pk> <sig> <ctx> <msg>                                  mldsa87_hash_verify_sha512     (Alg. 5)
 *   P <sk> <rnd> <ctx> <oid||PH(M)>                           mldsa87_prehash_sign           (Alg. 4, caller digest)
 *   Q <pk> <sig> <ctx> <oid||PH(M)>                           mldsa87_prehash_verify         (Alg. 5, caller digest)
 * Length parameters are uint64_t (the new exports take U64; the legacy U32 exports mask to 32 bits).
 * The ctx field is passed with its true length, so a 256-byte ctx exercises the -1 rejection. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint8_t u8; typedef uint64_t u64;
void crypto_sign_keypair(u8*pk,u8*sk,const u8*xi);
int32_t crypto_sign(u8*sig,const u8*m,u64 ml,const u8*sk,const u8*rnd);
int32_t crypto_verify(const u8*sig,u64 sl,const u8*m,u64 ml,const u8*pk);
int32_t mldsa87_sign_internal(u8*sig,const u8*mp,u64 mpl,const u8*sk,const u8*rnd);
int32_t mldsa87_verify_internal(const u8*sig,u64 sl,const u8*mp,u64 mpl,const u8*pk);
int32_t mldsa87_sign_ctx(u8*sig,const u8*m,u64 ml,const u8*ctx,u64 cl,const u8*sk,const u8*rnd);
int32_t mldsa87_verify_ctx(const u8*sig,u64 sl,const u8*m,u64 ml,const u8*ctx,u64 cl,const u8*pk);
int32_t mldsa87_sign_mu(u8*sig,const u8*mu,const u8*sk,const u8*rnd);
int32_t mldsa87_verify_mu(const u8*sig,u64 sl,const u8*mu,const u8*pk);
int32_t mldsa87_hash_sign_sha512(u8*sig,const u8*m,u64 ml,const u8*ctx,u64 cl,const u8*sk,const u8*rnd);
int32_t mldsa87_hash_verify_sha512(const u8*sig,u64 sl,const u8*m,u64 ml,const u8*ctx,u64 cl,const u8*pk);
int32_t mldsa87_prehash_sign(u8*sig,const u8*ph,u64 pl,const u8*ctx,u64 cl,const u8*sk,const u8*rnd);
int32_t mldsa87_prehash_verify(const u8*sig,u64 sl,const u8*ph,u64 pl,const u8*ctx,u64 cl,const u8*pk);
static int hv(int c){return c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:c>='A'&&c<='F'?c-'A'+10:-1;}
/* decode next space-separated hex token into malloc'd buffer; returns length or -1 */
static long tok(char**p,u8**out){char*s=*p;char*e=strchr(s,' ');size_t n=e?(size_t)(e-s):strlen(s);*p=e?e+1:s+n;
 *out=malloc(n/2+1);if(n==1&&s[0]=='-')return 0;if(n%2)return -1;
 for(size_t i=0;i<n/2;i++){int a=hv(s[2*i]),b=hv(s[2*i+1]);if(a<0||b<0)return -1;(*out)[i]=(u8)(a<<4|b);}return (long)(n/2);}
static void px(const u8*b,long n){static const char*h="0123456789abcdef";for(long i=0;i<n;i++){putchar(h[b[i]>>4]);putchar(h[b[i]&15]);}}
static u8 pk[2592],sk[4896],sig[4627];
static void sres(int32_t r){printf("%d ",r);px(sig,4627);putchar('\n');}
int main(void){char*line=NULL;size_t cap=0;ssize_t L;
 while((L=getline(&line,&cap,stdin))>0){
  while(L&&(line[L-1]=='\n'||line[L-1]=='\r'))line[--L]=0;
  if(!L)continue;
  char op=line[0];char*p=line+2;u8*f[4]={0,0,0,0};long n[4]={0,0,0,0};int nf=0,bad=0;
  if(line[1]!=' '){puts("ERR syntax");continue;}
  while(*p&&nf<4){n[nf]=tok(&p,&f[nf]);if(n[nf]<0)bad=1;nf++;}
  memset(sig,0,sizeof sig);
  if(bad)puts("ERR hex");
  else if(op=='G'&&nf==1&&n[0]==32){crypto_sign_keypair(pk,sk,f[0]);px(pk,2592);putchar(' ');px(sk,4896);putchar('\n');}
  else if(strchr("SICUHP",op)&&n[0]!=4896)puts("ERR sk");
  else if(strchr("SICUHP",op)&&n[1]!=32)puts("ERR rnd");
  else if(strchr("VJDWKQ",op)&&n[0]!=2592)puts("ERR pk");
  else if(op=='S'&&nf==3)sres(crypto_sign(sig,f[2],(u64)n[2],f[0],f[1]));
  else if(op=='V'&&nf==3)printf("%d\n",crypto_verify(f[1],(u64)n[1],f[2],(u64)n[2],f[0]));
  else if(op=='I'&&nf==3)sres(mldsa87_sign_internal(sig,f[2],(u64)n[2],f[0],f[1]));
  else if(op=='J'&&nf==3)printf("%d\n",mldsa87_verify_internal(f[1],(u64)n[1],f[2],(u64)n[2],f[0]));
  else if(op=='C'&&nf==4)sres(mldsa87_sign_ctx(sig,f[3],(u64)n[3],f[2],(u64)n[2],f[0],f[1]));
  else if(op=='D'&&nf==4)printf("%d\n",mldsa87_verify_ctx(f[1],(u64)n[1],f[3],(u64)n[3],f[2],(u64)n[2],f[0]));
  else if(op=='U'&&nf==3&&n[2]==64)sres(mldsa87_sign_mu(sig,f[2],f[0],f[1]));
  else if(op=='W'&&nf==3&&n[2]==64)printf("%d\n",mldsa87_verify_mu(f[1],(u64)n[1],f[2],f[0]));
  else if(op=='H'&&nf==4)sres(mldsa87_hash_sign_sha512(sig,f[3],(u64)n[3],f[2],(u64)n[2],f[0],f[1]));
  else if(op=='K'&&nf==4)printf("%d\n",mldsa87_hash_verify_sha512(f[1],(u64)n[1],f[3],(u64)n[3],f[2],(u64)n[2],f[0]));
  else if(op=='P'&&nf==4)sres(mldsa87_prehash_sign(sig,f[3],(u64)n[3],f[2],(u64)n[2],f[0],f[1]));
  else if(op=='Q'&&nf==4)printf("%d\n",mldsa87_prehash_verify(f[1],(u64)n[1],f[3],(u64)n[3],f[2],(u64)n[2],f[0]));
  else puts("ERR unsupported");
  for(int i=0;i<4;i++)free(f[i]);
  fflush(stdout);}
 free(line);return 0;}
