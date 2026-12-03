/* Wycheproof / CCTV harness for TAMGARUN primitives.
 * Links ONLY build/tamgarun/all.o (src/primitives.uagl + src/mlkem1024.uagl) and calls the UAGL exports directly.
 *
 * Why a separate harness: tests/prim_harness.c covers ML-DSA-87 and Ed25519 only and takes one vector per
 * process (argv file paths). Wycheproof needs AES-256-GCM, X25519, HMAC/HKDF-SHA256 and ML-KEM-1024 as well,
 * and several thousand vectors, so this harness reads one request per stdin line and answers one line on
 * stdout (same convention as oracle/slot_protocol_harness.c). Byte strings are lowercase hex; "-" is the
 * empty string. Every answer is flushed. Unknown op or malformed field -> "ERR <reason>".
 *
 *   GCME  key32 iv12 aad pt          -> rc ct tag16          aes256_gcm_encrypt_aad
 *   GCMD  key32 iv12 aad ct tag16    -> rc pt                aes256_gcm_decrypt_aad
 *   X25519 k32 u32                   -> out32                x25519
 *   EDV   pk32 sig64 msg             -> rc                   ed25519_verify (0 = accept)
 *   HMAC  key msg                    -> tag32                hmac_sha256
 *   HKDF  ikm salt info size         -> rc okm               hkdf_sha256 (size decimal)
 *   KEMKG seed64(d||z)               -> rc ek dk             mlkem1024_keypair_derand
 *   KEMCPK ek1568                    -> rc                   mlkem1024_check_pk
 *   KEMCSK dk3168                    -> rc                   mlkem1024_check_sk
 *   KEMENC ek1568 m32                -> rc c K               mlkem1024_enc_derand
 *   KEMDEC dk3168 c1568              -> rc K                 mlkem1024_dec
 *   DSAKG xi32                       -> pk sk                crypto_sign_keypair
 *   DSAS  sk4896 msg ctx rnd32       -> rc sig               mldsa87_sign_ctx
 *   DSASMU sk4896 mu64 rnd32         -> rc sig               mldsa87_sign_mu
 *   DSAV  pk2592 sig msg ctx         -> rc                   mldsa87_verify_ctx (sig length passed as given)
 *   DSAVMU pk2592 sig mu64           -> rc                   mldsa87_verify_mu
 *
 * Length arguments are passed as 64-bit values even where the UAGL parameter is U32, because the UAGL
 * assembler does not extend narrow parameters coming from C (tests/asm_hazards).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint8_t u8; typedef uint64_t u64;

int32_t aes256_gcm_encrypt_aad(u8*ct,u8*tag,const u8*key,const u8*iv,const u8*pt,u64 ptl,const u8*aad,u64 aadl);
int32_t aes256_gcm_decrypt_aad(u8*pt,const u8*key,const u8*iv,const u8*ct,u64 ctl,const u8*aad,u64 aadl,const u8*tag);
void x25519(u8*out,const u8*k,const u8*u);
int32_t ed25519_verify(const u8*sig,const u8*m,u64 ml,const u8*pk);
void hmac_sha256(u8*out,const u8*k,u64 kl,const u8*m,u64 ml);
int32_t hkdf_sha256(u8*okm,u64 okml,const u8*salt,u64 sl,const u8*ikm,u64 il,const u8*info,u64 nl);
int64_t mlkem1024_keypair_derand(u8*pk,u8*sk,const u8*coins);
int64_t mlkem1024_enc_derand(u8*ct,u8*ss,const u8*pk,const u8*m);
int64_t mlkem1024_dec(u8*ss,const u8*ct,const u8*sk);
int64_t mlkem1024_check_pk(const u8*pk);
int64_t mlkem1024_check_sk(const u8*sk);
void crypto_sign_keypair(u8*pk,u8*sk,const u8*xi);
int32_t mldsa87_sign_ctx(u8*sig,const u8*m,u64 ml,const u8*ctx,u64 cl,const u8*sk,const u8*rnd);
int32_t mldsa87_sign_mu(u8*sig,const u8*mu,const u8*sk,const u8*rnd);
int32_t mldsa87_verify_ctx(const u8*sig,u64 sl,const u8*m,u64 ml,const u8*ctx,u64 cl,const u8*pk);
int32_t mldsa87_verify_mu(const u8*sig,u64 sl,const u8*mu,const u8*pk);

#define MAXF 8
static char *tok[MAXF]; static int ntok;
static u8 *fb[MAXF]; static size_t fl[MAXF], fcap[MAXF];

static int hv(int c){return c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:c>='A'&&c<='F'?c-'A'+10:-1;}
/* decode field i (1-based token) into fb[i]; buffer always >= 16 KiB so fixed-size reads never run past it */
static int field(int i){
  const char*s=tok[i]; size_t n=strlen(s);
  if(!strcmp(s,"-"))n=0;
  if(n&1)return -1;
  size_t need=n/2+16384;
  if(fcap[i]<need){free(fb[i]);fb[i]=calloc(1,need);if(!fb[i]){fcap[i]=0;return -1;}fcap[i]=need;}
  else memset(fb[i],0,fcap[i]);
  for(size_t j=0;j<n/2;j++){int a=hv(s[2*j]),b=hv(s[2*j+1]);if(a<0||b<0)return -1;fb[i][j]=(u8)(a<<4|b);}
  fl[i]=n/2; return 0;
}
static int need(int nf,const size_t*len){ /* len[k]==SIZE_MAX: any length */
  if(ntok!=nf+1){printf("ERR argc\n");return -1;}
  for(int i=1;i<=nf;i++){if(field(i)){printf("ERR hex %d\n",i);return -1;}
    if(len[i-1]!=SIZE_MAX&&fl[i]!=len[i-1]){printf("ERR len %d %zu\n",i,fl[i]);return -1;}}
  return 0;
}
static void px(const u8*b,size_t n){if(!n){fputs(" -",stdout);return;}putchar(' ');for(size_t i=0;i<n;i++)printf("%02x",b[i]);}
#define A SIZE_MAX

int main(void){
  char*line=NULL; size_t cap=0; ssize_t r;
  static u8 o1[16384],o2[16384];
  while((r=getline(&line,&cap,stdin))>0){
    if(line[r-1]=='\n')line[--r]=0;
    ntok=0; for(char*p=strtok(line," ");p&&ntok<MAXF;p=strtok(NULL," "))tok[ntok++]=p;
    if(!ntok)continue;
    const char*op=tok[0];
    memset(o1,0,sizeof o1); memset(o2,0,sizeof o2);
    if(!strcmp(op,"GCME")){size_t L[]={32,12,A,A};if(need(4,L)==0){
        int rc=aes256_gcm_encrypt_aad(o1,o2,fb[1],fb[2],fb[4],fl[4],fb[3],fl[3]);printf("%d",rc);px(o1,fl[4]);px(o2,16);putchar('\n');}}
    else if(!strcmp(op,"GCMD")){size_t L[]={32,12,A,A,16};if(need(5,L)==0){
        int rc=aes256_gcm_decrypt_aad(o1,fb[1],fb[2],fb[4],fl[4],fb[3],fl[3],fb[5]);printf("%d",rc);px(o1,fl[4]);putchar('\n');}}
    else if(!strcmp(op,"X25519")){size_t L[]={32,32};if(need(2,L)==0){x25519(o1,fb[1],fb[2]);for(int i=0;i<32;i++)printf("%02x",o1[i]);putchar('\n');}}
    else if(!strcmp(op,"EDV")){size_t L[]={32,64,A};if(need(3,L)==0)printf("%d\n",ed25519_verify(fb[2],fb[3],fl[3],fb[1]));}
    else if(!strcmp(op,"HMAC")){size_t L[]={A,A};if(need(2,L)==0){hmac_sha256(o1,fb[1],fl[1],fb[2],fl[2]);for(int i=0;i<32;i++)printf("%02x",o1[i]);putchar('\n');}}
    else if(!strcmp(op,"HKDF")){
      if(ntok!=5){printf("ERR argc\n");}
      else{u64 size=strtoull(tok[4],NULL,10);tok[4]=(char*)"-";size_t L[]={A,A,A,A};
        if(need(4,L)==0){u8*okm=calloc(1,size+16);int rc=hkdf_sha256(okm,size,fb[2],fl[2],fb[1],fl[1],fb[3],fl[3]);
          printf("%d",rc);px(okm,rc==0?size:0);putchar('\n');free(okm);}}}
    else if(!strcmp(op,"KEMKG")){size_t L[]={64};if(need(1,L)==0){long long rc=mlkem1024_keypair_derand(o1,o2,fb[1]);printf("%lld",rc);px(o1,1568);px(o2,3168);putchar('\n');}}
    else if(!strcmp(op,"KEMCPK")){size_t L[]={1568};if(need(1,L)==0)printf("%lld\n",(long long)mlkem1024_check_pk(fb[1]));}
    else if(!strcmp(op,"KEMCSK")){size_t L[]={3168};if(need(1,L)==0)printf("%lld\n",(long long)mlkem1024_check_sk(fb[1]));}
    else if(!strcmp(op,"KEMENC")){size_t L[]={1568,32};if(need(2,L)==0){long long rc=mlkem1024_enc_derand(o1,o2,fb[1],fb[2]);printf("%lld",rc);px(o1,1568);px(o2,32);putchar('\n');}}
    else if(!strcmp(op,"KEMDEC")){size_t L[]={3168,1568};if(need(2,L)==0){long long rc=mlkem1024_dec(o1,fb[2],fb[1]);printf("%lld",rc);px(o1,32);putchar('\n');}}
    else if(!strcmp(op,"DSAKG")){size_t L[]={32};if(need(1,L)==0){crypto_sign_keypair(o1,o2,fb[1]);px(o1,2592);px(o2,4896);putchar('\n');}}
    else if(!strcmp(op,"DSAS")){size_t L[]={4896,A,A,32};if(need(4,L)==0){int rc=mldsa87_sign_ctx(o1,fb[2],fl[2],fb[3],fl[3],fb[1],fb[4]);printf("%d",rc);px(o1,4627);putchar('\n');}}
    else if(!strcmp(op,"DSASMU")){size_t L[]={4896,64,32};if(need(3,L)==0){int rc=mldsa87_sign_mu(o1,fb[2],fb[1],fb[3]);printf("%d",rc);px(o1,4627);putchar('\n');}}
    else if(!strcmp(op,"DSAV")){size_t L[]={2592,A,A,A};if(need(4,L)==0)printf("%d\n",mldsa87_verify_ctx(fb[2],fl[2],fb[3],fl[3],fb[4],fl[4],fb[1]));}
    else if(!strcmp(op,"DSAVMU")){size_t L[]={2592,A,64};if(need(3,L)==0)printf("%d\n",mldsa87_verify_mu(fb[2],fl[2],fb[3],fb[1]));}
    else printf("ERR op\n");
    fflush(stdout);
  }
  return 0;
}
