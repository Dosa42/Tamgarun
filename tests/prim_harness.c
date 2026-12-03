/* Hosted harness for direct primitive checks on build/tamgarun/all.o (primitives.uagl + mlkem1024.uagl, nothing else).
 * Modes: dsa / dsax / edv / edsm (argv files, tests/test_mldsa.py) and batch (stdin line protocol, tests/test_hosted_diff.py).
 * Integer parameters are declared u64 so the full X register is defined (UAGL does not zero/sign-extend narrow
 * parameters, docs/COMPILER_BUGS.md #77); INT32/S32 results are read as int32_t, INT64 as int64_t. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <sys/types.h>
typedef uint8_t u8; typedef uint64_t u64;
void crypto_sign_keypair(uint8_t*pk,uint8_t*sk,const uint8_t*xi);
int32_t crypto_sign(uint8_t*sig,const uint8_t*m,u64 ml,const uint8_t*sk,const uint8_t*rnd);
int32_t crypto_verify(const uint8_t*sig,u64 sl,const uint8_t*m,u64 ml,const uint8_t*pk);
int32_t ed25519_sign(uint8_t*sig,const uint8_t*m,u64 ml,const uint8_t*sk,const uint8_t*pk);
void ed25519_publickey(const uint8_t*sk,uint8_t*pk);
int32_t ed25519_verify(const uint8_t*sig,const uint8_t*m,u64 ml,const uint8_t*pk);
/* FIPS 204 interface family (src/primitives.uagl, MLDSA87_FIPS204_API): U64 lengths */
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
static uint8_t*rd(const char*f,long*n){FILE*h=fopen(f,"rb");if(!h)exit(2);fseek(h,0,SEEK_END);*n=ftell(h);rewind(h);uint8_t*b=malloc(*n+1);if(fread(b,1,*n,h)!=(size_t)*n)exit(2);fclose(h);return b;}
static void px(const uint8_t*b,long n){for(long i=0;i<n;i++)printf("%02x",b[i]);printf("\n");}
/* ---- batch mode: one request per stdin line, one reply line per request. Byte strings are lowercase hex, '-' = empty;
 * integers are decimal; CHUNKS is a comma-separated list of chunk lengths ('-' = whole input at once).
 * Every reply starts with the C return value where the function has one. Unknown op -> "ERR". ---- */
void sha256(u8*out,const u8*m,u64 ml);
void sha256_init(u8*st); void sha256_update(u8*st,const u8*m,u64 ml); void sha256_final(u8*st,u8*out);
void sha512(u8*out,const u8*m,u64 ml); void sha512_oneshot(const u8*m,u64 ml,u8*out);
void sha512_init(u8*st); void sha512_update(u8*st,const u8*m,u64 ml); void sha512_final(u8*st,u8*out);
void hmac_sha256(u8*out,const u8*k,u64 kl,const u8*m,u64 ml);
void hkdf_sha256_extract(u8*prk,const u8*salt,u64 sl,const u8*ikm,u64 il);
int32_t hkdf_sha256_expand(u8*okm,u64 ol,const u8*prk,const u8*info,u64 nl);
int32_t hkdf_sha256(u8*okm,u64 ol,const u8*salt,u64 sl,const u8*ikm,u64 il,const u8*info,u64 nl);
void shake128_init(u8*s); void shake128_absorb(u8*s,const u8*d,u64 l); void shake128_finalize(u8*s); void shake128_squeezeblock(u8*s,u8*o);
void shake256_init(u8*s); void shake256_absorb(u8*s,const u8*d,u64 l); void shake256_finalize(u8*s); void shake256_squeeze(u8*s,u8*o,u64 ol);
void shake256(u8*out,u64 ol,const u8*in,u64 il);
void mlkem_sha3_256(u8*out,const u8*in,u64 il); void mlkem_sha3_512(u8*out,const u8*in,u64 il);
void mlkem_sha3_512_2(u8*out,const u8*a,u64 al,const u8*b,u64 bl);
void mlkem_shake128(u8*out,u64 ol,const u8*in,u64 il); void mlkem_shake256(u8*out,u64 ol,const u8*in,u64 il);
void mlkem_shake256_2(u8*out,u64 ol,const u8*a,u64 al,const u8*b,u64 bl);
void x25519(u8*out,const u8*k,const u8*u);
int32_t aes256_gcm_encrypt(u8*ct,u8*tag,const u8*key,const u8*iv,const u8*pt,u64 pl);
int32_t aes256_gcm_encrypt_aad(u8*ct,u8*tag,const u8*key,const u8*iv,const u8*pt,u64 pl,const u8*aad,u64 al);
int32_t aes256_gcm_decrypt(u8*pt,const u8*key,const u8*iv,const u8*ct,u64 cl,const u8*tag);
int32_t aes256_gcm_decrypt_aad(u8*pt,const u8*key,const u8*iv,const u8*ct,u64 cl,const u8*aad,u64 al,const u8*tag);
#define KEMDECL(P) int64_t P##_keypair_derand(u8*pk,u8*sk,const u8*coins); int64_t P##_enc_derand(u8*ct,u8*ss,const u8*pk,const u8*coins); \
 int64_t P##_dec(u8*ss,const u8*ct,const u8*sk); int64_t P##_check_pk(const u8*pk); int64_t P##_check_sk(const u8*sk);
KEMDECL(mlkem512) KEMDECL(mlkem768) KEMDECL(mlkem1024)
KEMDECL(jade_kem_mlkem_mlkem512_aarch64_uagl) KEMDECL(jade_kem_mlkem_mlkem768_aarch64_uagl) KEMDECL(jade_kem_mlkem_mlkem1024_aarch64_uagl)
typedef struct{int k;int64_t(*kg)(u8*,u8*,const u8*);int64_t(*en)(u8*,u8*,const u8*,const u8*);int64_t(*de)(u8*,const u8*,const u8*);
 int64_t(*cp)(const u8*);int64_t(*cs)(const u8*);long ek,dk,ct;}Kem;
#define KEMROW(K,P,EK,DK,CT) {K,P##_keypair_derand,P##_enc_derand,P##_dec,P##_check_pk,P##_check_sk,EK,DK,CT}
static const Kem KEMS[6]={KEMROW(512,mlkem512,800,1632,768),KEMROW(768,mlkem768,1184,2400,1088),KEMROW(1024,mlkem1024,1568,3168,1568),
 KEMROW(-512,jade_kem_mlkem_mlkem512_aarch64_uagl,800,1632,768),KEMROW(-768,jade_kem_mlkem_mlkem768_aarch64_uagl,1184,2400,1088),
 KEMROW(-1024,jade_kem_mlkem_mlkem1024_aarch64_uagl,1568,3168,1568)};

#define NB 8
#define CAP (1L<<20)
static u8*BUF[NB+2]; static long LEN[NB+2];
static char*tok(char**p){char*s=*p;while(*s==' ')s++;if(!*s)return NULL;char*e=s;while(*e&&*e!=' ')e++;if(*e)*e++=0;*p=e;return s;}
static int hv(int c){return c>='0'&&c<='9'?c-'0':c>='a'&&c<='f'?c-'a'+10:c>='A'&&c<='F'?c-'A'+10:-1;}
static long hb(const char*h,u8*o){if(!h)return -1;if(!strcmp(h,"-"))return 0;long n=0;for(;h[0]&&h[1];h+=2){int a=hv(h[0]),b=hv(h[1]);if(a<0||b<0||n>=CAP)return -1;o[n++]=(u8)(a<<4|b);}return h[0]?-1:n;}
static void ph(const u8*b,long n){if(n<=0){fputs("-",stdout);return;}static const char X[]="0123456789abcdef";for(long i=0;i<n;i++){putchar(X[b[i]>>4]);putchar(X[b[i]&15]);}}
static void sp(void){putchar(' ');}
static long chunks(const char*s,long total,long*out,long max){long n=0;if(!s||!strcmp(s,"-")){out[0]=total;return 1;}
 while(*s&&n<max){out[n++]=strtol(s,(char**)&s,10);if(*s==',')s++;}return n;}
/* absorb/squeeze helpers driven by a chunk list (the remainder after the listed chunks is processed last) */
typedef void(*upd_f)(u8*,const u8*,u64);
static void feed(u8*st,upd_f f,const u8*m,long ml,const char*cs){static long c[4096];long n=chunks(cs,ml,c,4096),o=0;
 for(long i=0;i<n&&o<ml;i++){long l=c[i];if(l>ml-o)l=ml-o;f(st,m+o,(u64)l);o+=l;}if(o<ml)f(st,m+o,(u64)(ml-o));}
static _Alignas(64) u8 ST[8192];
static int kemidx(const char*s){int k=atoi(s);for(int i=0;i<6;i++)if(KEMS[i].k==k)return i;return -1;}

static int batch_main(void){
 for(int i=0;i<NB+2;i++){BUF[i]=malloc(CAP+64);if(!BUF[i])return 2;}
 u8*O=BUF[NB],*O2=BUF[NB+1];
 char*line=NULL;size_t lc=0;ssize_t r;
 while((r=getline(&line,&lc,stdin))>0){
  if(line[r-1]=='\n')line[--r]=0;
  char*p=line; char*op=tok(&p); if(!op)continue;
  char*t[16];int nt=0;while(nt<16&&(t[nt]=tok(&p)))nt++;
#define B(i) BUF[i]
#define HX(i) (LEN[i]=hb(t[i],BUF[i]))
#define NEED(n) if(nt<(n)){puts("ERR args");fflush(stdout);continue;}
  if(!strcmp(op,"H256")){NEED(1)HX(0);sha256(O,B(0),LEN[0]);ph(O,32);}
  else if(!strcmp(op,"H256S")){NEED(2)HX(1);memset(ST,0,sizeof ST);sha256_init(ST);feed(ST,sha256_update,B(1),LEN[1],t[0]);sha256_final(ST,O);ph(O,32);}
  else if(!strcmp(op,"H512")){NEED(1)HX(0);sha512(O,B(0),LEN[0]);ph(O,64);}
  else if(!strcmp(op,"H512O")){NEED(1)HX(0);sha512_oneshot(B(0),LEN[0],O);ph(O,64);}
  else if(!strcmp(op,"H512S")){NEED(2)HX(1);memset(ST,0,sizeof ST);sha512_init(ST);feed(ST,sha512_update,B(1),LEN[1],t[0]);sha512_final(ST,O);ph(O,64);}
  else if(!strcmp(op,"HMAC")){NEED(2)HX(0);HX(1);hmac_sha256(O,B(0),LEN[0],B(1),LEN[1]);ph(O,32);}
  else if(!strcmp(op,"HKDFX")){NEED(2)HX(0);HX(1);hkdf_sha256_extract(O,B(0),LEN[0],B(1),LEN[1]);ph(O,32);}
  else if(!strcmp(op,"HKDFE")){NEED(3)long L=atol(t[0]);HX(1);HX(2);memset(O,0,L+1);int rc=hkdf_sha256_expand(O,L,B(1),B(2),LEN[2]);printf("%d",rc);sp();ph(O,rc==0?L:0);}
  else if(!strcmp(op,"HKDF")){NEED(4)long L=atol(t[0]);HX(1);HX(2);HX(3);memset(O,0,L+1);int rc=hkdf_sha256(O,L,B(1),LEN[1],B(2),LEN[2],B(3),LEN[3]);printf("%d",rc);sp();ph(O,rc==0?L:0);}
  else if(!strcmp(op,"SK128")){NEED(3)long L=atol(t[0]);HX(2);memset(ST,0,sizeof ST);shake128_init(ST);feed(ST,shake128_absorb,B(2),LEN[2],t[1]);shake128_finalize(ST);
   for(long o=0;o<L;o+=168){shake128_squeezeblock(ST,O+o);}
   ph(O,L);}
  else if(!strcmp(op,"SK256")){NEED(2)long L=atol(t[0]);HX(1);shake256(O,L,B(1),LEN[1]);ph(O,L);}
  else if(!strcmp(op,"SK256S")){NEED(4)long L=atol(t[0]);HX(3);memset(ST,0,sizeof ST);shake256_init(ST);feed(ST,shake256_absorb,B(3),LEN[3],t[1]);shake256_finalize(ST);
   static long c[4096];long n=chunks(t[2],L,c,4096),o=0;for(long i=0;i<n&&o<L;i++){long l=c[i];if(l>L-o)l=L-o;shake256_squeeze(ST,O+o,l);o+=l;}if(o<L)shake256_squeeze(ST,O+o,L-o);ph(O,L);}
  else if(!strcmp(op,"S3_256")){NEED(1)HX(0);mlkem_sha3_256(O,B(0),LEN[0]);ph(O,32);}
  else if(!strcmp(op,"S3_512")){NEED(1)HX(0);mlkem_sha3_512(O,B(0),LEN[0]);ph(O,64);}
  else if(!strcmp(op,"S3_512_2")){NEED(2)HX(0);HX(1);mlkem_sha3_512_2(O,B(0),LEN[0],B(1),LEN[1]);ph(O,64);}
  else if(!strcmp(op,"MSK128")){NEED(2)long L=atol(t[0]);HX(1);mlkem_shake128(O,L,B(1),LEN[1]);ph(O,L);}
  else if(!strcmp(op,"MSK256")){NEED(2)long L=atol(t[0]);HX(1);mlkem_shake256(O,L,B(1),LEN[1]);ph(O,L);}
  else if(!strcmp(op,"MSK256_2")){NEED(3)long L=atol(t[0]);HX(1);HX(2);mlkem_shake256_2(O,L,B(1),LEN[1],B(2),LEN[2]);ph(O,L);}
  else if(!strcmp(op,"X")){NEED(2)HX(0);HX(1);if(LEN[0]!=32||LEN[1]!=32){puts("ERR len");fflush(stdout);continue;}x25519(O,B(0),B(1));ph(O,32);}
  else if(!strcmp(op,"XI")){NEED(1)long n=atol(t[0]);u8 k[32]={9},u[32]={9},o[32];for(long i=0;i<n;i++){x25519(o,k,u);memcpy(u,k,32);memcpy(k,o,32);}ph(k,32);}
  else if(!strcmp(op,"EPK")){NEED(1)HX(0);ed25519_publickey(B(0),O);ph(O,32);}
  else if(!strcmp(op,"ESIG")){NEED(2)HX(0);HX(1);u8 pk[32];ed25519_publickey(B(0),pk);memset(O,0,64);int rc=ed25519_sign(O,B(1),LEN[1],B(0),pk);
   printf("%d",rc);sp();ph(pk,32);sp();ph(O,64);sp();printf("%d",ed25519_verify(O,B(1),LEN[1],pk));}
  else if(!strcmp(op,"ESIGX")){NEED(3)HX(0);HX(1);HX(2);memset(O,0xa5,64);int rc=ed25519_sign(O,B(2),LEN[2],B(0),B(1));u8 s[64];memset(s,0xa5,64);
   printf("%d %d",rc,!memcmp(O,s,64));}
  else if(!strcmp(op,"EV")){NEED(3)HX(0);HX(1);HX(2);if(LEN[0]!=64||LEN[1]!=32){puts("ERR len");fflush(stdout);continue;}printf("%d",ed25519_verify(B(0),B(2),LEN[2],B(1)));}
  else if(!strcmp(op,"GE")||!strcmp(op,"GE0")){int aad=op[2]!='0';NEED(aad?4:3)HX(0);HX(1);HX(2);if(aad)HX(3);if(LEN[0]!=32||LEN[1]!=12){puts("ERR len");fflush(stdout);continue;}
   u8 tag[16];int rc=aad?aes256_gcm_encrypt_aad(O,tag,B(0),B(1),B(2),LEN[2],B(3),LEN[3]):aes256_gcm_encrypt(O,tag,B(0),B(1),B(2),LEN[2]);
   printf("%d",rc);sp();ph(O,LEN[2]);sp();ph(tag,16);}
  else if(!strcmp(op,"GD")||!strcmp(op,"GD0")){int aad=op[2]!='0';NEED(aad?5:4)HX(0);HX(1);HX(2);if(aad){HX(3);HX(4);}else HX(3);
   const u8*tag=aad?B(4):B(3);if(LEN[0]!=32||LEN[1]!=12||LEN[aad?4:3]!=16){puts("ERR len");fflush(stdout);continue;}
   memset(O,0xa5,LEN[2]+16);int rc=aad?aes256_gcm_decrypt_aad(O,B(0),B(1),B(2),LEN[2],B(3),LEN[3],tag):aes256_gcm_decrypt(O,B(0),B(1),B(2),LEN[2],tag);
   int untouched=1;for(long i=0;i<LEN[2]+16;i++)if(O[i]!=0xa5){untouched=0;break;}
   if(rc==0){printf("0 ");ph(O,LEN[2]);}else printf("%d %d",rc,untouched);}
  else if(!strcmp(op,"DKG")){NEED(1)HX(0);crypto_sign_keypair(O,O2,B(0));ph(O,2592);sp();ph(O2,4896);}
  else if(!strcmp(op,"DS")||!strcmp(op,"DV")){ /* DS lane sk rnd a0 [a1]  |  DV lane pk sig a0 [a1]; lanes S I C U H P as in panel/src/kat.rs */
   NEED(4)HX(1);HX(2);HX(3);if(nt>4)HX(4);else LEN[4]=0;char ln=t[0][0];int two=(ln=='C'||ln=='H'||ln=='P');if(two&&nt<5){puts("ERR args");fflush(stdout);continue;}
   if(op[1]=='S'){u8*s=O,*k=B(1),*rn=B(2);memset(s,0,4627);int rc;
    switch(ln){case 'S':rc=crypto_sign(s,B(3),LEN[3],k,rn);break;case 'I':rc=mldsa87_sign_internal(s,B(3),LEN[3],k,rn);break;
     case 'U':rc=LEN[3]==64?mldsa87_sign_mu(s,B(3),k,rn):-9;break;case 'C':rc=mldsa87_sign_ctx(s,B(4),LEN[4],B(3),LEN[3],k,rn);break;
     case 'H':rc=mldsa87_hash_sign_sha512(s,B(4),LEN[4],B(3),LEN[3],k,rn);break;case 'P':rc=mldsa87_prehash_sign(s,B(4),LEN[4],B(3),LEN[3],k,rn);break;default:rc=-99;}
    printf("%d",rc);sp();ph(s,rc==0?4627:0);}
   else{const u8*s=B(2),*k=B(1);long sl=LEN[2];int rc;
    switch(ln){case 'S':rc=crypto_verify(s,sl,B(3),LEN[3],k);break;case 'I':rc=mldsa87_verify_internal(s,sl,B(3),LEN[3],k);break;
     case 'U':rc=LEN[3]==64?mldsa87_verify_mu(s,sl,B(3),k):-9;break;case 'C':rc=mldsa87_verify_ctx(s,sl,B(4),LEN[4],B(3),LEN[3],k);break;
     case 'H':rc=mldsa87_hash_verify_sha512(s,sl,B(4),LEN[4],B(3),LEN[3],k);break;case 'P':rc=mldsa87_prehash_verify(s,sl,B(4),LEN[4],B(3),LEN[3],k);break;default:rc=-99;}
    printf("%d",rc);}}
  else if(!strncmp(op,"K",1)&&strlen(op)==2){ /* KG k coins | KE k ek m | KD k ct dk | KP k ek | KS k dk ; k<0 selects the jade_* alias */
   NEED(2)int i=kemidx(t[0]);if(i<0){puts("ERR k");fflush(stdout);continue;}const Kem*K=&KEMS[i];int64_t rc;
   switch(op[1]){
    case 'G':HX(1);if(LEN[1]!=64)goto badlen;memset(O,0,K->ek);memset(O2,0,K->dk);rc=K->kg(O,O2,B(1));printf("%lld ",(long long)rc);ph(O,K->ek);sp();ph(O2,K->dk);break;
    case 'E':NEED(3)HX(1);HX(2);if(LEN[1]!=K->ek||LEN[2]!=32)goto badlen;memset(O,0,K->ct);memset(O2,0,32);rc=K->en(O,O2,B(1),B(2));printf("%lld ",(long long)rc);ph(O,K->ct);sp();ph(O2,32);break;
    case 'D':NEED(3)HX(1);HX(2);if(LEN[1]!=K->ct||LEN[2]!=K->dk)goto badlen;memset(O2,0,32);rc=K->de(O2,B(1),B(2));printf("%lld ",(long long)rc);ph(O2,32);break;
    case 'P':HX(1);if(LEN[1]!=K->ek)goto badlen;printf("%lld",(long long)K->cp(B(1)));break;
    case 'S':HX(1);if(LEN[1]!=K->dk)goto badlen;printf("%lld",(long long)K->cs(B(1)));break;
    default:fputs("ERR op",stdout);}
   goto done;
   badlen:fputs("ERR len",stdout);
   done:;}
  else fputs("ERR op",stdout);
  putchar('\n');fflush(stdout);}
 free(line);return 0;}
#undef B
#undef HX
#undef NEED
int main(int c,char**a){long n,m,k,q;
 if(c==2&&!strcmp(a[1],"batch"))return batch_main();
 if(c==5&&!strcmp(a[1],"dsa")){uint8_t*xi=rd(a[2],&n),*rnd=rd(a[3],&k),*msg=rd(a[4],&m);static uint8_t pk[2592],sk[4896],sig[4627];
  crypto_sign_keypair(pk,sk,xi);int r=crypto_sign(sig,msg,(uint32_t)m,sk,rnd);px(pk,2592);px(sig,4627);
  printf("%d %d %d %d\n",r,crypto_verify(sig,4627,msg,(uint32_t)m,pk),crypto_verify(sig,0,msg,(uint32_t)m,pk),crypto_verify(sig,4626,msg,(uint32_t)m,pk)); if(m){msg[m-1]^=1;printf("%d\n",crypto_verify(sig,4627,msg,(uint32_t)m,pk));}else printf("-1\n");return 0;}
 /* dsax xi rnd msg ctx mu oidph : every FIPS 204 entry point on one key (see tests/test_mldsa.py) */
 if(c==8&&!strcmp(a[1],"dsax")){long cl,ul,pl;u8*xi=rd(a[2],&n),*rnd=rd(a[3],&k),*msg=rd(a[4],&m),*ctx=rd(a[5],&cl),*mu=rd(a[6],&ul),*oph=rd(a[7],&pl);
  static u8 pk[2592],sk[4896],sc[4627],si[4627],sh[4627],su[4627],sp[4627],sl[4627],sg[4627],z[4627],big[256];u8 ctx2[256];
  crypto_sign_keypair(pk,sk,xi);px(pk,2592);px(sk,4896);
  int rc=mldsa87_sign_ctx(sc,msg,m,ctx,cl,sk,rnd),ri=mldsa87_sign_internal(si,msg,m,sk,rnd),rh=mldsa87_hash_sign_sha512(sh,msg,m,ctx,cl,sk,rnd);
  int ru=ul==64?mldsa87_sign_mu(su,mu,sk,rnd):-9,rp=mldsa87_prehash_sign(sp,oph,pl,ctx,cl,sk,rnd);
  printf("%d ",rc);px(sc,4627);printf("%d ",ri);px(si,4627);printf("%d ",rh);px(sh,4627);printf("%d ",ru);px(su,4627);printf("%d ",rp);px(sp,4627);
  memcpy(ctx2,ctx,cl>255?255:cl); long cl2=cl; if(cl>0&&cl<=255)ctx2[0]^=1; else if(cl==0){ctx2[0]=0;cl2=1;}
  /* legacy crypto_sign called with garbage in the upper 32 bits of mlen: the UAGL side masks to 32 bits */
  typedef int32_t(*legacy_sign_u64)(u8*,const u8*,u64,const u8*,const u8*);
  volatile uintptr_t fa=(uintptr_t)crypto_sign;
  int rl=((legacy_sign_u64)fa)(sl,msg,(u64)m|0xdead00000000ull,sk,rnd);
  int rg=crypto_sign(sg,msg,(uint32_t)m,sk,rnd);
  printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
   mldsa87_verify_ctx(sc,4627,msg,m,ctx,cl,pk),                 /* a accept */
   mldsa87_verify_ctx(sc,4627,msg,m,ctx2,cl2,pk),               /* b wrong ctx */
   mldsa87_verify_internal(si,4627,msg,m,pk),                   /* c accept */
   mldsa87_hash_verify_sha512(sh,4627,msg,m,ctx,cl,pk),         /* d accept */
   ul==64?mldsa87_verify_mu(su,4627,mu,pk):-9,                  /* e accept */
   mldsa87_verify_ctx(sh,4627,msg,m,ctx,cl,pk),                 /* f HashML sig under pure verify */
   mldsa87_hash_verify_sha512(sc,4627,msg,m,ctx,cl,pk),         /* g pure sig under HashML verify */
   mldsa87_verify_internal(sc,4627,msg,m,pk),                   /* h pure sig under internal verify with M'=msg */
   mldsa87_verify_ctx(sc,4626,msg,m,ctx,cl,pk),                 /* i siglen 4626 */
   mldsa87_verify_ctx(sc,4627,msg,m,big,256,pk),                /* j |ctx| = 256 */
   mldsa87_sign_ctx(z,msg,m,big,256,sk,rnd),                    /* k |ctx| = 256 */
   mldsa87_sign_ctx(z,msg,1ull<<32,ctx,0,sk,rnd),               /* l mlen = 2^32 */
   mldsa87_sign_internal(z,msg,1ull<<32,sk,rnd),                /* m mplen = 2^32 */
   mldsa87_verify_ctx(sc,4627,msg,m,ctx,1ull<<63,pk),           /* n ctxlen = 2^63 (signed-compare hazard) */
   mldsa87_hash_sign_sha512(z,msg,m,big,256,sk,rnd),            /* o HashML |ctx| = 256 */
   (int)!memcmp(z,(u8[4627]){0},4627),                          /* p rejected signs left sig untouched */
   (int)(rl==0&&rg==0&&!memcmp(sl,sg,4627)),                    /* q legacy upper-bit masking */
   mldsa87_prehash_verify(sh,4627,oph,pl,ctx,cl,pk),            /* r caller-digest verify of UAGL-SHA-512 sig */
   mldsa87_verify_mu(sc,4627,mu,pk));                           /* s pure sig under external-mu verify */
  return 0;}
 if(c==5&&!strcmp(a[1],"edv")){uint8_t*s=rd(a[2],&n),*p=rd(a[3],&k),*msg=rd(a[4],&m);printf("%d\n",ed25519_verify(s,msg,(uint32_t)m,p));return 0;}
 if(c==3&&!strcmp(a[1],"edsm")){uint8_t*sk=rd(a[2],&n);uint8_t pk[32],sig[64];const uint8_t msg[3]={'a','b','c'};ed25519_publickey(sk,pk);
  int ok=ed25519_sign(sig,msg,3,sk,pk);pk[0]^=1;int bad=ed25519_sign(sig,msg,3,sk,pk);printf("%d %d\n",ok,bad);return 0;}
 (void)q;fprintf(stderr,"usage\n");return 2;}
