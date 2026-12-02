/* Hosted harness for direct primitive checks: ML-DSA-87 (keypair, sign, verify) and Ed25519 verify. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
void crypto_sign_keypair(uint8_t*pk,uint8_t*sk,const uint8_t*xi);
int32_t crypto_sign(uint8_t*sig,const uint8_t*m,uint32_t ml,const uint8_t*sk,const uint8_t*rnd);
int32_t crypto_verify(const uint8_t*sig,uint32_t sl,const uint8_t*m,uint32_t ml,const uint8_t*pk);
int ed25519_sign(uint8_t*sig,const uint8_t*m,uint32_t ml,const uint8_t*sk,const uint8_t*pk);
void ed25519_publickey(const uint8_t*sk,uint8_t*pk);
int ed25519_verify(const uint8_t*sig,const uint8_t*m,uint32_t ml,const uint8_t*pk);
/* FIPS 204 interface family (src/primitives.uagl, MLDSA87_FIPS204_API): U64 lengths */
typedef uint8_t u8; typedef uint64_t u64;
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
int main(int c,char**a){long n,m,k,q;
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
