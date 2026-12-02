/* Hosted test harness: file-in/file-out driver for the UAGL SEAL module. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
void seal_keygen_sender(uint8_t*snd,const uint8_t*coins);
void seal_keygen_recipient(uint8_t*rcp,const uint8_t*coins);
void seal_sender_pub(uint8_t*pub,const uint8_t*snd);
void seal_recipient_pub(uint8_t*pub,const uint8_t*rcp);
int32_t seal_v1(uint8_t*out,const uint8_t*pt,uint64_t ptlen,const uint8_t*snd,const uint8_t*rcp_pub,const uint8_t*coins);
int32_t open_v1(uint8_t*pt,const uint8_t*w,uint64_t inlen,const uint8_t*rcp,const uint8_t*snd_pub);
static uint8_t*rd(const char*f,long*n){FILE*h=fopen(f,"rb");if(!h){perror(f);exit(2);}fseek(h,0,SEEK_END);*n=ftell(h);rewind(h);uint8_t*b=malloc(*n+1);if(fread(b,1,*n,h)!=(size_t)*n)exit(2);fclose(h);return b;}
static void wr(const char*f,const uint8_t*b,long n){FILE*h=fopen(f,"wb");fwrite(b,1,n,h);fclose(h);}
int main(int c,char**a){long n,m,k,q;
 if(c==4&&!strcmp(a[1],"ks")){uint8_t*co=rd(a[2],&n);static uint8_t s[7552],p[2624];seal_keygen_sender(s,co);seal_sender_pub(p,s);wr(a[3],s,7552);char f[512];snprintf(f,512,"%s.pub",a[3]);wr(f,p,2624);return 0;}
 if(c==4&&!strcmp(a[1],"kr")){uint8_t*co=rd(a[2],&n);static uint8_t s[3232],p[1600];seal_keygen_recipient(s,co);seal_recipient_pub(p,s);wr(a[3],s,3232);char f[512];snprintf(f,512,"%s.pub",a[3]);wr(f,p,1600);return 0;}
 if(c==7&&!strcmp(a[1],"seal")){uint8_t*s=rd(a[2],&n),*r=rd(a[3],&m),*co=rd(a[4],&k),*pt=rd(a[5],&q);uint8_t*o=malloc(q+6327);int32_t t=seal_v1(o,pt,(uint64_t)q,s,r,co);printf("%d\n",t);if(t>0)wr(a[6],o,t);return t<0;}
 if(c==6&&!strcmp(a[1],"open")){uint8_t*r=rd(a[2],&n),*p=rd(a[3],&m),*w=rd(a[4],&k);uint8_t*o=malloc(k+1);int32_t t=open_v1(o,w,(uint64_t)k,r,p);printf("%d\n",t);if(t>=0)wr(a[5],o,t);return t<0;}
 fprintf(stderr,"usage\n");return 2;}
