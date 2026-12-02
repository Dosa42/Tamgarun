/* Hosted batch harness for src/kdf512.uagl (HMAC-SHA512, HKDF-SHA512, HMAC_DRBG SHA-512).
   Reads one command per line on stdin, prints one result line per command. Hex "-" = empty.
     H key msg                      -> hmac_sha512 one-shot
     S key msg a b                  -> streaming hmac512_* with the message split at a <= b; then "1" if state wiped
     K olen salt ikm info           -> "ret okmhex"  (on -1: "ret untouched|touched")
     P ent nonce pers op...         -> instantiate, then ops: g:<n>:<addl>  r:<ent>:<addl>; prints "rc" per call and
                                      the hex of each g output
     E                              -> fixed error-path / boundary sequence, prints space-separated codes          */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { uint64_t w[54]; } Hmac512State;               /* 2 x Sha512State (216 B) = 432 B */
typedef struct { uint8_t K[64]; uint8_t V[64]; uint64_t reseed_counter; } HmacDrbg512;
void hmac_sha512(uint8_t*out,const uint8_t*key,uint64_t klen,const uint8_t*msg,uint64_t mlen);
void hmac512_init(Hmac512State*st,const uint8_t*key,uint64_t klen);
void hmac512_update(Hmac512State*st,const uint8_t*d,uint64_t len);
void hmac512_final(Hmac512State*st,uint8_t*out);
int32_t hkdf_sha512(uint8_t*okm,uint64_t olen,const uint8_t*salt,uint64_t slen,const uint8_t*ikm,uint64_t ilen,const uint8_t*info,uint64_t infolen);
int32_t hmac_drbg512_instantiate(HmacDrbg512*st,const uint8_t*e,uint64_t el,const uint8_t*n,uint64_t nl,const uint8_t*p,uint64_t pl);
int32_t hmac_drbg512_reseed(HmacDrbg512*st,const uint8_t*e,uint64_t el,const uint8_t*a,uint64_t al);
int32_t hmac_drbg512_generate(HmacDrbg512*st,uint8_t*out,uint64_t outlen,const uint8_t*a,uint64_t al);
void hmac_drbg512_wipe(HmacDrbg512*st);

static uint8_t *unhex(const char *h, uint64_t *n) {
  if (!strcmp(h, "-")) { *n = 0; return calloc(1, 1); }
  size_t L = strlen(h) / 2; uint8_t *b = malloc(L + 1);
  for (size_t i = 0; i < L; i++) { unsigned v; sscanf(h + 2 * i, "%2x", &v); b[i] = (uint8_t)v; }
  *n = L; return b;
}
static void px(const uint8_t *b, uint64_t n) { if (!n) putchar('-'); for (uint64_t i = 0; i < n; i++) printf("%02x", b[i]); }
static int allzero(const void *p, size_t n) { const uint8_t *b = p; uint8_t a = 0; for (size_t i = 0; i < n; i++) a |= b[i]; return a == 0; }

static void cmd_E(void) {
  static uint8_t ent[64], non[16], out[65537 + 64], salt[1];
  HmacDrbg512 st; int r[24]; int k = 0;
  for (int i = 0; i < 64; i++) ent[i] = (uint8_t)i;
  r[k++] = hmac_drbg512_instantiate(&st, ent, 31, non, 16, 0, 0);          /* -1: entropy < 256 bits */
  r[k++] = hmac_drbg512_instantiate(&st, ent, 32, non, 16, 0, 0);          /*  0 */
  r[k++] = hmac_drbg512_generate(&st, out, 65536, 0, 0);                   /*  0: max request */
  r[k++] = hmac_drbg512_generate(&st, out, 65537, 0, 0);                   /* -1 */
  r[k++] = hmac_drbg512_generate(&st, out, (uint64_t)1 << 63, 0, 0);       /* -1: would be negative if signed */
  r[k++] = hmac_drbg512_generate(&st, out, 0, 0, 0);                       /*  0 */
  r[k++] = hmac_drbg512_reseed(&st, ent, 31, 0, 0);                        /* -1 */
  r[k++] = hmac_drbg512_reseed(&st, ent, 32, 0, 0);                        /*  0 */
  r[k++] = (int)st.reseed_counter;                                         /*  1 */
  st.reseed_counter = (uint64_t)1 << 48;
  r[k++] = hmac_drbg512_generate(&st, out, 64, 0, 0);                      /*  0: counter == 2^48 still allowed */
  r[k++] = st.reseed_counter == ((uint64_t)1 << 48) + 1;                   /*  1 */
  r[k++] = hmac_drbg512_generate(&st, out, 64, 0, 0);                      /* -1: counter > 2^48 */
  r[k++] = st.reseed_counter == ((uint64_t)1 << 48) + 1;                   /*  1: unchanged on refusal */
  st.reseed_counter = (uint64_t)1 << 63;
  r[k++] = hmac_drbg512_generate(&st, out, 64, 0, 0);                      /* -1: huge counter */
  r[k++] = hmac_drbg512_reseed(&st, ent, 48, 0, 0);                        /*  0 */
  r[k++] = hmac_drbg512_generate(&st, out, 64, 0, 0);                      /*  0 */
  hmac_drbg512_wipe(&st);
  r[k++] = allzero(&st, sizeof st);                                        /*  1 */
  r[k++] = hmac_drbg512_generate(&st, out, 64, 0, 0);                      /* -1: uninstantiated */
  r[k++] = hmac_drbg512_reseed(&st, ent, 32, 0, 0);                        /* -1: uninstantiated */
  memset(out, 0xAA, 64);
  r[k++] = hkdf_sha512(out, 16321, salt, 0, ent, 32, 0, 0);                /* -1 */
  r[k++] = hkdf_sha512(out, (uint64_t)1 << 63, salt, 0, ent, 32, 0, 0);   /* -1 */
  r[k++] = out[0] == 0xAA && out[63] == 0xAA;                              /*  1: nothing written */
  r[k++] = hkdf_sha512(out, 0, salt, 0, ent, 32, 0, 0);                    /*  0 */
  r[k++] = out[0] == 0xAA;                                                 /*  1 */
  for (int i = 0; i < k; i++) printf("%d%c", r[i], i + 1 < k ? ' ' : '\n');
}

int main(void) {
  char *line = NULL; size_t cap = 0; ssize_t L;
  while ((L = getline(&line, &cap, stdin)) > 0) {
    if (line[L - 1] == '\n') line[--L] = 0;
    char *tok[64]; int nt = 0;
    for (char *s = strtok(line, " "); s && nt < 64; s = strtok(NULL, " ")) tok[nt++] = s;
    if (!nt) continue;
    uint8_t mac[64];
    if (!strcmp(tok[0], "H") && nt == 3) {
      uint64_t kl, ml; uint8_t *k = unhex(tok[1], &kl), *m = unhex(tok[2], &ml);
      hmac_sha512(mac, k, kl, m, ml); px(mac, 64); putchar('\n'); free(k); free(m);
    } else if (!strcmp(tok[0], "S") && nt == 5) {
      uint64_t kl, ml; uint8_t *k = unhex(tok[1], &kl), *m = unhex(tok[2], &ml);
      uint64_t a = strtoull(tok[3], 0, 10), b = strtoull(tok[4], 0, 10);
      Hmac512State st; hmac512_init(&st, k, kl);
      hmac512_update(&st, m, a); hmac512_update(&st, m + a, b - a); hmac512_update(&st, m + b, ml - b);
      hmac512_final(&st, mac); px(mac, 64); printf(" %d\n", allzero(&st, sizeof st)); free(k); free(m);
    } else if (!strcmp(tok[0], "K") && nt == 5) {
      uint64_t ol = strtoull(tok[1], 0, 10), sl, il, fl;
      uint8_t *s = unhex(tok[2], &sl), *i = unhex(tok[3], &il), *f = unhex(tok[4], &fl);
      uint8_t *o = malloc(ol + 64); memset(o, 0xAA, ol + 64);
      int r = hkdf_sha512(o, ol, s, sl, i, il, f, fl);
      if (r == 0) { int over = 0; for (int j = 0; j < 64; j++) over |= o[ol + j] != 0xAA;
        printf("%d ", over ? 99 : 0); px(o, ol); putchar('\n'); }
      else { int t = 0; for (uint64_t j = 0; j < ol + 64 && j < 70000; j++) t |= o[j] != 0xAA; printf("%d %s\n", r, t ? "touched" : "untouched"); }
      free(o); free(s); free(i); free(f);
    } else if (!strcmp(tok[0], "P") && nt >= 4) {
      uint64_t el, nl, pl; uint8_t *e = unhex(tok[1], &el), *n = unhex(tok[2], &nl), *p = unhex(tok[3], &pl);
      HmacDrbg512 st; printf("%d", hmac_drbg512_instantiate(&st, e, el, n, nl, p, pl));
      for (int t = 4; t < nt; t++) {
        char *op = tok[t]; char *f1 = strchr(op, ':'); char *f2 = strchr(f1 + 1, ':'); *f1 = 0; *f2 = 0;
        if (!strcmp(op, "g")) { uint64_t ol = strtoull(f1 + 1, 0, 10), al; uint8_t *a = unhex(f2 + 1, &al);
          uint8_t *o = malloc(ol + 1); int r = hmac_drbg512_generate(&st, o, ol, a, al);
          printf(" %d:", r); if (r == 0) px(o, ol); free(o); free(a); }
        else { uint64_t rl, al; uint8_t *re = unhex(f1 + 1, &rl), *a = unhex(f2 + 1, &al);
          printf(" %d", hmac_drbg512_reseed(&st, re, rl, a, al)); free(re); free(a); }
      }
      putchar('\n'); free(e); free(n); free(p);
    } else if (!strcmp(tok[0], "E")) {
      cmd_E();
    } else { printf("ERR\n"); }
    fflush(stdout);
  }
  free(line); return 0;
}
