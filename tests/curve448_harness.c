/* Batch harness for src/curve448.uagl.  One command per stdin line, hex args ("-" = empty):
     x  SCALAR U            -> x448(out, scalar, u)
     xb SCALAR              -> x448_base
     xi K U N               -> RFC 7748 iteration: N times (k, u) <- (x448(k, u), k); prints k
     pk SK                  -> ed448_publickey
     s  SK MSG CTX          -> "rc sig" from ed448_sign
     sl SK MSG CTXLEN       -> rc of ed448_sign with a zero ctx of CTXLEN bytes (decimal)
     v  SIG MSG CTX PK      -> rc of ed448_verify
     vl SIG MSG CTXLEN PK   -> rc of ed448_verify with a zero ctx of CTXLEN bytes (decimal)
     w  SK MSG              -> ed448_sign, then hex dump of the 16 KiB of stack just below main's frame
                               (where the callee frames lived) for a secret-residue check */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
void x448(uint8_t *out, const uint8_t *scalar, const uint8_t *u);
void x448_base(uint8_t *out, const uint8_t *scalar);
void ed448_publickey(const uint8_t *sk, uint8_t *pk);
int32_t ed448_sign(uint8_t *sig, const uint8_t *m, uint64_t ml, const uint8_t *ctx, uint64_t cl, const uint8_t *sk);
int32_t ed448_verify(const uint8_t *sig, const uint8_t *m, uint64_t ml, const uint8_t *ctx, uint64_t cl, const uint8_t *pk);

static long hx(const char *h, uint8_t *o, long cap) {
  long n = 0; if (!strcmp(h, "-")) return 0;
  for (; h[0] && h[1]; h += 2) { unsigned v; if (n >= cap || sscanf(h, "%2x", &v) != 1) exit(3); o[n++] = (uint8_t)v; }
  return n;
}
static void px(const uint8_t *b, long n) { for (long i = 0; i < n; i++) printf("%02x", b[i]); }
static void need(long got, long want) { if (got != want) { fprintf(stderr, "bad length %ld != %ld\n", got, want); exit(4); } }

__attribute__((noinline)) static void dump_stack(void) {
  volatile uint8_t buf[16384]; static char hexo[2 * 16384 + 2];
  for (int i = 0; i < 16384; i++) sprintf(hexo + 2 * i, "%02x", buf[i]);
  fputs(hexo, stdout);
}
__attribute__((noinline)) static int32_t sign_only(uint8_t *sig, const uint8_t *m, long ml, const uint8_t *sk) {
  return ed448_sign(sig, m, (uint64_t)ml, (const uint8_t *)"", 0, sk);
}

#define MAXM 70000
static char a1[2 * MAXM + 8], a2[2 * MAXM + 8], a3[2 * MAXM + 8], a4[2 * MAXM + 8], cmd[16];
static uint8_t b1[MAXM], b2[MAXM], b3[MAXM], b4[MAXM], zc[4096];

int main(void) {
  uint8_t out[56], k[56], u[56], pk[57], sig[114 + 32];
  while (scanf("%15s", cmd) == 1) {
    if (!strcmp(cmd, "x")) {
      scanf("%s %s", a1, a2); need(hx(a1, b1, MAXM), 56); need(hx(a2, b2, MAXM), 56);
      x448(out, b1, b2); px(out, 56); printf("\n");
    } else if (!strcmp(cmd, "xb")) {
      scanf("%s", a1); need(hx(a1, b1, MAXM), 56); x448_base(out, b1); px(out, 56); printf("\n");
    } else if (!strcmp(cmd, "xi")) {
      long n; scanf("%s %s %ld", a1, a2, &n); need(hx(a1, k, 56), 56); need(hx(a2, u, 56), 56);
      for (long i = 0; i < n; i++) { x448(out, k, u); memcpy(u, k, 56); memcpy(k, out, 56); }
      px(k, 56); printf("\n");
    } else if (!strcmp(cmd, "pk")) {
      scanf("%s", a1); need(hx(a1, b1, MAXM), 57); ed448_publickey(b1, pk); px(pk, 57); printf("\n");
    } else if (!strcmp(cmd, "s")) {
      scanf("%s %s %s", a1, a2, a3); need(hx(a1, b1, MAXM), 57);
      long ml = hx(a2, b2, MAXM), cl = hx(a3, b3, MAXM);
      memset(sig, 0xA5, sizeof sig);
      int r = ed448_sign(sig, b2, (uint64_t)ml, b3, (uint64_t)cl, b1);
      printf("%d ", r); px(sig, 114);
      for (int i = 114; i < (int)sizeof sig; i++) if (sig[i] != 0xA5) printf(" OVERRUN");
      printf("\n");
    } else if (!strcmp(cmd, "sl")) {
      unsigned long cl; scanf("%s %s %lu", a1, a2, &cl); need(hx(a1, b1, MAXM), 57);
      long ml = hx(a2, b2, MAXM);
      printf("%d\n", ed448_sign(sig, b2, (uint64_t)ml, zc, (uint64_t)cl, b1));
    } else if (!strcmp(cmd, "v")) {
      scanf("%s %s %s %s", a1, a2, a3, a4); need(hx(a1, b1, MAXM), 114);
      long ml = hx(a2, b2, MAXM), cl = hx(a3, b3, MAXM); need(hx(a4, b4, MAXM), 57);
      printf("%d\n", ed448_verify(b1, b2, (uint64_t)ml, b3, (uint64_t)cl, b4));
    } else if (!strcmp(cmd, "vl")) {
      unsigned long cl; scanf("%s %s %lu %s", a1, a2, &cl, a4); need(hx(a1, b1, MAXM), 114);
      long ml = hx(a2, b2, MAXM); need(hx(a4, b4, MAXM), 57);
      printf("%d\n", ed448_verify(b1, b2, (uint64_t)ml, zc, (uint64_t)cl, b4));
    } else if (!strcmp(cmd, "w")) {
      scanf("%s %s", a1, a2); need(hx(a1, b1, MAXM), 57); long ml = hx(a2, b2, MAXM);
      int r = sign_only(sig, b2, ml, b1); printf("%d ", r); dump_stack(); printf("\n");
    } else { fprintf(stderr, "unknown command %s\n", cmd); return 2; }
    fflush(stdout);
  }
  return 0;
}
