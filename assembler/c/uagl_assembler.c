/*
UAGL ─ uagl_assembler.c

Copyright (c) 2026 Samet Doğan
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
Required Notice: Copyright 2026 Samet Doğan (https://github.com/Dosa42/Tamgarun)
Commercial use needs a separate licence from Samet Doğan.
*/

/* ============================================================================
 * UAGL v3 -> AArch64 Assembler  (C port)
 * ============================================================================
 * Faithful, behavior-preserving translation of aarch64_assembler_braille.py
 * into a single, self-contained C file (no third-party libraries; SHA-256,
 * base64, a minimal JSON codec, and a UTF-8 codec are all implemented below).
 *
 * Mapping table (canonical) -- reproduced from the original module docstring:
 *   ! func ? p1-T1-p2-T2-RETTYPE =={   ->  function prologue (STP, ADRP, etc.)
 *   (see original Python docstring for the full UAGL v3 grammar table; the
 *   exotic Unicode glyphs are preserved verbatim in the token tables below.)
 *
 * Porting notes (read once, applies throughout):
 *   - Python `\w` is treated as ASCII [A-Za-z0-9_]. Real UAGL identifiers
 *     become AArch64 assembler symbols, which are ASCII-only anyway, so this
 *     is a distinction without a difference for any input the target
 *     assembler could ever accept.
 *   - Python `\s` is treated as ASCII whitespace (space, \t, \n, \r, \f, \v).
 *   - Regexes are NOT reimplemented with a C regex engine. POSIX/glibc regex
 *     cannot reproduce Python's non-greedy (`.+?`) backtracking semantics in
 *     general, so every pattern below is instead a small hand-written scanner
 *     that reproduces the exact match/anchor/greedy behavior of the original
 *     compiled pattern. Each is documented with the Python source pattern it
 *     replaces.
 *   - All multi-byte UAGL glyphs are unambiguous, self-synchronizing UTF-8
 *     sequences (verified against the source file byte-for-byte), so the
 *     lexer/codegen operate directly on UTF-8 bytes rather than decoding to
 *     codepoints -- see the design note above `lex_uagl` for why this is
 *     safe. The Braille-container payload text, where Python code explicitly
 *     measures string length in *characters*, is decoded to codepoints.
 * ==========================================================================*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdarg.h>
#include <ctype.h>
#include <math.h>
#include <errno.h>
#include <sys/stat.h>
#include <dirent.h>

/* ---------------------------------------------------------------------------
 * Section 0: fatal error helper (mirrors an uncaught Python exception:
 * print message, non-zero exit). Used only for the handful of call sites
 * where the original has no try/except around a parse that can fail.
 * ------------------------------------------------------------------------ */
static void fatal(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "Traceback (most recent call last):\n");
    fprintf(stderr, "  ");
    vfprintf(stderr, fmt, ap);
    fprintf(stderr, "\n");
    va_end(ap);
    exit(1);
}

/* ---------------------------------------------------------------------------
 * Section 1: dynamic byte buffer (Buf) -- growable, explicit length (safe
 * for embedded NUL bytes), always NUL-terminated as a debugging convenience.
 * ------------------------------------------------------------------------ */
typedef struct {
    char  *data;
    size_t len;
    size_t cap;
} Buf;

static void buf_init(Buf *b) {
    b->cap = 16;
    b->data = (char*)malloc(b->cap);
    b->data[0] = 0;
    b->len = 0;
}
static void buf_free(Buf *b) {
    free(b->data);
    b->data = NULL; b->len = 0; b->cap = 0;
}
static void buf_reserve(Buf *b, size_t need) {
    if (b->cap >= need) return;
    size_t newcap = b->cap ? b->cap : 16;
    while (newcap < need) newcap *= 2;
    b->data = (char*)realloc(b->data, newcap);
    b->cap = newcap;
}
static void buf_append(Buf *b, const char *s, size_t n) {
    buf_reserve(b, b->len + n + 1);
    if (n) memcpy(b->data + b->len, s, n);
    b->len += n;
    b->data[b->len] = 0;
}
static void buf_append_cstr(Buf *b, const char *s) { buf_append(b, s, strlen(s)); }
static void buf_append_char(Buf *b, char c) { buf_append(b, &c, 1); }
static void buf_append_buf(Buf *b, const Buf *other) { buf_append(b, other->data, other->len); }

static void buf_append_vfmt(Buf *b, const char *fmt, va_list ap) {
    va_list ap2;
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    if (n < 0) { va_end(ap2); return; }
    char *tmp = (char*)malloc((size_t)n + 1);
    vsnprintf(tmp, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    buf_append(b, tmp, (size_t)n);
    free(tmp);
}
static void buf_append_fmt(Buf *b, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    buf_append_vfmt(b, fmt, ap);
    va_end(ap);
}
/* Build a new heap C-string via printf formatting (caller frees). */
static char *xsprintf(const char *fmt, ...) {
    va_list ap, ap2;
    va_start(ap, fmt);
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    char *out = (char*)malloc((size_t)n + 1);
    vsnprintf(out, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    return out;
}
static char *xstrdup(const char *s) {
    size_t n = strlen(s);
    char *out = (char*)malloc(n + 1);
    memcpy(out, s, n + 1);
    return out;
}
static char *xstrndup(const char *s, size_t n) {
    char *out = (char*)malloc(n + 1);
    memcpy(out, s, n);
    out[n] = 0;
    return out;
}

/* ---------------------------------------------------------------------------
 * Section 2: StrVec -- growable array of owned, heap-allocated C strings.
 * Used for AArch64Generator.out (the emitted-line list) and various
 * Python-list-of-str return values throughout the original.
 * ------------------------------------------------------------------------ */
typedef struct {
    char **items;
    size_t count;
    size_t cap;
} StrVec;

static void sv_init(StrVec *v) { v->items = NULL; v->count = 0; v->cap = 0; }
static void sv_free(StrVec *v) {
    for (size_t i = 0; i < v->count; i++) free(v->items[i]);
    free(v->items);
    v->items = NULL; v->count = 0; v->cap = 0;
}
static void sv_reserve(StrVec *v, size_t need) {
    if (v->cap >= need) return;
    size_t newcap = v->cap ? v->cap : 16;
    while (newcap < need) newcap *= 2;
    v->items = (char**)realloc(v->items, newcap * sizeof(char*));
    v->cap = newcap;
}
static void sv_push_owned(StrVec *v, char *s) {
    sv_reserve(v, v->count + 1);
    v->items[v->count++] = s;
}
static void sv_push(StrVec *v, const char *s) { sv_push_owned(v, xstrdup(s)); }
static void sv_push_fmt(StrVec *v, const char *fmt, ...) {
    va_list ap; va_start(ap, fmt);
    Buf tmp; buf_init(&tmp);
    buf_append_vfmt(&tmp, fmt, ap);
    va_end(ap);
    sv_push_owned(v, tmp.data); /* transfer ownership of tmp.data */
}
static void sv_set_owned(StrVec *v, size_t idx, char *s) {
    free(v->items[idx]);
    v->items[idx] = s;
}
/* Append every element of `src` (copies) onto `dst`. */
static void sv_extend(StrVec *dst, const StrVec *src) {
    for (size_t i = 0; i < src->count; i++) sv_push(dst, src->items[i]);
}
static char *sv_join(const StrVec *v, const char *sep) {
    Buf b; buf_init(&b);
    size_t seplen = strlen(sep);
    for (size_t i = 0; i < v->count; i++) {
        if (i) buf_append(&b, sep, seplen);
        buf_append_cstr(&b, v->items[i]);
    }
    char *out = b.data; /* transfer ownership; do not buf_free */
    return out;
}


/* ---------------------------------------------------------------------------
 * Section 3: byte-level string helpers (ASCII-whitespace / ASCII-word aware;
 * see the porting note at the top of the file for why this is safe against
 * the multi-byte UAGL glyphs).
 * ------------------------------------------------------------------------ */
static bool is_ascii_space(unsigned char c) {
    return c==' '||c=='\t'||c=='\n'||c=='\r'||c=='\f'||c=='\v';
}
static bool is_word_char(unsigned char c) {
    return (c>='a'&&c<='z')||(c>='A'&&c<='Z')||(c>='0'&&c<='9')||c=='_';
}
static bool is_digit_char(unsigned char c) { return c>='0'&&c<='9'; }

/* Python str.strip(): trims any run of Unicode-whitespace from both ends.
 * We approximate with ASCII whitespace (see file-level porting note).
 * Returns a newly allocated string. */
static char *py_strip(const char *s) {
    size_t n = strlen(s);
    size_t start = 0, end = n;
    while (start < end && is_ascii_space((unsigned char)s[start])) start++;
    while (end > start && is_ascii_space((unsigned char)s[end-1])) end--;
    return xstrndup(s + start, end - start);
}
/* strip only a specific trailing/leading literal byte-run isn't needed; Python's
 * str.rstrip(char) style helpers used in a couple of spots are implemented
 * ad hoc at their call sites. */

/* Python str.strip(chars): strips any characters IN THE GIVEN SET from both
 * ends (not a prefix/suffix string match). */
static char *py_strip_charset(const char *s, const char *charset) {
    size_t n = strlen(s);
    size_t start = 0, end = n;
    while (start < end && strchr(charset, (unsigned char)s[start])) start++;
    while (end > start && strchr(charset, (unsigned char)s[end-1])) end--;
    return xstrndup(s + start, end - start);
}
static bool str_starts_with(const char *s, const char *prefix) {
    size_t lp = strlen(prefix);
    return strncmp(s, prefix, lp) == 0;
}
static bool str_ends_with(const char *s, const char *suffix) {
    size_t ls = strlen(s), lf = strlen(suffix);
    if (lf > ls) return false;
    return memcmp(s + (ls - lf), suffix, lf) == 0;
}
/* First index of `needle` in `s` at or after `from_idx`, or -1. Plain byte
 * substring search -- safe for the multi-byte UAGL glyphs per the porting
 * note (they are self-synchronizing, so a byte-level match is always a
 * genuine character-aligned match). */
static long str_find_from(const char *s, const char *needle, size_t from_idx) {
    size_t ls = strlen(s), ln = strlen(needle);
    if (ln == 0) return (long)from_idx <= (long)ls ? (long)from_idx : -1;
    if (from_idx > ls || ln > ls - from_idx) return -1;
    for (size_t i = from_idx; i + ln <= ls; i++) {
        if (memcmp(s + i, needle, ln) == 0) return (long)i;
    }
    return -1;
}
static long str_find(const char *s, const char *needle) { return str_find_from(s, needle, 0); }
static bool str_contains(const char *s, const char *needle) { return str_find(s, needle) >= 0; }

/* Count of non-overlapping occurrences of a single '\n' byte (used for the
 * `.count('\n')` line-count reported by assemble_file()). */
static long str_count_char(const char *s, char c) {
    long n = 0;
    for (const char *p = s; *p; p++) if (*p == c) n++;
    return n;
}

/* ---------------------------------------------------------------------------
 * Section 4: UTF-8 codec.
 *
 * `utf8_sanitize_replace`: byte-accurate reimplementation of CPython's
 * `bytes.decode('utf-8', errors='replace')` followed by re-encoding to
 * UTF-8 (which is exactly what the caller needs, since our "strings" stay
 * UTF-8 bytes throughout -- see file-level porting note). Verified against
 * the live CPython reference for lone/overlong/surrogate/truncated
 * sequences; see build notes.
 *
 * Algorithm (standard "maximal subpart" substitution): at each byte,
 * determine how many continuation bytes are *required*, and the valid
 * range for the first continuation byte (which is narrower for E0/ED/F0/F4
 * to reject overlong encodings and surrogates). Consume continuation bytes
 * greedily while they validate; the moment one fails validation OR the
 * input ends, emit exactly one U+FFFD covering the lead byte plus whatever
 * continuation bytes *did* validate, and resume scanning at the byte that
 * failed (which is NOT consumed by the error, unless it was end-of-input).
 * ------------------------------------------------------------------------ */
static void utf8_seq_info(unsigned char lead, int *need, unsigned char *lo2, unsigned char *hi2) {
    if (lead >= 0xC2 && lead <= 0xDF) { *need = 1; *lo2 = 0x80; *hi2 = 0xBF; }
    else if (lead == 0xE0)            { *need = 2; *lo2 = 0xA0; *hi2 = 0xBF; }
    else if (lead >= 0xE1 && lead <= 0xEC) { *need = 2; *lo2 = 0x80; *hi2 = 0xBF; }
    else if (lead == 0xED)            { *need = 2; *lo2 = 0x80; *hi2 = 0x9F; }
    else if (lead >= 0xEE && lead <= 0xEF) { *need = 2; *lo2 = 0x80; *hi2 = 0xBF; }
    else if (lead == 0xF0)            { *need = 3; *lo2 = 0x90; *hi2 = 0xBF; }
    else if (lead >= 0xF1 && lead <= 0xF3) { *need = 3; *lo2 = 0x80; *hi2 = 0xBF; }
    else if (lead == 0xF4)            { *need = 3; *lo2 = 0x80; *hi2 = 0x8F; }
    else { *need = -1; *lo2 = 0; *hi2 = 0; } /* invalid lead byte */
}

/* Returns true if `in` was already fully valid UTF-8 (no substitutions were
 * needed); `out` always receives the sanitized (possibly identical) bytes. */
static bool utf8_sanitize_replace(const unsigned char *in, size_t n, Buf *out) {
    bool all_valid = true;
    size_t i = 0;
    buf_init(out);
    while (i < n) {
        unsigned char b0 = in[i];
        if (b0 < 0x80) { buf_append_char(out, (char)b0); i += 1; continue; }
        int need; unsigned char lo2, hi2;
        utf8_seq_info(b0, &need, &lo2, &hi2);
        if (need < 0) {
            buf_append_cstr(out, "\xEF\xBF\xBD"); /* U+FFFD */
            all_valid = false;
            i += 1;
            continue;
        }
        int consumed = 0;
        bool ok = true;
        for (int k = 0; k < need; k++) {
            if (i + 1 + (size_t)k >= n) { ok = false; break; }
            unsigned char cb = in[i + 1 + (size_t)k];
            unsigned char lo = (k == 0) ? lo2 : 0x80;
            unsigned char hi = (k == 0) ? hi2 : 0xBF;
            if (cb < lo || cb > hi) { ok = false; break; }
            consumed++;
        }
        if (ok) {
            buf_append(out, (const char*)(in + i), (size_t)(1 + need));
            i += (size_t)(1 + need);
        } else {
            buf_append_cstr(out, "\xEF\xBF\xBD");
            all_valid = false;
            i += (size_t)(1 + consumed);
        }
    }
    return all_valid;
}

/* Strict validity check (mirrors `.decode('utf-8', errors='strict')` success
 * / failure) without allocating a replacement buffer. */
static bool utf8_is_valid(const unsigned char *in, size_t n) {
    Buf tmp;
    bool ok = utf8_sanitize_replace(in, n, &tmp);
    buf_free(&tmp);
    return ok;
}

/* Decode a KNOWN-valid UTF-8 buffer into an array of Unicode codepoints.
 * Caller frees *out_cps. Used only for the Braille payload text, where the
 * Python original measures/iterates by character, not by byte. */
static void utf8_decode_codepoints(const unsigned char *in, size_t n, int32_t **out_cps, size_t *out_count) {
    size_t cap = n + 1, count = 0;
    int32_t *cps = (int32_t*)malloc(cap * sizeof(int32_t));
    size_t i = 0;
    while (i < n) {
        unsigned char b0 = in[i];
        int32_t cp; int len;
        if (b0 < 0x80) { cp = b0; len = 1; }
        else if ((b0 & 0xE0) == 0xC0) { cp = b0 & 0x1F; len = 2; }
        else if ((b0 & 0xF0) == 0xE0) { cp = b0 & 0x0F; len = 3; }
        else { cp = b0 & 0x07; len = 4; }
        for (int k = 1; k < len; k++) cp = (cp << 6) | (in[i+(size_t)k] & 0x3F);
        cps[count++] = cp;
        i += (size_t)len;
    }
    *out_cps = cps;
    *out_count = count;
}
/* Number of codepoints in a known-valid UTF-8 buffer (Python len(str)). */
static size_t utf8_codepoint_count(const unsigned char *in, size_t n) {
    size_t i = 0, count = 0;
    while (i < n) {
        unsigned char b0 = in[i];
        int len = (b0 < 0x80) ? 1 : ((b0 & 0xE0) == 0xC0) ? 2 : ((b0 & 0xF0) == 0xE0) ? 3 : 4;
        i += (size_t)len;
        count++;
    }
    return count;
}
/* Encode one codepoint as UTF-8, appended to `out`. */
static void utf8_append_codepoint(Buf *out, int32_t cp) {
    unsigned char b[4];
    if (cp < 0x80) { buf_append_char(out, (char)cp); return; }
    else if (cp < 0x800) {
        b[0] = (unsigned char)(0xC0 | (cp >> 6));
        b[1] = (unsigned char)(0x80 | (cp & 0x3F));
        buf_append(out, (char*)b, 2);
    } else if (cp < 0x10000) {
        b[0] = (unsigned char)(0xE0 | (cp >> 12));
        b[1] = (unsigned char)(0x80 | ((cp >> 6) & 0x3F));
        b[2] = (unsigned char)(0x80 | (cp & 0x3F));
        buf_append(out, (char*)b, 3);
    } else {
        b[0] = (unsigned char)(0xF0 | (cp >> 18));
        b[1] = (unsigned char)(0x80 | ((cp >> 12) & 0x3F));
        b[2] = (unsigned char)(0x80 | ((cp >> 6) & 0x3F));
        b[3] = (unsigned char)(0x80 | (cp & 0x3F));
        buf_append(out, (char*)b, 4);
    }
}

/* ---------------------------------------------------------------------------
 * Section 5: base64 (standard alphabet, `=` padding) -- matches Python's
 * `base64.b64encode` / `base64.b64decode(..., validate=True)`.
 * ------------------------------------------------------------------------ */
static const char B64_ALPHABET[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static void base64_encode(const unsigned char *in, size_t n, Buf *out) {
    buf_init(out);
    size_t i = 0;
    for (; i + 3 <= n; i += 3) {
        uint32_t v = ((uint32_t)in[i] << 16) | ((uint32_t)in[i+1] << 8) | in[i+2];
        char chunk[4] = {
            B64_ALPHABET[(v >> 18) & 0x3F], B64_ALPHABET[(v >> 12) & 0x3F],
            B64_ALPHABET[(v >> 6) & 0x3F],  B64_ALPHABET[v & 0x3F]
        };
        buf_append(out, chunk, 4);
    }
    size_t rem = n - i;
    if (rem == 1) {
        uint32_t v = (uint32_t)in[i] << 16;
        char chunk[4] = { B64_ALPHABET[(v >> 18) & 0x3F], B64_ALPHABET[(v >> 12) & 0x3F], '=', '=' };
        buf_append(out, chunk, 4);
    } else if (rem == 2) {
        uint32_t v = ((uint32_t)in[i] << 16) | ((uint32_t)in[i+1] << 8);
        char chunk[4] = { B64_ALPHABET[(v >> 18) & 0x3F], B64_ALPHABET[(v >> 12) & 0x3F],
                           B64_ALPHABET[(v >> 6) & 0x3F], '=' };
        buf_append(out, chunk, 4);
    }
}

static int b64_val(unsigned char c) {
    if (c >= 'A' && c <= 'Z') return c - 'A';
    if (c >= 'a' && c <= 'z') return c - 'a' + 26;
    if (c >= '0' && c <= '9') return c - '0' + 52;
    if (c == '+') return 62;
    if (c == '/') return 63;
    return -1;
}
/* Strict decode matching base64.b64decode(data, validate=True): rejects any
 * character outside the alphabet (validate=True forbids non-alphabet chars,
 * including whitespace, appearing anywhere except the padding '='), requires
 * correct '=' padding, and the input length (excluding trailing padding must
 * make the whole string a multiple of 4). Returns false on any violation. */
static bool base64_decode_strict(const char *in, size_t n, Buf *out) {
    buf_init(out);
    if (n % 4 != 0) return false;
    if (n == 0) return true;
    /* Padding: 0, 1 or 2 '=' allowed, only at the very end. */
    size_t pad = 0;
    if (n >= 1 && in[n-1] == '=') pad++;
    if (n >= 2 && pad == 1 && in[n-2] == '=') pad++;
    for (size_t i = 0; i < n - pad; i++) {
        if (in[i] == '=') return false; /* '=' only allowed in the final pad slot(s) */
        if (b64_val((unsigned char)in[i]) < 0) return false;
    }
    for (size_t i = n - pad; i < n; i++) if (in[i] != '=') return false;
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        int c0 = b64_val((unsigned char)in[i]);
        int c1 = b64_val((unsigned char)in[i+1]);
        bool last_quad = (i + 4 == n);
        int c2 = (last_quad && in[i+2] == '=') ? -2 : b64_val((unsigned char)in[i+2]);
        int c3 = (last_quad && in[i+3] == '=') ? -2 : b64_val((unsigned char)in[i+3]);
        if (c0 < 0 || c1 < 0) return false;
        uint32_t v = ((uint32_t)c0 << 18) | ((uint32_t)c1 << 12);
        if (c2 == -2 && c3 == -2) {
            buf_append_char(out, (char)((v >> 16) & 0xFF));
        } else if (c3 == -2) {
            if (c2 < 0) return false;
            v |= (uint32_t)c2 << 6;
            buf_append_char(out, (char)((v >> 16) & 0xFF));
            buf_append_char(out, (char)((v >> 8) & 0xFF));
        } else {
            if (c2 < 0 || c3 < 0) return false;
            v |= ((uint32_t)c2 << 6) | (uint32_t)c3;
            buf_append_char(out, (char)((v >> 16) & 0xFF));
            buf_append_char(out, (char)((v >> 8) & 0xFF));
            buf_append_char(out, (char)(v & 0xFF));
        }
    }
    return true;
}

/* ---------------------------------------------------------------------------
 * Section 6: SHA-256 (FIPS 180-4), used for the Braille container's
 * payload_sha256 / source_sha256 fields.
 * ------------------------------------------------------------------------ */
typedef struct {
    uint32_t h[8];
    uint64_t total_len;
    unsigned char buf[64];
    size_t buf_len;
} Sha256Ctx;

static const uint32_t SHA256_K[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
static uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void sha256_init(Sha256Ctx *ctx) {
    static const uint32_t iv[8] = {
        0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
        0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19
    };
    memcpy(ctx->h, iv, sizeof(iv));
    ctx->total_len = 0;
    ctx->buf_len = 0;
}
static void sha256_process_block(Sha256Ctx *ctx, const unsigned char block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[i*4] << 24) | ((uint32_t)block[i*4+1] << 16) |
               ((uint32_t)block[i*4+2] << 8) | (uint32_t)block[i*4+3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15],7) ^ rotr32(w[i-15],18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2],17) ^ rotr32(w[i-2],19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=ctx->h[0],b=ctx->h[1],c=ctx->h[2],d=ctx->h[3],e=ctx->h[4],f=ctx->h[5],g=ctx->h[6],hh=ctx->h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e,6) ^ rotr32(e,11) ^ rotr32(e,25);
        uint32_t ch = (e & f) ^ (~e & g);
        uint32_t temp1 = hh + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a,2) ^ rotr32(a,13) ^ rotr32(a,22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        hh=g; g=f; f=e; e=d+temp1; d=c; c=b; b=a; a=temp1+temp2;
    }
    ctx->h[0]+=a; ctx->h[1]+=b; ctx->h[2]+=c; ctx->h[3]+=d;
    ctx->h[4]+=e; ctx->h[5]+=f; ctx->h[6]+=g; ctx->h[7]+=hh;
}
static void sha256_update(Sha256Ctx *ctx, const unsigned char *data, size_t len) {
    ctx->total_len += len;
    while (len > 0) {
        size_t take = 64 - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        data += take;
        len -= take;
        if (ctx->buf_len == 64) {
            sha256_process_block(ctx, ctx->buf);
            ctx->buf_len = 0;
        }
    }
}
static void sha256_final(Sha256Ctx *ctx, unsigned char out[32]) {
    uint64_t bitlen = ctx->total_len * 8;   /* message length in BITS, pre-padding */
    unsigned char one = 0x80;
    sha256_update(ctx, &one, 1);
    unsigned char zero = 0;
    while (ctx->buf_len != 56) sha256_update(ctx, &zero, 1);
    unsigned char lenbytes[8];
    for (int i = 0; i < 8; i++) lenbytes[i] = (unsigned char)(bitlen >> (56 - 8*i));
    sha256_update(ctx, lenbytes, 8);   /* total_len bookkeeping no longer matters: ctx is done */
    for (int i = 0; i < 8; i++) {
        out[i*4] = (unsigned char)(ctx->h[i] >> 24);
        out[i*4+1] = (unsigned char)(ctx->h[i] >> 16);
        out[i*4+2] = (unsigned char)(ctx->h[i] >> 8);
        out[i*4+3] = (unsigned char)(ctx->h[i]);
    }
}
static void sha256_hex(const unsigned char *data, size_t len, char out_hex[65]) {
    Sha256Ctx ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, data, len);
    unsigned char digest[32];
    sha256_final(&ctx, digest);
    static const char *hexd = "0123456789abcdef";
    for (int i = 0; i < 32; i++) {
        out_hex[i*2] = hexd[digest[i] >> 4];
        out_hex[i*2+1] = hexd[digest[i] & 0xF];
    }
    out_hex[64] = 0;
}

/* ---------------------------------------------------------------------------
 * Section 7: Python int(x, base=0) equivalent.
 *
 * Grammar verified empirically against CPython (see build notes):
 *   - optional surrounding ASCII whitespace, optional leading '+'/'-'
 *   - "0x"/"0X" + >=1 hex digit (with single non-leading/trailing/doubled
 *     underscores allowed as digit separators), OR
 *   - "0b"/"0B" + >=1 binary digit (same underscore rule), OR
 *   - "0o"/"0O" + >=1 octal digit (same underscore rule), OR
 *   - decimal: either all-zero digit(s) ("0", "00", "000", ...), or a
 *     non-zero first digit followed by any digits -- "007"/"0010" are
 *     INVALID (matches: int("007", 0) raises ValueError).
 * Returns true on success (value in *out); false means the original Python
 * call would have raised ValueError.
 * We use int64_t; values are always small counts/immediates/addresses in
 * this program's real usage, but see `emit_load_value` case 1 for what
 * happens to genuinely out-of-range literals (mirrors Python's arbitrary
 * precision only up to 64 bits -- documented limitation).
 * ------------------------------------------------------------------------ */
/* allow_leading_underscore: true for hex/octal/binary bodies, where PEP 515
 * permits exactly one underscore directly after the base prefix (verified:
 * int("0x_1A",0)==26 but int("0x__1A",0) and int("_5",0) both raise). */
static bool digits_ok_with_underscores2(const char *s, size_t n, bool (*isdig)(char), bool allow_leading_underscore) {
    if (n == 0) return false;
    size_t start = 0;
    if (s[0] == '_') {
        if (!allow_leading_underscore) return false;
        if (n < 2 || s[1] == '_' || !isdig(s[1])) return false;
        start = 1; /* the one leading underscore is consumed; no more are special */
    }
    if (s[n-1] == '_') return false;
    bool prev_underscore = false;
    bool any_digit = false;
    for (size_t i = start; i < n; i++) {
        if (s[i] == '_') {
            if (prev_underscore) return false;
            prev_underscore = true;
        } else if (isdig(s[i])) {
            prev_underscore = false;
            any_digit = true;
        } else return false;
    }
    return any_digit;
}
static bool digits_ok_with_underscores(const char *s, size_t n, bool (*isdig)(char)) {
    return digits_ok_with_underscores2(s, n, isdig, false);
}
static bool isdig_hex(char c) { return isdigit((unsigned char)c) || (c>='a'&&c<='f') || (c>='A'&&c<='F'); }
static bool isdig_bin(char c) { return c=='0' || c=='1'; }
static bool isdig_oct(char c) { return c>='0' && c<='7'; }
static bool isdig_dec(char c) { return isdigit((unsigned char)c); }

static bool py_int_parse_base0(const char *raw, int64_t *out) {
    char *s = py_strip(raw);
    size_t n = strlen(s);
    size_t i = 0;
    bool neg = false;
    if (i < n && (s[i] == '+' || s[i] == '-')) { neg = (s[i] == '-'); i++; }
    if (i >= n) { free(s); return false; }
    const char *body = s + i;
    size_t blen = n - i;
    int base = 10;
    if (blen >= 2 && body[0] == '0' && (body[1] == 'x' || body[1] == 'X')) {
        base = 16; body += 2; blen -= 2;
        if (!digits_ok_with_underscores2(body, blen, isdig_hex, true)) { free(s); return false; }
    } else if (blen >= 2 && body[0] == '0' && (body[1] == 'b' || body[1] == 'B')) {
        base = 2; body += 2; blen -= 2;
        if (!digits_ok_with_underscores2(body, blen, isdig_bin, true)) { free(s); return false; }
    } else if (blen >= 2 && body[0] == '0' && (body[1] == 'o' || body[1] == 'O')) {
        base = 8; body += 2; blen -= 2;
        if (!digits_ok_with_underscores2(body, blen, isdig_oct, true)) { free(s); return false; }
    } else {
        if (!digits_ok_with_underscores(body, blen, isdig_dec)) { free(s); return false; }
        /* decimal leading-zero rule: all-zero, or first digit nonzero */
        if (body[0] == '0') {
            for (size_t k = 0; k < blen; k++) {
                if (body[k] != '0' && body[k] != '_') { free(s); return false; }
            }
        }
        base = 10;
    }
    /* Accumulate, ignoring underscores (already validated as well-placed).
     * Uses uint64_t so any pathological >64-bit literal wraps with fully
     * defined modular semantics rather than signed-overflow UB; see build
     * notes on why only the low 64 bits can ever reach the emitted
     * assembly regardless (AArch64 registers are 64 bits). */
    uint64_t val = 0;
    for (size_t k = 0; k < blen; k++) {
        char c = body[k];
        if (c == '_') continue;
        int d;
        if (c >= '0' && c <= '9') d = c - '0';
        else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
        else d = c - 'A' + 10;
        val = val * (uint64_t)base + (uint64_t)d;
    }
    /* Negate as bits: -INT64_MIN must never overflow signed C arithmetic. */
    *out = (int64_t)(neg ? (uint64_t)0 - val : val);
    free(s);
    return true;
}

/* ---------------------------------------------------------------------------
 * Section 8: minimal JSON value model + parser + canonical serializer.
 *
 * Only needed for the Braille container's single metadata line, but the
 * container bytes are potentially adversarial, so this has to tolerate (and
 * correctly re-serialize) arbitrary JSON shapes -- see decode_uaglbr_bytes,
 * which re-serializes the *whole* parsed object for a canonical-form check
 * before it has verified individual field types. Mirrors Python's `json`
 * module for: null/bool/object/array/string (with \uXXXX + surrogate pairs)
 * /number (int vs float distinguished by presence of '.'/'e'/'E', matching
 * json.loads; integers keep full precision as a decimal digit string since
 * they can be arbitrarily large in a hostile container).
 * ------------------------------------------------------------------------ */
typedef enum { JV_NULL, JV_BOOL, JV_INT, JV_FLOAT, JV_STRING, JV_ARRAY, JV_OBJECT, JV_INVALID } JsonKind;

typedef struct JsonValue JsonValue;
typedef struct { char *key; JsonValue *val; } JsonMember;

struct JsonValue {
    JsonKind kind;
    bool b;                 /* JV_BOOL */
    bool int_neg;           /* JV_INT: sign */
    char *int_digits;       /* JV_INT: unsigned decimal digits, no leading zeros (except "0") */
    double f;               /* JV_FLOAT */
    char *str;               /* JV_STRING: decoded UTF-8 bytes (NUL-safe: see str_len) */
    size_t str_len;
    JsonValue **arr; size_t arr_len;         /* JV_ARRAY */
    JsonMember *obj; size_t obj_len;         /* JV_OBJECT (parse order; duplicate keys: last wins on lookup) */
};

static JsonValue *jv_new(JsonKind k) {
    JsonValue *v = (JsonValue*)calloc(1, sizeof(JsonValue));
    v->kind = k;
    return v;
}
static void jv_free(JsonValue *v) {
    if (!v) return;
    if (v->kind == JV_INT) free(v->int_digits);
    if (v->kind == JV_STRING) free(v->str);
    if (v->kind == JV_ARRAY) {
        for (size_t i = 0; i < v->arr_len; i++) jv_free(v->arr[i]);
        free(v->arr);
    }
    if (v->kind == JV_OBJECT) {
        for (size_t i = 0; i < v->obj_len; i++) { free(v->obj[i].key); jv_free(v->obj[i].val); }
        free(v->obj);
    }
    free(v);
}
/* Lookup by key; last-write-wins for duplicate keys (matches dict(pairs)). */
static JsonValue *jv_obj_get(const JsonValue *obj, const char *key) {
    JsonValue *found = NULL;
    for (size_t i = 0; i < obj->obj_len; i++) if (strcmp(obj->obj[i].key, key) == 0) found = obj->obj[i].val;
    return found;
}

typedef struct { const char *s; size_t n; size_t i; bool error; } JsonParser;

static void jp_skip_ws(JsonParser *p) {
    while (p->i < p->n && (p->s[p->i]==' '||p->s[p->i]=='\t'||p->s[p->i]=='\n'||p->s[p->i]=='\r')) p->i++;
}
static JsonValue *jp_parse_value(JsonParser *p);

static bool jp_literal(JsonParser *p, const char *lit) {
    size_t l = strlen(lit);
    if (p->i + l <= p->n && memcmp(p->s + p->i, lit, l) == 0) { p->i += l; return true; }
    return false;
}
static JsonValue *jp_parse_string(JsonParser *p) {
    if (p->i >= p->n || p->s[p->i] != '"') { p->error = true; return NULL; }
    p->i++;
    Buf out; buf_init(&out);
    while (1) {
        if (p->i >= p->n) { p->error = true; buf_free(&out); return NULL; }
        unsigned char c = (unsigned char)p->s[p->i];
        if (c == '"') { p->i++; break; }
        if (c == '\\') {
            p->i++;
            if (p->i >= p->n) { p->error = true; buf_free(&out); return NULL; }
            char e = p->s[p->i];
            switch (e) {
                case '"': buf_append_char(&out, '"'); p->i++; break;
                case '\\': buf_append_char(&out, '\\'); p->i++; break;
                case '/': buf_append_char(&out, '/'); p->i++; break;
                case 'b': buf_append_char(&out, '\b'); p->i++; break;
                case 'f': buf_append_char(&out, '\f'); p->i++; break;
                case 'n': buf_append_char(&out, '\n'); p->i++; break;
                case 'r': buf_append_char(&out, '\r'); p->i++; break;
                case 't': buf_append_char(&out, '\t'); p->i++; break;
                case 'u': {
                    p->i++;
                    if (p->i + 4 > p->n) { p->error = true; buf_free(&out); return NULL; }
                    int32_t cp = 0;
                    for (int k = 0; k < 4; k++) {
                        char h = p->s[p->i + (size_t)k];
                        int d;
                        if (h>='0'&&h<='9') d = h-'0';
                        else if (h>='a'&&h<='f') d = h-'a'+10;
                        else if (h>='A'&&h<='F') d = h-'A'+10;
                        else { p->error = true; buf_free(&out); return NULL; }
                        cp = (cp << 4) | d;
                    }
                    p->i += 4;
                    if (cp >= 0xD800 && cp <= 0xDBFF && p->i + 6 <= p->n &&
                        p->s[p->i] == '\\' && p->s[p->i+1] == 'u') {
                        int32_t lo = 0; bool okpair = true;
                        for (int k = 0; k < 4; k++) {
                            char h = p->s[p->i + 2 + (size_t)k];
                            int d;
                            if (h>='0'&&h<='9') d = h-'0';
                            else if (h>='a'&&h<='f') d = h-'a'+10;
                            else if (h>='A'&&h<='F') d = h-'A'+10;
                            else { okpair = false; break; }
                            lo = (lo << 4) | d;
                        }
                        if (okpair && lo >= 0xDC00 && lo <= 0xDFFF) {
                            cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                            p->i += 6;
                        }
                    }
                    utf8_append_codepoint(&out, cp);
                    break;
                }
                default: p->error = true; buf_free(&out); return NULL;
            }
        } else if (c < 0x20) {
            p->error = true; buf_free(&out); return NULL; /* raw control char: invalid JSON string */
        } else {
            buf_append_char(&out, (char)c);
            p->i++;
        }
    }
    JsonValue *v = jv_new(JV_STRING);
    v->str = out.data; v->str_len = out.len;
    return v;
}
static JsonValue *jp_parse_number(JsonParser *p) {
    size_t start = p->i;
    if (p->i < p->n && p->s[p->i] == '-') p->i++;
    if (p->i >= p->n || !isdigit((unsigned char)p->s[p->i])) { p->error = true; return NULL; }
    if (p->s[p->i] == '0') p->i++;
    else while (p->i < p->n && isdigit((unsigned char)p->s[p->i])) p->i++;
    bool is_float = false;
    if (p->i < p->n && p->s[p->i] == '.') {
        is_float = true; p->i++;
        if (p->i >= p->n || !isdigit((unsigned char)p->s[p->i])) { p->error = true; return NULL; }
        while (p->i < p->n && isdigit((unsigned char)p->s[p->i])) p->i++;
    }
    if (p->i < p->n && (p->s[p->i] == 'e' || p->s[p->i] == 'E')) {
        is_float = true; p->i++;
        if (p->i < p->n && (p->s[p->i]=='+'||p->s[p->i]=='-')) p->i++;
        if (p->i >= p->n || !isdigit((unsigned char)p->s[p->i])) { p->error = true; return NULL; }
        while (p->i < p->n && isdigit((unsigned char)p->s[p->i])) p->i++;
    }
    size_t toklen = p->i - start;
    char *tok = xstrndup(p->s + start, toklen);
    if (is_float) {
        JsonValue *v = jv_new(JV_FLOAT);
        v->f = strtod(tok, NULL);
        free(tok);
        return v;
    } else {
        JsonValue *v = jv_new(JV_INT);
        bool neg = (tok[0] == '-');
        v->int_neg = neg;
        v->int_digits = xstrdup(tok + (neg ? 1 : 0));
        free(tok);
        return v;
    }
}
static JsonValue *jp_parse_array(JsonParser *p) {
    p->i++; /* consume '[' */
    JsonValue *v = jv_new(JV_ARRAY);
    jp_skip_ws(p);
    if (p->i < p->n && p->s[p->i] == ']') { p->i++; return v; }
    while (1) {
        jp_skip_ws(p);
        JsonValue *elem = jp_parse_value(p);
        if (p->error) { jv_free(elem); jv_free(v); return NULL; }
        v->arr = (JsonValue**)realloc(v->arr, (v->arr_len+1)*sizeof(JsonValue*));
        v->arr[v->arr_len++] = elem;
        jp_skip_ws(p);
        if (p->i < p->n && p->s[p->i] == ',') { p->i++; continue; }
        if (p->i < p->n && p->s[p->i] == ']') { p->i++; break; }
        p->error = true; jv_free(v); return NULL;
    }
    return v;
}
static JsonValue *jp_parse_object(JsonParser *p) {
    p->i++; /* consume '{' */
    JsonValue *v = jv_new(JV_OBJECT);
    jp_skip_ws(p);
    if (p->i < p->n && p->s[p->i] == '}') { p->i++; return v; }
    while (1) {
        jp_skip_ws(p);
        JsonValue *keyv = jp_parse_string(p);
        if (p->error) { jv_free(keyv); jv_free(v); return NULL; }
        jp_skip_ws(p);
        if (p->i >= p->n || p->s[p->i] != ':') { p->error = true; jv_free(keyv); jv_free(v); return NULL; }
        p->i++;
        jp_skip_ws(p);
        JsonValue *val = jp_parse_value(p);
        if (p->error) { jv_free(keyv); jv_free(val); jv_free(v); return NULL; }
        v->obj = (JsonMember*)realloc(v->obj, (v->obj_len+1)*sizeof(JsonMember));
        v->obj[v->obj_len].key = xstrndup(keyv->str, keyv->str_len);
        v->obj[v->obj_len].val = val;
        v->obj_len++;
        jv_free(keyv);
        jp_skip_ws(p);
        if (p->i < p->n && p->s[p->i] == ',') { p->i++; continue; }
        if (p->i < p->n && p->s[p->i] == '}') { p->i++; break; }
        p->error = true; jv_free(v); return NULL;
    }
    return v;
}
static JsonValue *jp_parse_value(JsonParser *p) {
    jp_skip_ws(p);
    if (p->i >= p->n) { p->error = true; return NULL; }
    char c = p->s[p->i];
    if (c == '"') return jp_parse_string(p);
    if (c == '{') return jp_parse_object(p);
    if (c == '[') return jp_parse_array(p);
    if (c == 't') { if (jp_literal(p,"true"))  { JsonValue *v=jv_new(JV_BOOL); v->b=true; return v; } p->error=true; return NULL; }
    if (c == 'f') { if (jp_literal(p,"false")) { JsonValue *v=jv_new(JV_BOOL); v->b=false; return v; } p->error=true; return NULL; }
    if (c == 'n') { if (jp_literal(p,"null"))  { return jv_new(JV_NULL); } p->error=true; return NULL; }
    if (c == 'N') { if (jp_literal(p,"NaN"))   { JsonValue *v=jv_new(JV_FLOAT); v->f=NAN; return v; } p->error=true; return NULL; }
    if (c == 'I') { if (jp_literal(p,"Infinity")) { JsonValue *v=jv_new(JV_FLOAT); v->f=INFINITY; return v; } p->error=true; return NULL; }
    if (c == '-' && p->i+1 < p->n && p->s[p->i+1] == 'I') {
        p->i++;
        if (jp_literal(p,"Infinity")) { JsonValue *v=jv_new(JV_FLOAT); v->f=-INFINITY; return v; }
        p->error=true; return NULL;
    }
    if (c == '-' || isdigit((unsigned char)c)) return jp_parse_number(p);
    p->error = true;
    return NULL;
}
/* Parses exactly one JSON value from `s` (n bytes); the whole input must be
 * consumed (matches json.loads, which rejects trailing garbage). Returns
 * NULL on any parse error. */
static JsonValue *json_parse(const char *s, size_t n) {
    JsonParser p = { s, n, 0, false };
    JsonValue *v = jp_parse_value(&p);
    if (p.error) { jv_free(v); return NULL; }
    jp_skip_ws(&p);
    if (p.i != n) { jv_free(v); return NULL; }
    return v;
}

/* ---------------------------------------------------------------------------
 * Section 9: canonical JSON serializer, matching
 * `json.dumps(doc, ensure_ascii=True, sort_keys=True, separators=(",", ":"))`
 * exactly (compact separators, escaped-ASCII strings, keys sorted by byte
 * value -- which matches Python's Unicode codepoint ordering because UTF-8
 * byte order preserves codepoint order for well-formed sequences).
 * ------------------------------------------------------------------------ */
static void json_escape_string_ascii(Buf *out, const char *s, size_t n) {
    buf_append_char(out, '"');
    int32_t *cps; size_t cpn;
    utf8_decode_codepoints((const unsigned char*)s, n, &cps, &cpn);
    for (size_t i = 0; i < cpn; i++) {
        int32_t cp = cps[i];
        if (cp == '"') buf_append_cstr(out, "\\\"");
        else if (cp == '\\') buf_append_cstr(out, "\\\\");
        else if (cp == '\n') buf_append_cstr(out, "\\n");
        else if (cp == '\r') buf_append_cstr(out, "\\r");
        else if (cp == '\t') buf_append_cstr(out, "\\t");
        else if (cp == '\b') buf_append_cstr(out, "\\b");
        else if (cp == '\f') buf_append_cstr(out, "\\f");
        else if (cp < 0x20) buf_append_fmt(out, "\\u%04x", cp);
        else if (cp < 0x7F) buf_append_char(out, (char)cp);
        else if (cp <= 0xFFFF) buf_append_fmt(out, "\\u%04x", cp);
        else {
            int32_t v = cp - 0x10000;
            int32_t hi = 0xD800 + (v >> 10);
            int32_t lo = 0xDC00 + (v & 0x3FF);
            buf_append_fmt(out, "\\u%04x\\u%04x", hi, lo);
        }
    }
    free(cps);
    buf_append_char(out, '"');
}
static void format_double_finite(Buf *out, double d) {
    bool neg = signbit(d);
    double ad = neg ? -d : d;
    char tmp[64];
    for (int p = 0; p <= 16; p++) {
        snprintf(tmp, sizeof(tmp), "%.*e", p, ad);
        double back = strtod(tmp, NULL);
        if (back == ad) break;
    }
    char digits[40]; int ndigits = 0, exp10 = 0;
    {
        const char *p = tmp;
        digits[ndigits++] = *p++;
        if (*p == '.') {
            p++;
            while (*p && *p != 'e' && *p != 'E') digits[ndigits++] = *p++;
        }
        while (*p && *p != 'e' && *p != 'E') p++;
        if (*p == 'e' || *p == 'E') exp10 = atoi(p + 1);
    }
    digits[ndigits] = 0;
    while (ndigits > 1 && digits[ndigits-1] == '0') digits[--ndigits] = 0;
    int decpt = exp10 + 1;

    Buf b; buf_init(&b);
    if (neg) buf_append_char(&b, '-');
    if (decpt > 16 || decpt <= -4) {
        buf_append_char(&b, digits[0]);
        if (ndigits > 1) { buf_append_char(&b, '.'); buf_append(&b, digits+1, (size_t)(ndigits-1)); }
        int e = decpt - 1;
        char ebuf[16];
        snprintf(ebuf, sizeof(ebuf), "e%c%02d", e < 0 ? '-' : '+', e < 0 ? -e : e);
        buf_append_cstr(&b, ebuf);
    } else if (decpt <= 0) {
        buf_append_cstr(&b, "0.");
        for (int i = 0; i < -decpt; i++) buf_append_char(&b, '0');
        buf_append(&b, digits, (size_t)ndigits);
    } else if (decpt >= ndigits) {
        buf_append(&b, digits, (size_t)ndigits);
        for (int i = 0; i < decpt - ndigits; i++) buf_append_char(&b, '0');
        buf_append_cstr(&b, ".0");
    } else {
        buf_append(&b, digits, (size_t)decpt);
        buf_append_char(&b, '.');
        buf_append(&b, digits + decpt, (size_t)(ndigits - decpt));
    }
    buf_append_buf(out, &b);
    buf_free(&b);
}
/* Shortest round-tripping decimal for a double, matching CPython's float
 * repr formatting exactly: find the shortest significant-digit string (via
 * %e at increasing precision until it round-trips), then lay it out fixed
 * or scientific using CPython's own threshold on the decimal-point position
 * (decpt = exponent+1 in "0.digits * 10^decpt" terms): scientific when
 * decpt > 16 or decpt <= -4, fixed otherwise -- verified empirically against
 * CPython across the 1e10/1e16/1e-4/1e-5 boundaries (see build notes). */
static void json_format_double(Buf *out, double d) {
    if (isnan(d)) { buf_append_cstr(out, "NaN"); return; }
    if (isinf(d)) { buf_append_cstr(out, d < 0 ? "-Infinity" : "Infinity"); return; }
    format_double_finite(out, d);
}
/* Python's plain str(float)/f"{float}" formatting -- identical digit layout
 * to json.dumps (verified empirically) but "nan"/"inf"/"-inf" (lowercase)
 * instead of json's "NaN"/"Infinity"/"-Infinity". Writes a NUL-terminated
 * string into `buf` (size `bufsize`). */
static void py_repr_float_g(double d, char *buf, size_t bufsize) {
    Buf b; buf_init(&b);
    if (isnan(d)) buf_append_cstr(&b, "nan");
    else if (isinf(d)) buf_append_cstr(&b, d < 0 ? "-inf" : "inf");
    else format_double_finite(&b, d);
    snprintf(buf, bufsize, "%s", b.data);
    buf_free(&b);
}
static void json_canon_write(Buf *out, const JsonValue *v) {
    switch (v->kind) {
        case JV_NULL: buf_append_cstr(out, "null"); return;
        case JV_BOOL: buf_append_cstr(out, v->b ? "true" : "false"); return;
        case JV_INT:
            if (v->int_neg && !(strlen(v->int_digits)==1 && v->int_digits[0]=='0')) buf_append_char(out, '-');
            buf_append_cstr(out, v->int_digits);
            return;
        case JV_FLOAT: json_format_double(out, v->f); return;
        case JV_STRING: json_escape_string_ascii(out, v->str, v->str_len); return;
        case JV_ARRAY:
            buf_append_char(out, '[');
            for (size_t i = 0; i < v->arr_len; i++) {
                if (i) buf_append_char(out, ',');
                json_canon_write(out, v->arr[i]);
            }
            buf_append_char(out, ']');
            return;
        case JV_OBJECT: {
            /* sort_keys=True: sort by key (strcmp == codepoint order for
             * well-formed UTF-8; duplicate keys already collapsed to
             * last-write-wins semantics at parse time is NOT what Python
             * does for dumps -- json.loads already collapsed dup keys via
             * dict(), so only the surviving unique keys are serialized). */
            size_t *idx = (size_t*)malloc(v->obj_len * sizeof(size_t));
            bool *skip = (bool*)calloc(v->obj_len, sizeof(bool));
            for (size_t i = 0; i < v->obj_len; i++) idx[i] = i;
            /* mark all-but-last occurrence of each key as skipped (dict() semantics) */
            for (size_t i = 0; i < v->obj_len; i++) {
                for (size_t j = i+1; j < v->obj_len; j++) {
                    if (strcmp(v->obj[i].key, v->obj[j].key) == 0) { skip[i] = true; break; }
                }
            }
            /* simple insertion sort by key over the surviving indices (counts are tiny) */
            size_t n2 = 0;
            size_t *live = (size_t*)malloc(v->obj_len * sizeof(size_t));
            for (size_t i = 0; i < v->obj_len; i++) if (!skip[i]) live[n2++] = i;
            for (size_t i = 1; i < n2; i++) {
                size_t key = live[i]; size_t j = i;
                while (j > 0 && strcmp(v->obj[live[j-1]].key, v->obj[key].key) > 0) { live[j] = live[j-1]; j--; }
                live[j] = key;
            }
            buf_append_char(out, '{');
            for (size_t i = 0; i < n2; i++) {
                if (i) buf_append_char(out, ',');
                json_escape_string_ascii(out, v->obj[live[i]].key, strlen(v->obj[live[i]].key));
                buf_append_char(out, ':');
                json_canon_write(out, v->obj[live[i]].val);
            }
            buf_append_char(out, '}');
            free(idx); free(skip); free(live);
            return;
        }
        default: return;
    }
}
static char *json_canonical_dumps(const JsonValue *v) {
    Buf out; buf_init(&out);
    json_canon_write(&out, v);
    return out.data; /* ownership transferred */
}

/* ---------------------------------------------------------------------------
 * Section 10: UAGL Braille container decoder.
 * Mirrors: _UAGLBR_MAGIC / _UAGLBR_FORMAT / _UAGLBR_VERSION / _UAGLBR_SCHEMA,
 * _UAGLBR_LOWER_PATTERNS / _UAGLBR_ENCODE_MAP / _UAGLBR_DECODE_MAP,
 * _uaglbr_canonical_json, _uaglbr_validate_digest, _uaglbr_unpack_bitmap,
 * decode_uaglbr_bytes, _canonical_uagl_source_name, load_uagl_source.
 * ------------------------------------------------------------------------ */
#define UAGLBR_MAGIC "UAGL-BRAILLE-LATIN/1\n"
#define UAGLBR_FORMAT "UAGL-BRAILLE-LATIN"
#define UAGLBR_VERSION 1

/* Fixed 10-key schema (order here is irrelevant; membership/count is what
 * matters, checked as a set). */
static const char *UAGLBR_SCHEMA[] = {
    "bitmap_b64","char_count","encoding","format","payload_sha256",
    "payload_size","source_sha256","source_size","target_count","version"
};
#define UAGLBR_SCHEMA_N 10

/* encode/decode maps: built once at process start exactly mirroring the
 * Python module-level construction (26 letters x 2 cases + 10 digits = 62
 * entries), so the resulting codepoints are derived the same way rather
 * than hand-transcribed (far less error-prone for 62 Unicode entries). */
typedef struct { char source_char; int32_t braille_cp; } UaglbrMapEntry;
static UaglbrMapEntry g_uaglbr_encode[62];
static int g_uaglbr_encode_n = 0;
/* decode: braille codepoint -> source char (built by inverting the above) */
typedef struct { int32_t braille_cp; char source_char; } UaglbrDecodeEntry;
static UaglbrDecodeEntry g_uaglbr_decode[62];
static int g_uaglbr_decode_n = 0;

static void uaglbr_maps_init(void) {
    static const char *lower_letters = "abcdefghijklmnopqrstuvwxyz";
    static const int lower_patterns[26] = {
        0x01,0x03,0x09,0x19,0x11,0x0B,0x1B,0x13,0x0A,0x1A,
        0x05,0x07,0x0D,0x1D,0x15,0x0F,0x1F,0x17,0x0E,0x1E,
        0x25,0x27,0x3A,0x2D,0x3D,0x35
    };
    for (int i = 0; i < 26; i++) {
        char lo = lower_letters[i];
        char hi = (char)(lo - 'a' + 'A');
        g_uaglbr_encode[g_uaglbr_encode_n].source_char = lo;
        g_uaglbr_encode[g_uaglbr_encode_n].braille_cp = 0x2800 + lower_patterns[i];
        g_uaglbr_encode_n++;
        g_uaglbr_encode[g_uaglbr_encode_n].source_char = hi;
        g_uaglbr_encode[g_uaglbr_encode_n].braille_cp = 0x2800 + lower_patterns[i] + 0x40;
        g_uaglbr_encode_n++;
    }
    /* digit -> letter pattern re-used, +0x80 */
    static const char digit_char[10]   = {'1','2','3','4','5','6','7','8','9','0'};
    static const char digit_letter[10] = {'a','b','c','d','e','f','g','h','i','j'};
    for (int i = 0; i < 10; i++) {
        int letter_idx = digit_letter[i] - 'a';
        g_uaglbr_encode[g_uaglbr_encode_n].source_char = digit_char[i];
        g_uaglbr_encode[g_uaglbr_encode_n].braille_cp = 0x2800 + lower_patterns[letter_idx] + 0x80;
        g_uaglbr_encode_n++;
    }
    for (int i = 0; i < g_uaglbr_encode_n; i++) {
        g_uaglbr_decode[i].braille_cp = g_uaglbr_encode[i].braille_cp;
        g_uaglbr_decode[i].source_char = g_uaglbr_encode[i].source_char;
    }
    g_uaglbr_decode_n = g_uaglbr_encode_n;
}
/* decode map lookup: returns 0 (NUL) if not found, else the source char.
 * (Braille map never encodes NUL, so 0 is a safe sentinel.) */
static char uaglbr_decode_lookup(int32_t cp) {
    for (int i = 0; i < g_uaglbr_decode_n; i++) if (g_uaglbr_decode[i].braille_cp == cp) return g_uaglbr_decode[i].source_char;
    return 0;
}

/* Build the canonical-JSON-serialization of {format:JV_OBJECT} for the
 * metadata-canonicalization check. We build a JsonValue object out of the
 * ALREADY-PARSED metadata (whatever shape it has -- may not be well-typed
 * yet, matching _uaglbr_canonical_json(metadata) being called before any
 * per-field type validation in the Python original). */
static char *uaglbr_canonical_json(const JsonValue *metadata) {
    return json_canonical_dumps(metadata);
}

/* Error reporting: every ValueError message in the Python original is
 * reproduced verbatim so a caller integrating this C code gets the same
 * diagnostic text. */
typedef struct {
    bool ok;
    char *error;         /* owned; non-NULL iff !ok */
    Buf  value;          /* owned bytes iff ok */
} UaglResult;
static UaglResult ur_ok(Buf value) { UaglResult r; r.ok = true; r.error = NULL; r.value = value; return r; }
static UaglResult ur_err(const char *msg) {
    UaglResult r; r.ok = false; r.error = xstrdup(msg); r.value.data = NULL; r.value.len = 0; r.value.cap = 0;
    return r;
}

/* _uaglbr_validate_digest: 64 lowercase hex chars. */
static bool uaglbr_validate_digest(const JsonValue *metadata, const char *key, char **err) {
    JsonValue *v = jv_obj_get(metadata, key);
    if (!v || v->kind != JV_STRING || v->str_len != 64) {
        *err = xsprintf("invalid UAGL Braille %s", key); return false;
    }
    for (size_t i = 0; i < 64; i++) {
        char c = v->str[i];
        bool is_hex_lower = (c>='0'&&c<='9') || (c>='a'&&c<='f');
        bool is_hex_upper = (c>='A'&&c<='F');
        if (!is_hex_lower && !is_hex_upper) { *err = xsprintf("invalid UAGL Braille %s", key); return false; }
        if (is_hex_upper) { *err = xsprintf("non-canonical UAGL Braille %s", key); return false; }
    }
    return true;
}

/* _uaglbr_unpack_bitmap: bit i (LSB-first within each byte) => flags[i]. */
static bool uaglbr_unpack_bitmap(const unsigned char *bitmap, size_t bitmap_len, int64_t char_count,
                                  bool **out_flags, char **err) {
    int64_t expected = (char_count + 7) / 8;
    if ((int64_t)bitmap_len != expected) {
        *err = xsprintf("UAGL Braille bitmap length mismatch: expected %lld, got %lld",
                         (long long)expected, (long long)bitmap_len);
        return false;
    }
    if (char_count > 0 && char_count % 8) {
        unsigned used = (unsigned)((1 << (char_count % 8)) - 1);
        unsigned char last = bitmap_len ? (unsigned char)bitmap[bitmap_len - 1] : 0;
        if (last & (~used & 0xFF)) { *err = xstrdup("UAGL Braille bitmap tail bits are non-zero"); return false; }
    }
    bool *flags = (bool*)malloc((size_t)(char_count > 0 ? char_count : 1) * sizeof(bool));
    for (int64_t idx = 0; idx < char_count; idx++) {
        flags[idx] = (bitmap[idx/8] & (1 << (idx % 8))) != 0;
    }
    *out_flags = flags;
    return true;
}

/* decode_uaglbr_bytes: strictly restore canonical UAGL source bytes from one
 * .uaglbr container. Mirrors the Python function control flow and error
 * message text exactly, including the ORDER checks happen in (important:
 * some checks run before others have validated the field types they read). */
static UaglResult decode_uaglbr_bytes(const unsigned char *container, size_t container_len) {
    size_t magic_len = strlen(UAGLBR_MAGIC);
    if (container_len < magic_len || memcmp(container, UAGLBR_MAGIC, magic_len) != 0)
        return ur_err("invalid UAGL Braille container magic");
    const unsigned char *remainder = container + magic_len;
    size_t remainder_len = container_len - magic_len;
    /* split on first '\n' -> metadata_line, payload */
    size_t nl = 0; bool found_nl = false;
    for (; nl < remainder_len; nl++) if (remainder[nl] == '\n') { found_nl = true; break; }
    if (!found_nl) return ur_err("UAGL Braille metadata line is missing");
    const unsigned char *metadata_line = remainder;
    size_t metadata_line_len = nl;
    const unsigned char *payload = remainder + nl + 1;
    size_t payload_len = remainder_len - nl - 1;

    /* metadata_line.decode('ascii') then json.loads */
    for (size_t i = 0; i < metadata_line_len; i++) {
        if (metadata_line[i] >= 0x80) return ur_err("invalid UAGL Braille metadata");
    }
    JsonValue *metadata = json_parse((const char*)metadata_line, metadata_line_len);
    if (!metadata) return ur_err("invalid UAGL Braille metadata");
    if (metadata->kind != JV_OBJECT) { jv_free(metadata); return ur_err("UAGL Braille metadata must be an object"); }

    /* set(metadata) != _UAGLBR_SCHEMA  (dedup keys first, dict() semantics) */
    {
        /* collect unique keys actually present (last-write-wins already
         * doesn't change the *set* of keys, so plain membership works) */
        size_t nkeys = 0;
        char **seen = (char**)malloc((metadata->obj_len ? metadata->obj_len : 1) * sizeof(char*));
        for (size_t i = 0; i < metadata->obj_len; i++) {
            bool dup = false;
            for (size_t j = 0; j < nkeys; j++) if (strcmp(seen[j], metadata->obj[i].key) == 0) { dup = true; break; }
            if (!dup) seen[nkeys++] = metadata->obj[i].key;
        }
        bool schema_ok = (nkeys == UAGLBR_SCHEMA_N);
        if (schema_ok) {
            for (int i = 0; i < UAGLBR_SCHEMA_N; i++) {
                bool found = false;
                for (size_t j = 0; j < nkeys; j++) if (strcmp(seen[j], UAGLBR_SCHEMA[i]) == 0) { found = true; break; }
                if (!found) { schema_ok = false; break; }
            }
        }
        free(seen);
        if (!schema_ok) { jv_free(metadata); return ur_err("UAGL Braille metadata schema mismatch"); }
    }

    JsonValue *v_format = jv_obj_get(metadata, "format");
    JsonValue *v_version = jv_obj_get(metadata, "version");
    bool format_ok = v_format && v_format->kind == JV_STRING &&
                      v_format->str_len == strlen(UAGLBR_FORMAT) &&
                      memcmp(v_format->str, UAGLBR_FORMAT, v_format->str_len) == 0;
    bool version_ok = v_version && v_version->kind == JV_INT && !v_version->int_neg &&
                       strcmp(v_version->int_digits, "1") == 0;
    if (!format_ok || !version_ok) { jv_free(metadata); return ur_err("unsupported UAGL Braille format or version"); }

    JsonValue *v_encoding = jv_obj_get(metadata, "encoding");
    bool encoding_ok = v_encoding && v_encoding->kind == JV_STRING &&
                       v_encoding->str_len == 5 && memcmp(v_encoding->str, "utf-8", 5) == 0;
    if (!encoding_ok) { jv_free(metadata); return ur_err("unsupported UAGL Braille source encoding"); }

    char *canon = uaglbr_canonical_json(metadata);
    bool canon_matches = (strlen(canon) == metadata_line_len) &&
                          memcmp(canon, metadata_line, metadata_line_len) == 0;
    free(canon);
    if (!canon_matches) { jv_free(metadata); return ur_err("UAGL Braille metadata is not canonical"); }

    /* four non-negative-int fields */
    static const char *int_keys[4] = {"char_count","payload_size","source_size","target_count"};
    int64_t int_vals[4];
    for (int k = 0; k < 4; k++) {
        JsonValue *v = jv_obj_get(metadata, int_keys[k]);
        if (!v || v->kind != JV_INT || v->int_neg) {
            /* value < 0 also fails; int_neg already covers negative (since
             * "-0" round-trips as non-canonical earlier anyway, but guard
             * defensively) */
            jv_free(metadata);
            return ur_err(xsprintf("invalid UAGL Braille %s", int_keys[k]));
        }
        /* parse digits into int64 (validated non-negative decimal digits) */
        int64_t val = 0; bool overflow = false;
        for (size_t d = 0; d < strlen(v->int_digits); d++) {
            int digit = v->int_digits[d] - '0';
            if (val > (INT64_MAX - digit) / 10) { overflow = true; break; }
            val = val * 10 + digit;
        }
        int_vals[k] = overflow ? INT64_MAX : val;
    }
    int64_t char_count = int_vals[0], payload_size = int_vals[1], source_size = int_vals[2], target_count = int_vals[3];
    (void)source_size;
    if (target_count > char_count) { jv_free(metadata); return ur_err("UAGL Braille target count exceeds character count"); }

    {
        char *err = NULL;
        if (!uaglbr_validate_digest(metadata, "payload_sha256", &err)) { jv_free(metadata); UaglResult r = ur_err(err); free(err); return r; }
        if (!uaglbr_validate_digest(metadata, "source_sha256", &err)) { jv_free(metadata); UaglResult r = ur_err(err); free(err); return r; }
    }

    JsonValue *v_bitmap = jv_obj_get(metadata, "bitmap_b64");
    if (!v_bitmap || v_bitmap->kind != JV_STRING) { jv_free(metadata); return ur_err("invalid UAGL Braille bitmap base64"); }

    if ((int64_t)payload_len != payload_size) { jv_free(metadata); return ur_err("UAGL Braille payload size mismatch"); }

    char payload_sha_hex[65];
    sha256_hex(payload, payload_len, payload_sha_hex);
    JsonValue *v_payload_sha = jv_obj_get(metadata, "payload_sha256");
    if (strcmp(payload_sha_hex, v_payload_sha->str) != 0) { jv_free(metadata); return ur_err("UAGL Braille payload SHA-256 mismatch"); }

    if (!utf8_is_valid(payload, payload_len)) { jv_free(metadata); return ur_err("UAGL Braille payload is not valid UTF-8"); }
    int32_t *payload_cps; size_t payload_cp_count;
    utf8_decode_codepoints(payload, payload_len, &payload_cps, &payload_cp_count);

    if ((int64_t)payload_cp_count != char_count) {
        free(payload_cps); jv_free(metadata);
        return ur_err("UAGL Braille character count mismatch");
    }

    Buf bitmap_buf;
    bool b64ok = base64_decode_strict(v_bitmap->str, v_bitmap->str_len, &bitmap_buf);
    if (!b64ok) { free(payload_cps); jv_free(metadata); return ur_err("invalid UAGL Braille bitmap base64"); }
    Buf bitmap_reenc;
    base64_encode((const unsigned char*)bitmap_buf.data, bitmap_buf.len, &bitmap_reenc);
    bool canonical_b64 = (bitmap_reenc.len == v_bitmap->str_len) &&
                          memcmp(bitmap_reenc.data, v_bitmap->str, v_bitmap->str_len) == 0;
    buf_free(&bitmap_reenc);
    if (!canonical_b64) {
        buf_free(&bitmap_buf); free(payload_cps); jv_free(metadata);
        return ur_err("invalid UAGL Braille bitmap base64");
    }

    bool *flags = NULL; char *err = NULL;
    if (!uaglbr_unpack_bitmap((const unsigned char*)bitmap_buf.data, bitmap_buf.len, char_count, &flags, &err)) {
        buf_free(&bitmap_buf); free(payload_cps); jv_free(metadata);
        UaglResult r = ur_err(err); free(err); return r;
    }
    buf_free(&bitmap_buf);

    int64_t flag_sum = 0;
    for (int64_t i = 0; i < char_count; i++) if (flags[i]) flag_sum++;
    if (flag_sum != target_count) {
        free(flags); free(payload_cps); jv_free(metadata);
        return ur_err("UAGL Braille target count mismatch");
    }

    Buf restored; buf_init(&restored);
    for (int64_t i = 0; i < char_count; i++) {
        if (!flags[i]) { utf8_append_codepoint(&restored, payload_cps[i]); continue; }
        char src = uaglbr_decode_lookup(payload_cps[i]);
        if (src == 0) {
            free(flags); free(payload_cps); jv_free(metadata); buf_free(&restored);
            return ur_err(xsprintf("invalid UAGL Braille cell at marked position %lld", (long long)i));
        }
        buf_append_char(&restored, src);
    }
    free(flags); free(payload_cps);

    if ((int64_t)restored.len != source_size) {
        jv_free(metadata); buf_free(&restored);
        return ur_err("UAGL Braille restored source size mismatch");
    }
    char restored_sha_hex[65];
    sha256_hex((const unsigned char*)restored.data, restored.len, restored_sha_hex);
    JsonValue *v_source_sha = jv_obj_get(metadata, "source_sha256");
    if (strcmp(restored_sha_hex, v_source_sha->str) != 0) {
        jv_free(metadata); buf_free(&restored);
        return ur_err("UAGL Braille restored source SHA-256 mismatch");
    }

    jv_free(metadata);
    return ur_ok(restored);
}

/* _canonical_uagl_source_name: strip a ".uaglbr" path suffix and ensure a
 * ".uagl" suffix is present when the source came from a braille container. */
static char *uaglbr_canonical_source_name(const char *path, bool was_uaglbr) {
    /* basename */
    const char *slash = strrchr(path, '/');
    const char *name = slash ? slash + 1 : path;
    if (!was_uaglbr) return xstrdup(name);
    char *base = xstrdup(name);
    size_t n = strlen(base);
    if (str_ends_with(base, ".uaglbr")) base[n - strlen(".uaglbr")] = 0;
    if (str_ends_with(base, ".uagl")) return base;
    char *out = xsprintf("%s.uagl", base);
    free(base);
    return out;
}

typedef struct {
    bool ok;
    char *error;
    Buf source_text;       /* UTF-8 bytes */
    char *source_name;     /* canonical name */
    bool was_uaglbr;
} LoadResult;

static Buf read_whole_file(const char *path, bool *ok) {
    Buf b; buf_init(&b);
    FILE *f = fopen(path, "rb");
    if (!f) { *ok = false; return b; }
    char chunk[65536];
    size_t n;
    while ((n = fread(chunk, 1, sizeof(chunk), f)) > 0) buf_append(&b, chunk, n);
    fclose(f);
    *ok = true;
    return b;
}

/* load_uagl_source: load raw .uagl or auto-detect+decode canonical .uaglbr
 * bytes. Mirrors the Python function including its exact ".uaglbr"-without-
 * -magic special case and the "replace" (not "strict") decode used for raw
 * .uagl files -- the original's comment "Preserve the historical raw-.uagl
 * behavior exactly" is preserved verbatim in behavior here too. */
static LoadResult load_uagl_source(const char *src_path) {
    LoadResult r = {0};
    bool read_ok;
    Buf raw = read_whole_file(src_path, &read_ok);
    if (!read_ok) {
        r.ok = false;
        r.error = xsprintf("[Errno %d] %s: '%s'", errno, strerror(errno), src_path);
        return r;
    }
    size_t magic_len = strlen(UAGLBR_MAGIC);
    bool has_magic = raw.len >= magic_len && memcmp(raw.data, UAGLBR_MAGIC, magic_len) == 0;
    bool path_ends_uaglbr = str_ends_with(src_path, ".uaglbr");
    if (path_ends_uaglbr && !has_magic) {
        buf_free(&raw);
        r.ok = false;
        r.error = xstrdup("invalid UAGL Braille container magic");
        return r;
    }
    bool was_uaglbr = has_magic;
    if (was_uaglbr) {
        UaglResult dr = decode_uaglbr_bytes((const unsigned char*)raw.data, raw.len);
        buf_free(&raw);
        if (!dr.ok) { r.ok = false; r.error = dr.error; return r; }
        if (!utf8_is_valid((const unsigned char*)dr.value.data, dr.value.len)) {
            buf_free(&dr.value);
            r.ok = false;
            r.error = xstrdup("invalid start byte"); /* generic strict-decode failure marker */
            return r;
        }
        r.source_text = dr.value;
    } else {
        Buf sanitized;
        utf8_sanitize_replace((const unsigned char*)raw.data, raw.len, &sanitized);
        buf_free(&raw);
        r.source_text = sanitized;
    }
    r.source_name = uaglbr_canonical_source_name(src_path, was_uaglbr);
    r.was_uaglbr = was_uaglbr;
    r.ok = true;
    return r;
}

/* ---------------------------------------------------------------------------
 * Section 11: UAGL glyph byte constants (exact UTF-8 sequences, verified
 * against the source file byte-for-byte -- see build notes).
 * ------------------------------------------------------------------------ */
#define G_TRIANGLE_UP      "\xe2\x96\xb3"   /* △  U+25B3 */
#define G_CIRCLE           "\xe2\x97\x8b"   /* ○  U+25CB */
#define G_DASH             "\xe2\x94\x80"   /* ─  U+2500 */
#define G_DIAMOND          "\xe2\x97\x87"   /* ◇  U+25C7 */
#define G_PHI              "\xce\xa6"       /* Φ  U+03A6 */
#define G_TRIANGLE_DOWN    "\xe2\x96\xbd"   /* ▽  U+25BD */
#define G_SUPER_N          "\xe2\x81\xbf"   /* ⁿ  U+207F */
#define G_SQUARE           "\xe2\x96\xa1"   /* □  U+25A1 */
#define G_OMEGA            "\xce\xa9"       /* Ω  U+03A9 */
#define G_EMPTYSET         "\xe2\x88\x85"   /* ∅  U+2205 */
#define G_DBL_DOWNRIGHT    "\xe2\x95\x94"   /* ╔  U+2554 */
#define G_DBL_HORIZ        "\xe2\x95\x90"   /* ═  U+2550 */
#define G_DBL_DOWNLEFT     "\xe2\x95\x97"   /* ╗  U+2557 */
#define G_DBL_UPRIGHT      "\xe2\x95\x9a"   /* ╚  U+255A */
#define G_DBL_UPLEFT       "\xe2\x95\x9d"   /* ╝  U+255D */
#define G_DBL_VERT         "\xe2\x95\x91"   /* ║  U+2551 */
#define G_LEFTARROW        "\xe2\x86\x90"   /* ←  U+2190 */
#define G_DBLVERTBAR       "\xe2\x80\x96"   /* ‖  U+2016 */
#define G_LAND             "\xe2\x88\xa7"   /* ∧  U+2227 */
#define G_LOR              "\xe2\x88\xa8"   /* ∨  U+2228 */
#define G_NEQ_SLASH        "\xe2\x95\xb1"   /* ╱  U+2571 */

/* ---------------------------------------------------------------------------
 * Section 12: generic hand-rolled regex-shape matchers.
 * Every UAGL line pattern reduces to a handful of shapes; see the porting
 * note at the top of the file for why byte-level scanning is safe here and
 * why these are NOT implemented with a C regex engine (non-greedy
 * backtracking semantics).
 * ------------------------------------------------------------------------ */
/* Skip zero-or-more ASCII whitespace from `pos`. */
static size_t skip_ws(const char *s, size_t n, size_t pos) {
    while (pos < n && is_ascii_space((unsigned char)s[pos])) pos++;
    return pos;
}
/* Try to consume a literal at `pos`; returns new pos or (size_t)-1. */
static size_t expect_lit(const char *s, size_t n, size_t pos, const char *lit) {
    size_t l = strlen(lit);
    if (pos + l <= n && memcmp(s + pos, lit, l) == 0) return pos + l;
    return (size_t)-1;
}
/* (?:BAR\s*)*  or  (?:BAR\s*)+  greedy prefix skip. min_count 0 or 1. */
static size_t skip_bar_ws(const char *s, size_t n, size_t start, int min_count, bool *ok) {
    size_t pos = start;
    int count = 0;
    size_t np;
    while ((np = expect_lit(s, n, pos, G_DBL_VERT)) != (size_t)-1) {
        pos = skip_ws(s, n, np);
        count++;
    }
    *ok = (count >= min_count);
    return pos;
}
/* \w+ greedy capture starting at `start`; fails (returns false) if zero
 * word characters are present. */
static bool capture_word_run(const char *s, size_t n, size_t start, size_t *cap_start, size_t *cap_end) {
    size_t i = start;
    while (i < n && is_word_char((unsigned char)s[i])) i++;
    if (i == start) return false;
    *cap_start = start; *cap_end = i;
    return true;
}
/* Find the split point for `(.+?)\s*LITERAL\s*$` (min_len=1) or
 * `(.*?)\s*LITERAL\s*$` (min_len=0), scanning from `start` to the end of
 * the string (length n). On success, *cap_end is set to the (exclusive)
 * end of the non-greedy capture and the function returns the position
 * right after LITERAL's trailing whitespace (== n, since the pattern is
 * anchored at $); returns false if no split point works. */
static bool capture_nongreedy_then_ws_literal_ws_end(const char *s, size_t n, size_t start,
                                                       const char *literal, int min_len, size_t *cap_end) {
    size_t first_i = start + (size_t)min_len;
    for (size_t i = first_i; i <= n; i++) {
        size_t j = skip_ws(s, n, i);
        size_t after_lit = expect_lit(s, n, j, literal);
        if (after_lit == (size_t)-1) continue;
        size_t k = skip_ws(s, n, after_lit);
        if (k == n) { *cap_end = i; return true; }
    }
    return false;
}

/* strip a trailing inline comment of the form  (slash)(star) ... (star)(slash)
 * mirrors _INLINE_COMMENT_RE.sub('', ...) -- see build notes for the
 * derivation of "first comment-open whose matching comment-close is
 * followed only by whitespace to end of line". */
static char *strip_trailing_inline_comment(const char *line) {
    size_t n = strlen(line);
    size_t search_from = 0;
    while (1) {
        long q = str_find_from(line, "/*", search_from);
        if (q < 0) return xstrdup(line);
        long r = str_find_from(line, "*/", (size_t)q + 2);
        if (r < 0) { search_from = (size_t)q + 1; continue; }
        size_t k = (size_t)r + 2;
        bool all_ws = true;
        while (k < n) { if (!is_ascii_space((unsigned char)line[k])) { all_ws = false; break; } k++; }
        if (!all_ws) { search_from = (size_t)q + 1; continue; }
        long p = q;
        while (p > 0 && is_ascii_space((unsigned char)line[p-1])) p--;
        return xstrndup(line, (size_t)p);
    }
}
/* COMMENT_RE: a whole line that is (optional ws) comment-open ... comment-close
 * (optional ws), greedy .* -> matches to the LAST comment-close in the
 * line, per standard backtracking-for-greedy-then-required-suffix rules). */
static bool match_comment_re(const char *line) {
    size_t n = strlen(line);
    size_t i = skip_ws(line, n, 0);
    size_t after_open = expect_lit(line, n, i, "/*");
    if (after_open == (size_t)-1) return false;
    /* find LAST comment-close in line (greedy .*), then require only whitespace after it */
    long last = -1, search_from = (long)after_open;
    while (1) {
        long r = str_find_from(line, "*/", (size_t)search_from);
        if (r < 0) break;
        last = r;
        search_from = r + 1;
    }
    if (last < 0) return false;
    size_t k = (size_t)last + 2;
    while (k < n) { if (!is_ascii_space((unsigned char)line[k])) return false; k++; }
    return true;
}

/* ---------------------------------------------------------------------------
 * Section 13: Token model.
 * ------------------------------------------------------------------------ */
typedef enum {
    TK_FUNC_DEF, TK_BLOCK_OPEN, TK_BLOCK_CLOSE, TK_VAR_DECL, TK_ASSIGN, TK_RETURN,
    TK_IF, TK_ELSE, TK_LOOP, TK_CALL, TK_BARRIER, TK_SCOPE, TK_VALIDATE, TK_NOP,
    TK_PRAGMA, TK_COMMENT, TK_MODULE_OPEN, TK_STRUCT_DEF, TK_FIELD, TK_GLOBAL,
    TK_TUPLE_RECV, TK_UNKNOWN
} TokKind;

typedef struct {
    TokKind kind;
    int line_no;
    char *name, *params_raw, *type, *value, *target, *cond, *func, *args, *text;
    char *var1, *var2;
    int depth;
} Token;

typedef struct { Token *items; size_t count, cap; } TokenVec;
static void tv_init(TokenVec *v) { v->items = NULL; v->count = 0; v->cap = 0; }
static Token *tv_push(TokenVec *v) {
    if (v->count == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 64;
        v->items = (Token*)realloc(v->items, v->cap * sizeof(Token));
    }
    Token *t = &v->items[v->count++];
    memset(t, 0, sizeof(Token));
    return t;
}

/* ---------------------------------------------------------------------------
 * Section 14: per-pattern line matchers. Each takes the already-stripped
 * `line` and returns true + fills a fresh Token on match. Order of
 * definition mirrors the elif chain in lex_uagl exactly.
 * ------------------------------------------------------------------------ */

/* PRAGMA_RE = ^#PRAGMA\s+(.+)$   (greedy .+ before bare $: captures the rest
 * of the line verbatim once the required whitespace is consumed). */
static bool try_pragma(const char *line, Token *t) {
    size_t n = strlen(line);
    size_t p = expect_lit(line, n, 0, "#PRAGMA");
    if (p == (size_t)-1) return false;
    size_t q = p;
    if (!(q < n && is_ascii_space((unsigned char)line[q]))) return false; /* \s+ needs >=1 */
    while (q < n && is_ascii_space((unsigned char)line[q])) q++;
    if (q >= n) return false; /* .+ needs >=1 char remaining */
    t->kind = TK_PRAGMA;
    t->value = xstrndup(line + q, n - q);
    return true;
}
/* MODULE_OPEN_RE = ^╔═\s*(\w+)\s*═╗\s*$ */
static bool try_module_open(const char *line, Token *t) {
    size_t n = strlen(line);
    size_t p = expect_lit(line, n, 0, G_DBL_DOWNRIGHT G_DBL_HORIZ);
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    size_t cs, ce;
    if (!capture_word_run(line, n, p, &cs, &ce)) return false;
    size_t q = skip_ws(line, n, ce);
    q = expect_lit(line, n, q, G_DBL_HORIZ G_DBL_DOWNLEFT);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    if (q != n) return false;
    t->kind = TK_MODULE_OPEN;
    t->name = xstrndup(line + cs, ce - cs);
    return true;
}
/* STRUCT_OPEN_RE = ^□\s+(\w+)\s*═╗\s*$ */
static bool try_struct_open(const char *line, Token *t) {
    size_t n = strlen(line);
    size_t p = expect_lit(line, n, 0, G_SQUARE);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t cs, ce;
    if (!capture_word_run(line, n, p, &cs, &ce)) return false;
    size_t q = skip_ws(line, n, ce);
    q = expect_lit(line, n, q, G_DBL_HORIZ G_DBL_DOWNLEFT);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    if (q != n) return false;
    t->kind = TK_STRUCT_DEF;
    t->name = xstrndup(line + cs, ce - cs);
    return true;
}
/* FIELD_RE = ^\s*║\s{1,2}(\w+)\s*─\s*([\w\[\]]+)\s*$   (note: EXACTLY 1-2 ws) */
static bool try_field(const char *line, Token *t) {
    size_t n = strlen(line);
    size_t p = skip_ws(line, n, 0);
    p = expect_lit(line, n, p, G_DBL_VERT);
    if (p == (size_t)-1) return false;
    size_t wscount = 0;
    size_t q = p;
    while (q < n && is_ascii_space((unsigned char)line[q]) && wscount < 2) { q++; wscount++; }
    if (wscount < 1) return false;
    size_t cs, ce;
    if (!capture_word_run(line, n, q, &cs, &ce)) return false;
    size_t r = skip_ws(line, n, ce);
    r = expect_lit(line, n, r, G_DASH);
    if (r == (size_t)-1) return false;
    r = skip_ws(line, n, r);
    size_t ts = r;
    while (r < n && (is_word_char((unsigned char)line[r]) || line[r]=='['||line[r]==']')) r++;
    if (r == ts) return false;
    size_t te = r;
    size_t end = skip_ws(line, n, te);
    if (end != n) return false;
    t->kind = TK_FIELD;
    t->name = xstrndup(line + cs, ce - cs);
    t->type = xstrndup(line + ts, te - ts);
    return true;
}
/* BLOCK_CLOSE_RE = ^(?:║\s*)*╚═══\s*(\d+)\s*═══╝\s*$ */
static bool try_block_close(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, G_DBL_UPRIGHT G_DBL_HORIZ G_DBL_HORIZ G_DBL_HORIZ);
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    size_t ds = p;
    while (p < n && is_digit_char((unsigned char)line[p])) p++;
    if (p == ds) return false;
    size_t de = p;
    size_t q = skip_ws(line, n, de);
    q = expect_lit(line, n, q, G_DBL_HORIZ G_DBL_HORIZ G_DBL_HORIZ G_DBL_UPLEFT);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    if (q != n) return false;
    t->kind = TK_BLOCK_CLOSE;
    char *digits = xstrndup(line + ds, de - ds);
    t->depth = atoi(digits);
    free(digits);
    return true;
}
/* FUNC_DEF_RE = ^△\s+(\w+)\s*○\s*(.+?)\s*═╗\s*$ */
static bool try_func_def(const char *line, Token *t) {
    size_t n = strlen(line);
    size_t p = expect_lit(line, n, 0, G_TRIANGLE_UP);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t cs, ce;
    if (!capture_word_run(line, n, p, &cs, &ce)) return false;
    size_t q = skip_ws(line, n, ce);
    q = expect_lit(line, n, q, G_CIRCLE);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, q, G_DBL_HORIZ G_DBL_DOWNLEFT, 1, &cap_end)) return false;
    t->kind = TK_FUNC_DEF;
    t->name = xstrndup(line + cs, ce - cs);
    t->params_raw = xstrndup(line + q, cap_end - q);
    return true;
}
/* VAR_DECL_RE = ^(?:║\s*)+·\s+(\w+)\s*─\s*([\w\[\]@]+)\s*─\s*(.+?)\s*◇\s*$
 * NOTE: the middle dot "·" is plain ASCII-range U+00B7 (2-byte utf8: cb b7?
 * -- verified below at init time against the source, see G_MIDDLEDOT). */
#define G_MIDDLEDOT "\xc2\xb7"  /* ·  U+00B7 MIDDLE DOT */
static bool try_var_decl(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 1, &ok);
    if (!ok) return false;
    p = expect_lit(line, n, p, G_MIDDLEDOT);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t cs, ce;
    if (!capture_word_run(line, n, p, &cs, &ce)) return false;
    size_t q = skip_ws(line, n, ce);
    q = expect_lit(line, n, q, G_DASH);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    size_t ts = q;
    while (q < n && (is_word_char((unsigned char)line[q]) || line[q]=='['||line[q]==']'||line[q]=='@')) q++;
    if (q == ts) return false;
    size_t te = q;
    size_t r = skip_ws(line, n, te);
    r = expect_lit(line, n, r, G_DASH);
    if (r == (size_t)-1) return false;
    r = skip_ws(line, n, r);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, r, G_DIAMOND, 1, &cap_end)) return false;
    t->kind = TK_VAR_DECL;
    t->name = xstrndup(line + cs, ce - cs);
    t->type = xstrndup(line + ts, te - ts);
    t->value = xstrndup(line + r, cap_end - r);
    return true;
}
/* GLOBAL_RE = ^·\s+(\w+)\s*─\s*([\w\[\]]+)\s*─\s*(.+?)\s*◇\s*$  (no ║ prefix) */
static bool try_global(const char *line, Token *t) {
    size_t n = strlen(line);
    size_t p = expect_lit(line, n, 0, G_MIDDLEDOT);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t cs, ce;
    if (!capture_word_run(line, n, p, &cs, &ce)) return false;
    size_t q = skip_ws(line, n, ce);
    q = expect_lit(line, n, q, G_DASH);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    size_t ts = q;
    while (q < n && (is_word_char((unsigned char)line[q]) || line[q]=='['||line[q]==']')) q++;
    if (q == ts) return false;
    size_t te = q;
    size_t r = skip_ws(line, n, te);
    r = expect_lit(line, n, r, G_DASH);
    if (r == (size_t)-1) return false;
    r = skip_ws(line, n, r);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, r, G_DIAMOND, 1, &cap_end)) return false;
    t->kind = TK_GLOBAL;
    t->name = xstrndup(line + cs, ce - cs);
    t->type = xstrndup(line + ts, te - ts);
    t->value = xstrndup(line + r, cap_end - r);
    return true;
}
/* TUPLE_RECV_RE = ^(?:║\s*)+←\s+(\w+)\s*─\s*(\w+)\s*─\s*(\w+)\s*○\s*(.*?)\s*◇\s*$ */
static bool try_tuple_recv(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 1, &ok);
    if (!ok) return false;
    p = expect_lit(line, n, p, G_LEFTARROW);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t v1s, v1e;
    if (!capture_word_run(line, n, p, &v1s, &v1e)) return false;
    size_t q = skip_ws(line, n, v1e);
    q = expect_lit(line, n, q, G_DASH);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    size_t v2s, v2e;
    if (!capture_word_run(line, n, q, &v2s, &v2e)) return false;
    size_t r = skip_ws(line, n, v2e);
    r = expect_lit(line, n, r, G_DASH);
    if (r == (size_t)-1) return false;
    r = skip_ws(line, n, r);
    size_t fs, fe;
    if (!capture_word_run(line, n, r, &fs, &fe)) return false;
    size_t s2 = skip_ws(line, n, fe);
    s2 = expect_lit(line, n, s2, G_CIRCLE);
    if (s2 == (size_t)-1) return false;
    s2 = skip_ws(line, n, s2);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, s2, G_DIAMOND, 0, &cap_end)) return false;
    t->kind = TK_TUPLE_RECV;
    t->var1 = xstrndup(line + v1s, v1e - v1s);
    t->var2 = xstrndup(line + v2s, v2e - v2s);
    t->func = xstrndup(line + fs, fe - fs);
    t->args = xstrndup(line + s2, cap_end - s2);
    return true;
}
/* RETURN_RE = ^(?:║\s*)*→\s+(.+?)\s*◇\s*$   (arrow → is U+2192, 3-byte utf8) */
#define G_RIGHTARROW "\xe2\x86\x92" /* →  U+2192 */
static bool try_return(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, G_RIGHTARROW);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, p, G_DIAMOND, 1, &cap_end)) return false;
    t->kind = TK_RETURN;
    t->value = xstrndup(line + p, cap_end - p);
    return true;
}
/* IF_RE = ^(?:║\s*)*Φ\s+(.+?)\s*═╗\s*$ */
static bool try_if(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, G_PHI);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, p, G_DBL_HORIZ G_DBL_DOWNLEFT, 1, &cap_end)) return false;
    t->kind = TK_IF;
    t->cond = xstrndup(line + p, cap_end - p);
    return true;
}
/* ELSE_RE = ^(?:║\s*)*▽\s*═╗\s*$ */
static bool try_else(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, G_TRIANGLE_DOWN);
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    p = expect_lit(line, n, p, G_DBL_HORIZ G_DBL_DOWNLEFT);
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    if (p != n) return false;
    t->kind = TK_ELSE;
    return true;
}
/* LOOP_RE = ^(?:║\s*)*ⁿ\s+(.+?)\s*═╗\s*$ */
static bool try_loop(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, G_SUPER_N);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, p, G_DBL_HORIZ G_DBL_DOWNLEFT, 1, &cap_end)) return false;
    t->kind = TK_LOOP;
    t->cond = xstrndup(line + p, cap_end - p);
    return true;
}
/* BARRIER_RE = ^(?:║\s*)*□\s*◇\s*$ */
static bool try_barrier(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, G_SQUARE);
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    p = expect_lit(line, n, p, G_DIAMOND);
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    if (p != n) return false;
    t->kind = TK_BARRIER;
    return true;
}
/* VALIDATE_RE = ^(?:║\s*)*Ω\s+○\s*(.*?)\s*◇\s*$ */
static bool try_validate(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, G_OMEGA);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    p = expect_lit(line, n, p, G_CIRCLE);
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, p, G_DIAMOND, 0, &cap_end)) return false;
    t->kind = TK_VALIDATE;
    t->args = xstrndup(line + p, cap_end - p);
    return true;
}
/* SCOPE_RE = ^(?:║\s*)*○\s+(.+?)\s*◇\s*$ */
static bool try_scope(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, G_CIRCLE);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, p, G_DIAMOND, 1, &cap_end)) return false;
    t->kind = TK_SCOPE;
    t->args = xstrndup(line + p, cap_end - p);
    return true;
}
/* NOP_RE = ^(?:║\s*)*∅\s*◇\s*$ */
static bool try_nop(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, G_EMPTYSET);
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    p = expect_lit(line, n, p, G_DIAMOND);
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    if (p != n) return false;
    t->kind = TK_NOP;
    return true;
}
/* CALL_RE = ^(?:║\s*)+(\w+)\s+○\s*(.*?)\s*◇\s*$ */
static bool try_call(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 1, &ok);
    if (!ok) return false;
    size_t cs, ce;
    if (!capture_word_run(line, n, p, &cs, &ce)) return false;
    if (!(ce < n && is_ascii_space((unsigned char)line[ce]))) return false;
    size_t q = skip_ws(line, n, ce);
    q = expect_lit(line, n, q, G_CIRCLE);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, q, G_DIAMOND, 0, &cap_end)) return false;
    t->kind = TK_CALL;
    t->func = xstrndup(line + cs, ce - cs);
    t->args = xstrndup(line + q, cap_end - q);
    return true;
}
/* ASSIGN_RE target = \w[\w.]*(?:\[[^\]]+\])?(?:\s*─\s*△\s*\w+(?:\[[^\]]+\])?)*
 * -- fully deterministic/greedy, no backtracking ambiguity. */
static bool match_assign_target(const char *s, size_t n, size_t start, size_t *cap_end) {
    size_t p = start;
    if (!(p < n && is_word_char((unsigned char)s[p]))) return false;
    p++;
    while (p < n && (is_word_char((unsigned char)s[p]) || s[p] == '.')) p++;
    if (p < n && s[p] == '[') {
        size_t close = p + 1;
        while (close < n && s[close] != ']') close++;
        if (close < n && close > p + 1) { p = close + 1; } /* [^\]]+ needs >=1 char */
    }
    while (1) {
        size_t save = p;
        size_t q = skip_ws(s, n, p);
        q = expect_lit(s, n, q, G_DASH);
        if (q == (size_t)-1) { p = save; break; }
        q = skip_ws(s, n, q);
        q = expect_lit(s, n, q, G_TRIANGLE_UP);
        if (q == (size_t)-1) { p = save; break; }
        q = skip_ws(s, n, q);
        size_t fs, fe;
        if (!capture_word_run(s, n, q, &fs, &fe)) { p = save; break; }
        q = fe;
        if (q < n && s[q] == '[') {
            size_t close = q + 1;
            while (close < n && s[close] != ']') close++;
            if (close < n && close > q + 1) q = close + 1;
        }
        p = q; /* this repetition accepted; try another */
    }
    *cap_end = p;
    return true;
}
/* ASSIGN_RE = ^(?:║\s*)+(TARGET)\s*─\s*(.+?)\s*◇\s*$ */
static bool try_assign(const char *line, Token *t) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 1, &ok);
    if (!ok) return false;
    size_t target_end;
    if (!match_assign_target(line, n, p, &target_end)) return false;
    size_t q = skip_ws(line, n, target_end);
    q = expect_lit(line, n, q, G_DASH);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    size_t cap_end;
    if (!capture_nongreedy_then_ws_literal_ws_end(line, n, q, G_DIAMOND, 1, &cap_end)) return false;
    t->kind = TK_ASSIGN;
    t->target = xstrndup(line + p, target_end - p);
    t->value = xstrndup(line + q, cap_end - q);
    return true;
}

/* ---------------------------------------------------------------------------
 * Section 15: multi-line array-global collapsing pre-pass + lex_uagl.
 * ------------------------------------------------------------------------ */
#define G_RIGHTARROW_ALREADY_DEFINED 1 /* (defined above with try_return) */

/* Python str.split('\n') semantics: N delimiters -> N+1 segments (including
 * empty ones at the boundaries / between consecutive newlines). */
static StrVec split_lines(const char *s) {
    StrVec v; sv_init(&v);
    size_t n = strlen(s);
    size_t start = 0;
    for (size_t i = 0; i <= n; i++) {
        if (i == n || s[i] == '\n') {
            sv_push_owned(&v, xstrndup(s + start, i - start));
            start = i + 1;
        }
    }
    return v;
}

static size_t utf8_char_len_at(const char *s, size_t n, size_t pos) {
    if (pos >= n) return 0;
    unsigned char b0 = (unsigned char)s[pos];
    if (b0 < 0x80) return 1;
    if ((b0 & 0xE0) == 0xC0) return 2;
    if ((b0 & 0xF0) == 0xE0) return 3;
    if ((b0 & 0xF8) == 0xF0) return 4;
    return 1;
}
/* Python: '║' not in line[:2]  (first two CODEPOINTS, not bytes) */
static bool first_two_chars_contain_bar(const char *line) {
    size_t n = strlen(line);
    if (n == 0) return false;
    size_t barlen = strlen(G_DBL_VERT);
    size_t l1 = utf8_char_len_at(line, n, 0);
    if (l1 == barlen && memcmp(line, G_DBL_VERT, barlen) == 0) return true;
    if (l1 >= n) return false;
    size_t l2 = utf8_char_len_at(line, n, l1);
    if (l1 + l2 <= n && l2 == barlen && memcmp(line + l1, G_DBL_VERT, barlen) == 0) return true;
    return false;
}

static char *strip_leading_bars_and_ws(const char *l) {
    size_t n = strlen(l);
    size_t barlen = strlen(G_DBL_VERT);
    size_t p = 0;
    while (p + barlen <= n && memcmp(l + p, G_DBL_VERT, barlen) == 0) p += barlen;
    char *tmp = xstrndup(l + p, n - p);
    char *result = py_strip(tmp);
    free(tmp);
    return result;
}
static char *rstrip_commas_then_strip(const char *l) {
    size_t n = strlen(l);
    while (n > 0 && l[n-1] == ',') n--;
    char *tmp = xstrndup(l, n);
    char *result = py_strip(tmp);
    free(tmp);
    return result;
}

/* open_re = ^(·\s+\w+\s*─\s*\w+\[\d+\]\s*─\s*)\{\s*$ */
static bool match_multiline_array_open(const char *line, size_t *prefix_end) {
    size_t n = strlen(line);
    size_t p = expect_lit(line, n, 0, G_MIDDLEDOT);
    if (p == (size_t)-1) return false;
    if (!(p < n && is_ascii_space((unsigned char)line[p]))) return false;
    p = skip_ws(line, n, p);
    size_t cs, ce;
    if (!capture_word_run(line, n, p, &cs, &ce)) return false;
    size_t q = skip_ws(line, n, ce);
    q = expect_lit(line, n, q, G_DASH);
    if (q == (size_t)-1) return false;
    q = skip_ws(line, n, q);
    size_t ts, te;
    if (!capture_word_run(line, n, q, &ts, &te)) return false;
    size_t r = expect_lit(line, n, te, "[");
    if (r == (size_t)-1) return false;
    size_t ds = r;
    while (r < n && is_digit_char((unsigned char)line[r])) r++;
    if (r == ds) return false;
    r = expect_lit(line, n, r, "]");
    if (r == (size_t)-1) return false;
    r = skip_ws(line, n, r);
    r = expect_lit(line, n, r, G_DASH);
    if (r == (size_t)-1) return false;
    r = skip_ws(line, n, r);
    size_t br = expect_lit(line, n, r, "{");
    if (br == (size_t)-1) return false;
    br = skip_ws(line, n, br);
    if (br != n) return false;
    *prefix_end = r;
    return true;
}
/* close_re = ^(?:║\s*)*\}\s*(?:◇\s*)?$ */
static bool match_close_re(const char *line) {
    size_t n = strlen(line);
    bool ok; size_t p = skip_bar_ws(line, n, 0, 0, &ok);
    p = expect_lit(line, n, p, "}");
    if (p == (size_t)-1) return false;
    p = skip_ws(line, n, p);
    size_t q = expect_lit(line, n, p, G_DIAMOND);
    if (q != (size_t)-1) p = skip_ws(line, n, q);
    return p == n;
}

static char *collapse_multiline_array_globals(const char *src) {
    StrVec lines = split_lines(src);
    StrVec out; sv_init(&out);
    size_t i = 0;
    while (i < lines.count) {
        char *stripped_i = py_strip(lines.items[i]);
        size_t prefix_end;
        bool matched = match_multiline_array_open(stripped_i, &prefix_end);
        if (!matched) {
            sv_push(&out, lines.items[i]);
            free(stripped_i);
            i++;
            continue;
        }
        char *prefix = xstrndup(stripped_i, prefix_end);
        free(stripped_i);
        StrVec values; sv_init(&values);
        i++;
        while (i < lines.count) {
            char *st = py_strip(lines.items[i]);
            if (match_close_re(st) || str_starts_with(st, G_DBL_UPRIGHT G_DBL_HORIZ G_DBL_HORIZ G_DBL_HORIZ)) {
                free(st);
                break;
            }
            char *l = st;
            char *l2 = NULL;
            if (str_starts_with(l, G_DBL_VERT)) { l2 = strip_leading_bars_and_ws(l); l = l2; }
            char *l3 = rstrip_commas_then_strip(l);
            if (l2) free(l2);
            free(st);
            if (l3[0] != 0) {
                /* split on ',' and push non-empty trimmed tokens */
                size_t ln = strlen(l3);
                size_t s0 = 0;
                for (size_t k = 0; k <= ln; k++) {
                    if (k == ln || l3[k] == ',') {
                        char *tok = xstrndup(l3 + s0, k - s0);
                        char *trimmed = py_strip(tok);
                        free(tok);
                        if (trimmed[0] != 0) sv_push_owned(&values, trimmed);
                        else free(trimmed);
                        s0 = k + 1;
                    }
                }
            }
            free(l3);
            i++;
        }
        i++; /* consume the closing line (or silently drop a ╚═══ line -- matches original) */
        char *joined = sv_join(&values, ",");
        sv_push_fmt(&out, "%s[%s] %s", prefix, joined, G_DIAMOND);
        free(joined);
        free(prefix);
        sv_free(&values);
    }
    sv_free(&lines);
    char *result = sv_join(&out, "\n");
    sv_free(&out);
    return result;
}

static TokenVec lex_uagl(const char *src_in) {
    char *src = collapse_multiline_array_globals(src_in);
    TokenVec tokens; tv_init(&tokens);
    StrVec lines = split_lines(src);
    free(src);
    bool in_block_comment = false;
    for (size_t li = 0; li < lines.count; li++) {
        int no = (int)li + 1;
        char *line = py_strip(lines.items[li]);
        if (line[0] == 0) { free(line); continue; }

        if (in_block_comment) {
            Token *t = tv_push(&tokens);
            t->kind = TK_COMMENT; t->line_no = no; t->text = xstrdup(line);
            if (str_contains(line, "*/")) in_block_comment = false;
            free(line);
            continue;
        }
        if (str_contains(line, "/*") && !str_contains(line, "*/")) {
            Token *t = tv_push(&tokens);
            t->kind = TK_COMMENT; t->line_no = no; t->text = xstrdup(line);
            in_block_comment = true;
            free(line);
            continue;
        }

        if (!(str_starts_with(line, "/*") && str_ends_with(line, "*/"))) {
            char *stripped_comment = strip_trailing_inline_comment(line);
            free(line);
            line = stripped_comment;
            if (line[0] == 0) { free(line); continue; }
        }

        Token tok; memset(&tok, 0, sizeof(tok));
        bool matched = true;
        if (try_pragma(line, &tok)) {}
        else if (match_comment_re(line) || str_starts_with(line, "//")) {
            tok.kind = TK_COMMENT; tok.text = xstrdup(line);
        }
        else if (try_module_open(line, &tok)) {}
        else if (try_struct_open(line, &tok)) {}
        else if (try_field(line, &tok)) {}
        else if (try_block_close(line, &tok)) {}
        else if (try_func_def(line, &tok)) {}
        else if (try_var_decl(line, &tok)) {}
        else if (try_global(line, &tok)) {}
        else if (try_tuple_recv(line, &tok)) {}
        else if (try_return(line, &tok)) {}
        else if (try_if(line, &tok)) {}
        else if (try_else(line, &tok)) {}
        else if (try_loop(line, &tok)) {}
        else if (try_barrier(line, &tok)) {}
        else if (try_validate(line, &tok)) {}
        else if (try_scope(line, &tok)) {}
        else if (try_nop(line, &tok)) {}
        else if (try_call(line, &tok)) {}
        else if (try_assign(line, &tok)) {}
        else matched = false;

        if (matched) {
            tok.line_no = no;
            Token *slot = tv_push(&tokens);
            *slot = tok;
        } else {
            if (line[0] != 0 && !str_starts_with(line, G_DBL_DOWNRIGHT) &&
                !str_starts_with(line, G_DBL_UPRIGHT) && !first_two_chars_contain_bar(line)) {
                Token *t = tv_push(&tokens);
                t->kind = TK_UNKNOWN; t->line_no = no;
            }
        }
        free(line);
    }
    sv_free(&lines);
    return tokens;
}

/* ---------------------------------------------------------------------------
 * Section 16: code-generator state -- tables, FuncState, type helpers.
 * These mirror module-level Python dicts that persist for the lifetime of
 * the process (see assemble_uagl's docstring: _STRUCT_TABLE accumulates
 * across files in one process -- our C globals do the same). Counts are
 * always small (tens of entries), so linear-scan association arrays are
 * used throughout rather than a hash table, exactly mirroring dict-based
 * lookups without the complexity.
 * ------------------------------------------------------------------------ */
typedef struct { char *field_name; char *field_type; } StructField;
typedef struct { char *name; StructField *fields; size_t nfields, cap; } StructDefEntry;
typedef struct { StructDefEntry *items; size_t count, cap; } StructTable;
static StructTable g_struct_table; /* _STRUCT_TABLE */

typedef struct { char *name; char *elem_type; } GlobalEntry;
typedef struct { GlobalEntry *items; size_t count, cap; } GlobalTable;
static GlobalTable g_global_table; /* _GLOBAL_TABLE */

typedef struct { char *field_name; int64_t offset; } FieldOffsetEntry;
typedef struct { char *struct_name; FieldOffsetEntry *offsets; size_t noffsets, cap; int64_t total_size; } StructLayoutEntry;
typedef struct { StructLayoutEntry *items; size_t count, cap; } StructLayoutCache;
static StructLayoutCache g_struct_layouts; /* _STRUCT_LAYOUTS */

static StructDefEntry *struct_table_get(const char *name) {
    for (size_t i = 0; i < g_struct_table.count; i++)
        if (strcmp(g_struct_table.items[i].name, name) == 0) return &g_struct_table.items[i];
    return NULL;
}
static StructDefEntry *struct_table_setdefault(const char *name) {
    StructDefEntry *e = struct_table_get(name);
    if (e) return e;
    if (g_struct_table.count == g_struct_table.cap) {
        g_struct_table.cap = g_struct_table.cap ? g_struct_table.cap * 2 : 8;
        g_struct_table.items = (StructDefEntry*)realloc(g_struct_table.items, g_struct_table.cap * sizeof(StructDefEntry));
    }
    StructDefEntry *ne = &g_struct_table.items[g_struct_table.count++];
    memset(ne, 0, sizeof(*ne));
    ne->name = xstrdup(name);
    return ne;
}
static void struct_def_set_field(StructDefEntry *sd, const char *fname, const char *ftype) {
    for (size_t i = 0; i < sd->nfields; i++) {
        if (strcmp(sd->fields[i].field_name, fname) == 0) {
            free(sd->fields[i].field_type);
            sd->fields[i].field_type = xstrdup(ftype);
            return;
        }
    }
    if (sd->nfields == sd->cap) {
        sd->cap = sd->cap ? sd->cap * 2 : 4;
        sd->fields = (StructField*)realloc(sd->fields, sd->cap * sizeof(StructField));
    }
    sd->fields[sd->nfields].field_name = xstrdup(fname);
    sd->fields[sd->nfields].field_type = xstrdup(ftype);
    sd->nfields++;
}
static const char *struct_field_type_lookup(const char *struct_name, const char *field_name) {
    StructDefEntry *sd = struct_table_get(struct_name);
    if (!sd) return NULL;
    for (size_t i = 0; i < sd->nfields; i++)
        if (strcmp(sd->fields[i].field_name, field_name) == 0) return sd->fields[i].field_type;
    return NULL;
}

static const char *global_table_get(const char *name) {
    for (size_t i = 0; i < g_global_table.count; i++)
        if (strcmp(g_global_table.items[i].name, name) == 0) return g_global_table.items[i].elem_type;
    return NULL;
}
static void global_table_set(const char *name, const char *elem_type) {
    for (size_t i = 0; i < g_global_table.count; i++) {
        if (strcmp(g_global_table.items[i].name, name) == 0) {
            free(g_global_table.items[i].elem_type);
            g_global_table.items[i].elem_type = xstrdup(elem_type);
            return;
        }
    }
    if (g_global_table.count == g_global_table.cap) {
        g_global_table.cap = g_global_table.cap ? g_global_table.cap * 2 : 16;
        g_global_table.items = (GlobalEntry*)realloc(g_global_table.items, g_global_table.cap * sizeof(GlobalEntry));
    }
    g_global_table.items[g_global_table.count].name = xstrdup(name);
    g_global_table.items[g_global_table.count].elem_type = xstrdup(elem_type);
    g_global_table.count++;
}

static StructLayoutEntry *struct_layouts_get(const char *name) {
    for (size_t i = 0; i < g_struct_layouts.count; i++)
        if (strcmp(g_struct_layouts.items[i].struct_name, name) == 0) return &g_struct_layouts.items[i];
    return NULL;
}
static StructLayoutEntry *struct_layouts_upsert(const char *name) {
    StructLayoutEntry *e = struct_layouts_get(name);
    if (e) return e;
    if (g_struct_layouts.count == g_struct_layouts.cap) {
        g_struct_layouts.cap = g_struct_layouts.cap ? g_struct_layouts.cap * 2 : 8;
        g_struct_layouts.items = (StructLayoutEntry*)realloc(g_struct_layouts.items, g_struct_layouts.cap * sizeof(StructLayoutEntry));
    }
    StructLayoutEntry *ne = &g_struct_layouts.items[g_struct_layouts.count++];
    memset(ne, 0, sizeof(*ne));
    ne->struct_name = xstrdup(name);
    return ne;
}
static void layout_set_field(StructLayoutEntry *e, const char *fname, int64_t off) {
    for (size_t i = 0; i < e->noffsets; i++) {
        if (strcmp(e->offsets[i].field_name, fname) == 0) { e->offsets[i].offset = off; return; }
    }
    if (e->noffsets == e->cap) {
        e->cap = e->cap ? e->cap * 2 : 4;
        e->offsets = (FieldOffsetEntry*)realloc(e->offsets, e->cap * sizeof(FieldOffsetEntry));
    }
    e->offsets[e->noffsets].field_name = xstrdup(fname);
    e->offsets[e->noffsets].offset = off;
    e->noffsets++;
}
static bool layout_get_field(const StructLayoutEntry *e, const char *fname, int64_t *out) {
    for (size_t i = 0; i < e->noffsets; i++)
        if (strcmp(e->offsets[i].field_name, fname) == 0) { *out = e->offsets[i].offset; return true; }
    return false;
}

/* strip ALL leading '@' characters (Python str.lstrip('@')) */
static char *lstrip_at(const char *s) {
    while (*s == '@') s++;
    return xstrdup(s);
}

/* ---------------------------------------------------------------------------
 * FuncState
 * ------------------------------------------------------------------------ */
typedef struct { char *name; int64_t offset; char *type; } LocalVar;
typedef struct {
    char *name;
    char **param_names; char **param_types; size_t nparams;
    char *ret_type;
    LocalVar *locals; size_t nlocals, locals_cap;
    int64_t stack_size;
    int label_counter;
    int depth;
    long stack_alloc_idx; /* -1 == unset */
} FuncState;

static int64_t type_size(const char *utype); /* fwd decl */

static FuncState *funcstate_new(const char *name, char **pnames, char **ptypes, size_t nparams, const char *ret_type) {
    FuncState *fs = (FuncState*)calloc(1, sizeof(FuncState));
    fs->name = xstrdup(name);
    fs->nparams = nparams;
    fs->param_names = (char**)malloc(nparams * sizeof(char*));
    fs->param_types = (char**)malloc(nparams * sizeof(char*));
    for (size_t i = 0; i < nparams; i++) { fs->param_names[i] = xstrdup(pnames[i]); fs->param_types[i] = xstrdup(ptypes[i]); }
    fs->ret_type = xstrdup(ret_type);
    fs->stack_alloc_idx = -1;
    return fs;
}
static void funcstate_free(FuncState *fs) {
    if (!fs) return;
    free(fs->name);
    for (size_t i = 0; i < fs->nparams; i++) { free(fs->param_names[i]); free(fs->param_types[i]); }
    free(fs->param_names); free(fs->param_types); free(fs->ret_type);
    for (size_t i = 0; i < fs->nlocals; i++) { free(fs->locals[i].name); free(fs->locals[i].type); }
    free(fs->locals);
    free(fs);
}
static char *funcstate_next_label(FuncState *fs, const char *prefix) {
    fs->label_counter++;
    return xsprintf(".%s_%s%d", fs->name, prefix, fs->label_counter);
}
static int64_t funcstate_alloc_local(FuncState *fs, const char *name, const char *utype) {
    int64_t size = type_size(utype);
    int64_t aligned = (size + 7) & ~7LL;
    int64_t offset = fs->stack_size;
    fs->stack_size += aligned;
    /* overwrite if re-declared (Python dict assignment semantics: last wins,
     * and if name already present this updates in place) */
    for (size_t i = 0; i < fs->nlocals; i++) {
        if (strcmp(fs->locals[i].name, name) == 0) {
            fs->locals[i].offset = offset;
            free(fs->locals[i].type); fs->locals[i].type = xstrdup(utype);
            return offset;
        }
    }
    if (fs->nlocals == fs->locals_cap) {
        fs->locals_cap = fs->locals_cap ? fs->locals_cap * 2 : 8;
        fs->locals = (LocalVar*)realloc(fs->locals, fs->locals_cap * sizeof(LocalVar));
    }
    fs->locals[fs->nlocals].name = xstrdup(name);
    fs->locals[fs->nlocals].offset = offset;
    fs->locals[fs->nlocals].type = xstrdup(utype);
    fs->nlocals++;
    return offset;
}
static bool funcstate_offset_of(FuncState *fs, const char *name, int64_t *out) {
    for (size_t i = 0; i < fs->nlocals; i++)
        if (strcmp(fs->locals[i].name, name) == 0) { *out = fs->locals[i].offset; return true; }
    return false;
}
static bool funcstate_has_local(FuncState *fs, const char *name) {
    int64_t tmp; return funcstate_offset_of(fs, name, &tmp);
}
/* type_of: returns a BORROWED pointer (matches Python's string interning
 * semantics closely enough -- callers never mutate the result). */
static const char *funcstate_type_of(FuncState *fs, const char *name) {
    for (size_t i = 0; i < fs->nlocals; i++)
        if (strcmp(fs->locals[i].name, name) == 0) return fs->locals[i].type;
    const char *g = global_table_get(name);
    if (g) return g;
    return "UINT64";
}

/* ---------------------------------------------------------------------------
 * type_size / reg_for / _looks_like_type / parse_params / parse_condition /
 * _strip_outer_parens
 * ------------------------------------------------------------------------ */
static void type_size_align(const char *ftype, int64_t *size, int64_t *align); /* fwd */

static int64_t type_size(const char *utype) {
    int64_t sz, align;
    if (strchr(utype, '@') == NULL) {
        type_size_align(utype, &sz, &align);
    } else {
        sz = 8; align = 8;
    }
    char *stripped = py_strip(utype);
    bool is_void = strcmp(stripped, "VOID") == 0;
    free(stripped);
    if (is_void) return 0;
    return sz;
}

/* reg_for: dead code in the original (never called) -- ported for
 * completeness/fidelity only. */
static char *reg_for(const char *name, FuncState *state) {
    for (size_t i = 0; i < state->nparams; i++) {
        if (strcmp(state->param_names[i], name) == 0) {
            const char *prefix = "X";
            if (strcmp(state->param_types[i], "UINT8")==0 || strcmp(state->param_types[i],"INT8")==0 ||
                strcmp(state->param_types[i], "UINT16")==0 || strcmp(state->param_types[i],"INT16")==0 ||
                strcmp(state->param_types[i], "UINT32")==0 || strcmp(state->param_types[i],"INT32")==0 ||
                strcmp(state->param_types[i], "BOOL")==0 || strcmp(state->param_types[i],"CHAR")==0) prefix = "W";
            else if (strcmp(state->param_types[i], "FLOAT")==0) prefix = "S";
            else if (strcmp(state->param_types[i], "DOUBLE")==0) prefix = "D";
            return xsprintf("%s%zu", prefix, i);
        }
    }
    int64_t off;
    if (funcstate_offset_of(state, name, &off)) return xsprintf("[X29, #%lld]", (long long)off);
    return xsprintf("// global %s", name);
}

static bool str_has_lower_letter(const char *s) {
    for (const char *p = s; *p; p++) if (islower((unsigned char)*p)) return true;
    return false;
}
static bool looks_like_type(const char *tok) {
    /* _TYPE_TOKEN_RE = ^@?[A-Za-z_][\w]*(?:\[\d+\])?$ */
    size_t n = strlen(tok);
    size_t p = 0;
    if (p < n && tok[p] == '@') p++;
    if (!(p < n && (isalpha((unsigned char)tok[p]) || tok[p]=='_'))) return false;
    p++;
    while (p < n && is_word_char((unsigned char)tok[p])) p++;
    if (p < n && tok[p] == '[') {
        size_t q = p + 1;
        size_t ds = q;
        while (q < n && is_digit_char((unsigned char)tok[q])) q++;
        if (q == ds) return false;
        if (!(q < n && tok[q] == ']')) return false;
        q++;
        if (q != n) return false;
    } else if (p != n) return false;
    if (!(tok[0] == '@' ||
          (strcmp(tok,"UINT8")==0||strcmp(tok,"INT8")==0||strcmp(tok,"UINT16")==0||strcmp(tok,"INT16")==0||
           strcmp(tok,"UINT32")==0||strcmp(tok,"INT32")==0||strcmp(tok,"UINT64")==0||strcmp(tok,"INT64")==0||
           strcmp(tok,"U8")==0||strcmp(tok,"S8")==0||strcmp(tok,"U16")==0||strcmp(tok,"S16")==0||
           strcmp(tok,"U32")==0||strcmp(tok,"S32")==0||strcmp(tok,"U64")==0||strcmp(tok,"S64")==0||
           strcmp(tok,"FLOAT")==0||strcmp(tok,"DOUBLE")==0||strcmp(tok,"BOOL")==0||strcmp(tok,"CHAR")==0||
           strcmp(tok,"VOID")==0||strcmp(tok,"PTR")==0||strcmp(tok,"GVector")==0) ||
          strchr(tok, '[') != NULL ||
          /* tok[0:1].isupper() and not tok.isupper(): first char uppercase,
           * and NOT the whole token all-uppercase (i.e. it has a lowercase
           * letter somewhere) -- e.g. "Point" qualifies, "POINT" does not. */
          (isupper((unsigned char)tok[0]) && str_has_lower_letter(tok))
        )) return false;
    return true;
}

/* re.split(r'\s*LITERAL\s*', s): every non-overlapping match of (ws* LITERAL
 * ws*) is a delimiter; parts are what's between/around matches (may be
 * empty -- e.g. two adjacent dashes with only whitespace between produces
 * an empty part, matching Python exactly). */
static StrVec split_ws_literal_ws(const char *s, const char *literal) {
    StrVec parts; sv_init(&parts);
    size_t n = strlen(s);
    size_t seg_start = 0, i = 0;
    while (i < n) {
        size_t j = skip_ws(s, n, i);
        size_t after = expect_lit(s, n, j, literal);
        if (after != (size_t)-1) {
            size_t k = skip_ws(s, n, after);
            sv_push_owned(&parts, xstrndup(s + seg_start, i - seg_start));
            seg_start = k; i = k;
        } else i++;
    }
    sv_push_owned(&parts, xstrndup(s + seg_start, n - seg_start));
    return parts;
}

typedef struct { char **names; char **types; size_t count; char *ret_type; } ParsedParams;
static ParsedParams parse_params(const char *raw) {
    StrVec split = split_ws_literal_ws(raw, G_DASH);
    StrVec parts; sv_init(&parts);
    for (size_t i = 0; i < split.count; i++) {
        char *stripped = py_strip(split.items[i]);
        if (stripped[0] != 0) sv_push_owned(&parts, stripped); else free(stripped);
    }
    sv_free(&split);
    ParsedParams pp; memset(&pp, 0, sizeof(pp));
    if (parts.count == 0) { pp.ret_type = xstrdup("VOID"); sv_free(&parts); return pp; }
    pp.ret_type = xstrdup(parts.items[parts.count - 1]);
    size_t body_n = parts.count - 1;
    pp.names = (char**)malloc((body_n ? body_n : 1) * sizeof(char*));
    pp.types = (char**)malloc((body_n ? body_n : 1) * sizeof(char*));
    size_t i = 0, out_n = 0;
    while (i < body_n) {
        if (i + 1 < body_n && looks_like_type(parts.items[i+1])) {
            pp.names[out_n] = xstrdup(parts.items[i]); pp.types[out_n] = xstrdup(parts.items[i+1]);
            out_n++; i += 2;
        } else {
            pp.names[out_n] = xstrdup(parts.items[i]); pp.types[out_n] = xstrdup("UINT64");
            out_n++; i += 1;
        }
    }
    pp.count = out_n;
    sv_free(&parts);
    return pp;
}

static void parse_condition(const char *cond, char **out_lhs, char **out_op, char **out_rhs) {
    static const char *ops[] = {">=", "<=", G_TRIANGLE_UP, G_NEQ_SLASH, G_LAND, G_LOR, ">", "<", "==", "!="};
    for (size_t i = 0; i < sizeof(ops)/sizeof(ops[0]); i++) {
        long pos = str_find(cond, ops[i]);
        if (pos >= 0) {
            size_t oplen = strlen(ops[i]);
            char *lhs_raw = xstrndup(cond, (size_t)pos);
            char *rhs_raw = xstrdup(cond + (size_t)pos + oplen);
            *out_lhs = py_strip(lhs_raw); *out_rhs = py_strip(rhs_raw); *out_op = xstrdup(ops[i]);
            free(lhs_raw); free(rhs_raw);
            return;
        }
    }
    *out_lhs = py_strip(cond); *out_op = xstrdup(G_NEQ_SLASH); *out_rhs = xstrdup("0");
}

static char *strip_outer_parens(const char *s_in) {
    char *s = py_strip(s_in);
    while (s[0] == '(' && s[0] != 0 && s[strlen(s)-1] == ')') {
        size_t n = strlen(s);
        int depth = 0; bool balanced_at_end = true;
        for (size_t i = 0; i < n; i++) {
            if (s[i] == '(') depth++;
            else if (s[i] == ')') depth--;
            if (depth == 0 && i < n - 1) { balanced_at_end = false; break; }
        }
        if (!balanced_at_end) return s;
        char *inner = xstrndup(s + 1, n - 2);
        char *stripped = py_strip(inner);
        free(inner); free(s);
        s = stripped;
    }
    return s;
}

/* ---------------------------------------------------------------------------
 * Struct-layout / type-size machinery.
 * ------------------------------------------------------------------------ */
static bool prim_size(const char *ftype, int64_t *sz) {
    struct { const char *name; int64_t size; } tbl[] = {
        {"U8",1},{"UINT8",1},{"I8",1},{"INT8",1},{"BOOL",1},{"CHAR",1},
        {"U16",2},{"UINT16",2},{"I16",2},{"INT16",2},
        {"U32",4},{"UINT32",4},{"I32",4},{"INT32",4},{"S32",4},{"FLOAT",4},
        {"U64",8},{"UINT64",8},{"I64",8},{"INT64",8},{"S64",8},
        {"F64",8},{"DOUBLE",8},{"GVector",32},
    };
    for (size_t i = 0; i < sizeof(tbl)/sizeof(tbl[0]); i++)
        if (strcmp(ftype, tbl[i].name) == 0) { *sz = tbl[i].size; return true; }
    return false;
}
static void compute_struct_layout(const char *struct_name, StructLayoutEntry **out); /* fwd */

/* ^([A-Za-z_]\w*)\s*\[(\d+)\]$ */
static bool match_type_array(const char *ftype, char **elem_out, int64_t *n_out) {
    size_t n = strlen(ftype);
    size_t p = 0;
    if (!(p < n && (isalpha((unsigned char)ftype[p]) || ftype[p]=='_'))) return false;
    p++;
    while (p < n && is_word_char((unsigned char)ftype[p])) p++;
    size_t elem_end = p;
    if (!(p < n && ftype[p] == '[')) return false;
    p++;
    size_t ds = p;
    while (p < n && is_digit_char((unsigned char)ftype[p])) p++;
    if (p == ds) return false;
    size_t de = p;
    if (!(p < n && ftype[p] == ']')) return false;
    p++;
    if (p != n) return false;
    *elem_out = xstrndup(ftype, elem_end);
    char *digits = xstrndup(ftype + ds, de - ds);
    *n_out = atoll(digits);
    free(digits);
    return true;
}

static void type_size_align(const char *ftype_in, int64_t *size, int64_t *align) {
    char *stripped = py_strip(ftype_in);
    char *ftype = lstrip_at(stripped);
    free(stripped);
    if (strcmp(ftype, "PTR") == 0) { *size = 8; *align = 8; free(ftype); return; }
    char *elem_t; int64_t arr_n;
    if (match_type_array(ftype, &elem_t, &arr_n)) {
        int64_t elem_sz, elem_align;
        type_size_align(elem_t, &elem_sz, &elem_align);
        free(elem_t); free(ftype);
        *size = arr_n * elem_sz; *align = elem_align;
        return;
    }
    int64_t psz;
    if (prim_size(ftype, &psz)) {
        *size = psz; *align = psz <= 8 ? psz : 8;
        free(ftype);
        return;
    }
    if (struct_table_get(ftype)) {
        StructLayoutEntry *layout;
        compute_struct_layout(ftype, &layout);
        *size = layout->total_size; *align = 8;
        free(ftype);
        return;
    }
    *size = 8; *align = 8;
    free(ftype);
}

static void compute_struct_layout(const char *struct_name, StructLayoutEntry **out) {
    StructLayoutEntry *existing = struct_layouts_get(struct_name);
    if (existing) { *out = existing; return; }
    StructDefEntry *sd = struct_table_get(struct_name);
    StructLayoutEntry *entry = struct_layouts_upsert(struct_name); /* pre-seed: total_size=0, no offsets yet */
    int64_t offset = 0, max_align = 1;
    if (sd) {
        for (size_t i = 0; i < sd->nfields; i++) {
            int64_t sz, align;
            type_size_align(sd->fields[i].field_type, &sz, &align);
            if (align > 1) offset = (offset + align - 1) & ~(align - 1);
            layout_set_field(entry, sd->fields[i].field_name, offset);
            offset += sz;
            if (align > max_align) max_align = align;
        }
    }
    if (max_align > 1) offset = (offset + max_align - 1) & ~(max_align - 1);
    entry->total_size = offset;
    *out = entry;
}
static int64_t field_offset(const char *struct_name, const char *field_name) {
    char *sname = lstrip_at(struct_name);
    StructLayoutEntry *layout;
    compute_struct_layout(sname, &layout);
    free(sname);
    int64_t off;
    if (layout_get_field(layout, field_name, &off)) return off;
    return 0;
}
/* returns "" (not NULL) when unknown, matching Python's '' default */
static const char *field_type(const char *struct_name, const char *field_name) {
    char *sname = lstrip_at(struct_name);
    const char *r = struct_field_type_lookup(sname, field_name);
    free(sname);
    return r ? r : "";
}

static int elem_log2(const char *elem) {
    if (!strcmp(elem,"UINT8")||!strcmp(elem,"U8")||!strcmp(elem,"INT8")||!strcmp(elem,"S8")||!strcmp(elem,"BOOL")||!strcmp(elem,"CHAR")) return 0;
    if (!strcmp(elem,"UINT16")||!strcmp(elem,"U16")||!strcmp(elem,"INT16")||!strcmp(elem,"S16")) return 1;
    if (!strcmp(elem,"UINT32")||!strcmp(elem,"U32")||!strcmp(elem,"INT32")||!strcmp(elem,"S32")||!strcmp(elem,"FLOAT")) return 2;
    if (struct_table_get(elem)) {
        StructLayoutEntry *layout; compute_struct_layout(elem, &layout);
        int64_t total = layout->total_size;
        if (total > 0 && (total & (total - 1)) == 0) {
            int bits = 0; int64_t t = total; while (t > 1) { t >>= 1; bits++; }
            return bits;
        }
    }
    return 3;
}
static void struct_field_elem_stride(const char *struct_name, const char *field_name,
                                      const char *default_elem, char **elem_out, int *log2_out) {
    char *sname = lstrip_at(struct_name);
    const char *ftype = struct_field_type_lookup(sname, field_name);
    free(sname);
    char *elem;
    if (ftype && strchr(ftype, '[')) elem = xstrndup(ftype, (size_t)(strchr(ftype,'[') - ftype));
    else elem = xstrdup(default_elem);
    *elem_out = elem;
    *log2_out = elem_log2(elem);
}
static void global_array_elem_stride(const char *name, const char *default_elem, char **elem_out, int *log2_out) {
    const char *g = global_table_get(name);
    char *elem = xstrdup(g ? g : default_elem);
    *elem_out = elem;
    *log2_out = elem_log2(elem);
}

/* ---------------------------------------------------------------------------
 * _has_top_level / _split_binop / _operand_aarch64_type
 * ------------------------------------------------------------------------ */
static bool has_top_level(const char *s, const char *ch) {
    int paren = 0, bracket = 0;
    size_t n = strlen(s), chlen = strlen(ch);
    for (size_t i = 0; i < n; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '(') paren++;
        else if (c == ')') paren--;
        else if (c == '[') bracket++;
        else if (c == ']') bracket--;
        else if (paren == 0 && bracket == 0 && i + chlen <= n && memcmp(s+i, ch, chlen) == 0) return true;
    }
    return false;
}
/* Python's Unicode-aware isalnum()/isspace() for a single codepoint,
 * restricted to what can actually appear in a UAGL expression: ASCII, plus
 * the three UAGL glyphs that happen to be Unicode letters (Φ Ω ⁿ) -- see
 * build notes for the full glyph-by-glyph Unicode-category audit. */
static bool is_py_alnum_cp(int32_t cp) {
    if (cp < 128) return isalnum((int)cp) != 0;
    return cp == 0x03A6 || cp == 0x03A9 || cp == 0x207F;
}
static bool is_py_space_cp(int32_t cp) {
    if (cp < 128) return isspace((int)cp) != 0;
    return false;
}

static const char *BINOP_PRECEDENCE[6][3] = {
    {"|", NULL, NULL}, {"^", NULL, NULL}, {"&", NULL, NULL},
    {"<<", ">>", NULL}, {"+", "-", NULL}, {"*", "/", "%"},
};

static bool split_binop(const char *s_in, char **lhs_out, char **op_out, char **rhs_out) {
    char *s = strip_outer_parens(s_in);
    size_t n = strlen(s);
    int32_t *cps; size_t ncp;
    utf8_decode_codepoints((const unsigned char*)s, n, &cps, &ncp);
    size_t *boff = (size_t*)malloc((ncp + 1) * sizeof(size_t));
    { size_t bi = 0; for (size_t k = 0; k < ncp; k++) { boff[k] = bi; bi += utf8_char_len_at(s, n, bi); } boff[ncp] = n; }

    size_t call_start = ncp;
    {
        int paren = 0, bracket = 0;
        for (size_t i = 0; i < ncp; i++) {
            int32_t c = cps[i];
            if (c == '(') paren++;
            else if (c == ')') paren--;
            else if (c == '[') bracket++;
            else if (c == ']') bracket--;
            else if (paren == 0 && bracket == 0 && c == 0x25CB) {
                long j = (long)i - 1;
                while (j >= 0 && is_py_space_cp(cps[j])) j--;
                while (j >= 0 && (is_py_alnum_cp(cps[j]) || cps[j] == '_')) j--;
                call_start = (size_t)(j + 1);
                break;
            }
        }
    }

    bool found = false;
    char *lhs = NULL, *op = NULL, *rhs = NULL;
    for (int pc = 0; pc < 6 && !found; pc++) {
        int paren = 0, bracket = 0;
        long i = (long)call_start - 1;
        while (i >= 0 && !found) {
            int32_t c = cps[i];
            if (c == ')') paren++;
            else if (c == '(') paren--;
            else if (c == ']') bracket++;
            else if (c == '[') bracket--;
            else if (paren == 0 && bracket == 0) {
                for (int oi = 0; oi < 3 && BINOP_PRECEDENCE[pc][oi]; oi++) {
                    const char *opstr = BINOP_PRECEDENCE[pc][oi];
                    int L = (int)strlen(opstr); /* all ops are pure ASCII: 1 codepoint per byte */
                    if (i - L + 1 >= 0) {
                        bool match = true;
                        for (int k = 0; k < L; k++) if (cps[i-L+1+k] != (int32_t)(unsigned char)opstr[k]) { match = false; break; }
                        if (match) {
                            char *lhs_raw = xstrndup(s, boff[(size_t)(i-L+1)]);
                            char *rhs_raw = xstrndup(s + boff[(size_t)(i+1)], n - boff[(size_t)(i+1)]);
                            char *lhs_s = py_strip(lhs_raw), *rhs_s = py_strip(rhs_raw);
                            free(lhs_raw); free(rhs_raw);
                            if (lhs_s[0] != 0 && rhs_s[0] != 0) {
                                lhs = lhs_s; rhs = rhs_s; op = xstrdup(opstr);
                                found = true;
                                break;
                            }
                            free(lhs_s); free(rhs_s);
                        }
                    }
                }
            }
            i--;
        }
    }
    free(cps); free(boff); free(s);
    if (found) { *lhs_out = lhs; *op_out = op; *rhs_out = rhs; return true; }
    return false;
}

/* ---------------------------------------------------------------------------
 * _aarch64_addsub_imm_lines / _fp_ldr_lines / _fp_str_lines / _decode_uagl_string
 * ------------------------------------------------------------------------ */
static void aarch64_addsub_imm_lines(StrVec *out, const char *op, const char *dst, const char *src,
                                      int64_t imm, const char *comment) {
    if (imm == 0) {
        if (strcmp(dst, src) == 0) return;
        sv_push_fmt(out, "\tMOV\t%s, %s\t%s // imm=0 " G_RIGHTARROW " MOV", dst, src, comment);
        return;
    }
    int64_t high = imm & ~(int64_t)0xFFF;
    int64_t low = imm & 0xFFF;
    if (high == 0) {
        sv_push_fmt(out, "\t%s\t%s, %s, #%lld\t%s", op, dst, src, (long long)low, comment);
        return;
    }
    if ((high >> 12) <= 0xFFF) {
        sv_push_fmt(out, "\t%s\t%s, %s, #%lld, LSL #12\t%s", op, dst, src, (long long)(high >> 12), comment);
        if (low) sv_push_fmt(out, "\t%s\t%s, %s, #%lld", op, dst, dst, (long long)low);
        return;
    }
    sv_push_fmt(out, "\tMOVZ\tX9, #%lld", (long long)(imm & 0xFFFF));
    if ((imm >> 16) & 0xFFFF) sv_push_fmt(out, "\tMOVK\tX9, #%lld, LSL #16", (long long)((imm >> 16) & 0xFFFF));
    if ((imm >> 32) & 0xFFFF) sv_push_fmt(out, "\tMOVK\tX9, #%lld, LSL #32", (long long)((imm >> 32) & 0xFFFF));
    sv_push_fmt(out, "\t%s\t%s, %s, X9\t%s", op, dst, src, comment);
}
/* dead code in the original (never called) -- ported for completeness only */
static void fp_ldr_lines(StrVec *out, const char *dst_reg, int64_t off, const char *comment) {
    if (0 <= off && off <= 32760 && off % 8 == 0) { sv_push_fmt(out, "\tLDR\t%s, [X29, #%lld]\t%s", dst_reg, (long long)off, comment); return; }
    char *c2 = xsprintf("// big-off addr (%lld)", (long long)off);
    aarch64_addsub_imm_lines(out, "ADD", "X16", "X29", off, c2);
    free(c2);
    sv_push_fmt(out, "\tLDR\t%s, [X16]\t%s", dst_reg, comment);
}
static void fp_str_lines(StrVec *out, const char *src_reg, int64_t off, const char *comment) {
    if (0 <= off && off <= 32760 && off % 8 == 0) { sv_push_fmt(out, "\tSTR\t%s, [X29, #%lld]\t%s", src_reg, (long long)off, comment); return; }
    char *c2 = xsprintf("// big-off addr (%lld)", (long long)off);
    aarch64_addsub_imm_lines(out, "ADD", "X16", "X29", off, c2);
    free(c2);
    sv_push_fmt(out, "\tSTR\t%s, [X16]\t%s", src_reg, comment);
}

static bool py_int_parse_base16_2char(const char *two, int *out) {
    char *s = py_strip(two);
    size_t n = strlen(s), i = 0;
    bool neg = false;
    if (i < n && (s[i]=='+'||s[i]=='-')) { neg = s[i]=='-'; i++; }
    if (i+1 < n && s[i]=='0' && (s[i+1]=='x'||s[i+1]=='X')) i += 2;
    if (i >= n) { free(s); return false; }
    if (!digits_ok_with_underscores2(s+i, n-i, isdig_hex, true)) { free(s); return false; }
    long val = strtol(s+i, NULL, 16);
    *out = (int)(neg ? -val : val);
    free(s);
    return true;
}
static void decode_uagl_string_n(const char *raw, size_t n, Buf *out) {
    buf_init(out);
    size_t i = 0;
    while (i < n) {
        unsigned char c = (unsigned char)raw[i];
        if (c == '\\' && i + 1 < n) {
            unsigned char esc = (unsigned char)raw[i+1];
            if (esc=='n') { buf_append_char(out, 0x0a); i += 2; }
            else if (esc=='r') { buf_append_char(out, 0x0d); i += 2; }
            else if (esc=='t') { buf_append_char(out, 0x09); i += 2; }
            else if (esc=='\\') { buf_append_char(out, 0x5c); i += 2; }
            else if (esc=='"') { buf_append_char(out, 0x22); i += 2; }
            else if (esc=='\'') { buf_append_char(out, 0x27); i += 2; }
            else if (esc=='0') { buf_append_char(out, 0x00); i += 2; }
            else if (esc=='x' && i + 3 < n) {
                char two[3] = { raw[i+2], raw[i+3], 0 };
                int v;
                if (py_int_parse_base16_2char(two, &v)) { buf_append_char(out, (char)v); i += 4; }
                else { buf_append_char(out, (char)c); i += 1; }
            } else { buf_append_char(out, (char)c); i += 1; }
        } else { buf_append_char(out, (char)c); i += 1; }
    }
}
static void decode_uagl_string(const char *raw, Buf *out) {
    decode_uagl_string_n(raw, strlen(raw), out);
}

/* ---------------------------------------------------------------------------
 * Forward declarations for the mutually-recursive expression codegen.
 * ------------------------------------------------------------------------ */
static void emit_load_value(const char *val_in, const char *reg, FuncState *state, StrVec *out, const char *result_type);
static void emit_call(const char *func, const char *args_raw, FuncState *state, StrVec *out);

static void emit_struct_base_addr(const char *name, const char *declared_type, const char *reg, FuncState *state, StrVec *out) {
    bool is_pointer = str_starts_with(declared_type, "@") || strcmp(declared_type, "PTR") == 0;
    int64_t off; bool has_off = state && funcstate_offset_of(state, name, &off);
    if (has_off && !is_pointer) {
        char *c = xsprintf("// &%s", name);
        aarch64_addsub_imm_lines(out, "ADD", reg, "X29", off, c);
        free(c);
        return;
    }
    if (global_table_get(name) && !is_pointer) {
        sv_push_fmt(out, "\tADRP\t%s, %s", reg, name);
        sv_push_fmt(out, "\tADD\t%s, %s, :lo12:%s\t// &%s (global)", reg, reg, name, name);
        return;
    }
    emit_load_value(name, reg, state, out, "UINT64");
}

/* ---------------------------------------------------------------------------
 * Small regex-shape matchers reused by _operand_aarch64_type and
 * emit_load_value.
 * ------------------------------------------------------------------------ */
/* ^(\w+)\s*─\s*△\s*(\w+)\s*\[([^\]]+)\]$ */
static bool match_struct_field_subscript(const char *s, char **obj, char **field, char **idx) {
    size_t n = strlen(s);
    size_t os, oe;
    if (!capture_word_run(s, n, 0, &os, &oe)) return false;
    size_t p = skip_ws(s, n, oe);
    p = expect_lit(s, n, p, G_DASH); if (p == (size_t)-1) return false;
    p = skip_ws(s, n, p);
    p = expect_lit(s, n, p, G_TRIANGLE_UP); if (p == (size_t)-1) return false;
    p = skip_ws(s, n, p);
    size_t fs, fe;
    if (!capture_word_run(s, n, p, &fs, &fe)) return false;
    size_t q = skip_ws(s, n, fe);
    if (!(q < n && s[q] == '[')) return false;
    q++;
    size_t idx_s = q;
    while (q < n && s[q] != ']') q++;
    if (q == idx_s || q >= n) return false;
    size_t idx_e = q; q++;
    if (q != n) return false;
    *obj = xstrndup(s+os, oe-os); *field = xstrndup(s+fs, fe-fs); *idx = xstrndup(s+idx_s, idx_e-idx_s);
    return true;
}
/* ^(\w+)\s*─\s*△\s*(\w+)$ */
static bool match_struct_field(const char *s, char **obj, char **field) {
    size_t n = strlen(s);
    size_t os, oe;
    if (!capture_word_run(s, n, 0, &os, &oe)) return false;
    size_t p = skip_ws(s, n, oe);
    p = expect_lit(s, n, p, G_DASH); if (p == (size_t)-1) return false;
    p = skip_ws(s, n, p);
    p = expect_lit(s, n, p, G_TRIANGLE_UP); if (p == (size_t)-1) return false;
    p = skip_ws(s, n, p);
    size_t fs, fe;
    if (!capture_word_run(s, n, p, &fs, &fe)) return false;
    if (fe != n) return false;
    *obj = xstrndup(s+os, oe-os); *field = xstrndup(s+fs, fe-fs);
    return true;
}
/* ^(\w+)\[([^\]]+)\]$  (no whitespace allowed before '[') */
static bool match_array_subscript(const char *s, char **name, char **idx) {
    size_t n = strlen(s);
    size_t ns, ne;
    if (!capture_word_run(s, n, 0, &ns, &ne)) return false;
    if (!(ne < n && s[ne] == '[')) return false;
    size_t p = ne + 1, idx_s = p;
    while (p < n && s[p] != ']') p++;
    if (p == idx_s || p >= n) return false;
    size_t idx_e = p; p++;
    if (p != n) return false;
    *name = xstrndup(s+ns, ne-ns); *idx = xstrndup(s+idx_s, idx_e-idx_s);
    return true;
}
static bool match_bare_identifier(const char *s) {
    size_t n = strlen(s);
    if (n == 0) return false;
    if (!(isalpha((unsigned char)s[0]) || s[0]=='_')) return false;
    for (size_t i = 1; i < n; i++) if (!is_word_char((unsigned char)s[i])) return false;
    return true;
}
/* returns index of first '[' or (size_t)-1 */
static long index_of_char(const char *s, char c) {
    const char *p = strchr(s, c);
    return p ? (long)(p - s) : -1;
}

static char *operand_aarch64_type(const char *operand_in, FuncState *state) {
    char *operand = py_strip(operand_in);
    while (1) {
        size_t n = strlen(operand);
        if (!(n >= 2 && operand[0]=='(' && operand[n-1]==')')) break;
        char *inner = xstrndup(operand+1, n-2);
        bool has_space = has_top_level(inner, " ");
        free(inner);
        if (!has_space) break;
        char *stripped = strip_outer_parens(operand);
        if (strcmp(stripped, operand) == 0) { free(stripped); break; }
        free(operand);
        operand = stripped;
    }
    if (state) {
        for (size_t i = 0; i < state->nparams; i++) {
            if (strcmp(state->param_names[i], operand) == 0) { char *r = xstrdup(state->param_types[i]); free(operand); return r; }
        }
        int64_t tmp;
        if (funcstate_offset_of(state, operand, &tmp)) { char *r = xstrdup(funcstate_type_of(state, operand)); free(operand); return r; }
    }
    char *obj, *field, *idx;
    if (match_struct_field_subscript(operand, &obj, &field, &idx)) {
        free(idx);
        char *obj_t = NULL;
        if (state) {
            for (size_t i = 0; i < state->nparams; i++)
                if (strcmp(state->param_names[i], obj) == 0) { obj_t = lstrip_at(state->param_types[i]); break; }
            int64_t tmp;
            if (!obj_t && funcstate_offset_of(state, obj, &tmp)) obj_t = lstrip_at(funcstate_type_of(state, obj));
        }
        if (!obj_t) { const char *g = global_table_get(obj); if (g) obj_t = lstrip_at(g); }
        free(obj);
        if (obj_t) {
            char *elem; int log2v;
            struct_field_elem_stride(obj_t, field, "INT32", &elem, &log2v);
            free(obj_t); free(field); free(operand);
            return elem;
        }
        free(field); free(operand);
        return xstrdup("UINT64");
    }
    if (match_struct_field(operand, &obj, &field)) {
        char *obj_t = NULL;
        if (state) {
            for (size_t i = 0; i < state->nparams; i++)
                if (strcmp(state->param_names[i], obj) == 0) { obj_t = lstrip_at(state->param_types[i]); break; }
            int64_t tmp;
            if (!obj_t && funcstate_offset_of(state, obj, &tmp)) obj_t = lstrip_at(funcstate_type_of(state, obj));
        }
        free(obj);
        if (obj_t) {
            const char *ftype = field_type(obj_t, field);
            free(obj_t); free(field);
            if (ftype[0] != 0) {
                long br = index_of_char(ftype, '[');
                char *r = br >= 0 ? xstrndup(ftype, (size_t)br) : xstrdup(ftype);
                free(operand);
                return r;
            }
            free(operand);
            return xstrdup("UINT64");
        }
        free(field); free(operand);
        return xstrdup("UINT64");
    }
    char *arrname, *aidx;
    if (match_array_subscript(operand, &arrname, &aidx)) {
        free(aidx);
        char *arr_t = NULL;
        int64_t tmp;
        if (state && funcstate_offset_of(state, arrname, &tmp)) arr_t = xstrdup(funcstate_type_of(state, arrname));
        if (!arr_t) { const char *g = global_table_get(arrname); if (g) arr_t = xstrdup(g); }
        free(arrname);
        if (arr_t) {
            char *stripped = py_strip(arr_t); free(arr_t);
            char *result;
            if (stripped[0] == '@') result = xstrdup(stripped + 1);
            else {
                long br = index_of_char(stripped, '[');
                result = br >= 0 ? xstrndup(stripped, (size_t)br) : xstrdup(stripped);
            }
            free(stripped); free(operand);
            return result;
        }
    }
    if (match_bare_identifier(operand)) {
        const char *g = global_table_get(operand);
        if (g) { char *r = xstrdup(g); free(operand); return r; }
    }
    free(operand);
    return xstrdup("UINT64");
}

/* ---------------------------------------------------------------------------
 * emit_load_value support helpers
 * ------------------------------------------------------------------------ */
static char *reg_w_variant(const char *reg) {
    if (str_starts_with(reg, "X")) return xsprintf("W%s", reg + 1);
    return xstrdup(reg);
}
static bool is_byte_type(const char *t) {
    return !strcmp(t,"UINT8")||!strcmp(t,"U8")||!strcmp(t,"INT8")||!strcmp(t,"S8")||!strcmp(t,"BOOL")||!strcmp(t,"CHAR");
}
/* The two string-literal-initializer call sites (global + local array decl)
 * check membership in ('U8','UINT8','CHAR','INT8','I8','BOOL') in the actual
 * script -- I8, not S8, unlike every other one of the ~10 other byte-type
 * checks throughout the file (array subscript, struct field, etc.), which
 * all use S8. This looks like an inadvertent inconsistency in the original
 * (I8 isn't used as a byte-type marker anywhere else), but it's real,
 * observable behavior: an array declared with element type literally "I8"
 * gets recognized as a byte array for string-literal init purposes but NOT
 * for subscript load/store (which would fall through to a wider/pointer-
 * sized access instead). Preserved exactly rather than unified away. */
static bool is_byte_type_for_string_init(const char *t) {
    return !strcmp(t,"U8")||!strcmp(t,"UINT8")||!strcmp(t,"CHAR")||!strcmp(t,"INT8")||!strcmp(t,"I8")||!strcmp(t,"BOOL");
}
static bool is_int32_type(const char *t) { return !strcmp(t,"INT32")||!strcmp(t,"S32"); }
static bool is_uint32_type(const char *t) { return !strcmp(t,"UINT32")||!strcmp(t,"U32"); }
static bool is_uint32_or_float_type(const char *t) { return is_uint32_type(t) || !strcmp(t,"FLOAT"); }

/* ^(.+?)\s*─\s*─\s*(.+)$  -- non-greedy lhs (>=1 char), greedy rhs (>=1 char) */
static bool match_double_dash_add(const char *val, char **lhs_out, char **rhs_out) {
    size_t n = strlen(val);
    for (size_t i = 1; i <= n; i++) {
        size_t j = skip_ws(val, n, i);
        size_t after1 = expect_lit(val, n, j, G_DASH);
        if (after1 == (size_t)-1) continue;
        size_t k = skip_ws(val, n, after1);
        size_t after2 = expect_lit(val, n, k, G_DASH);
        if (after2 == (size_t)-1) continue;
        size_t m = skip_ws(val, n, after2);
        if (m >= n) continue;
        char *lhs_raw = xstrndup(val, i);
        char *rhs_raw = xstrndup(val + m, n - m);
        *lhs_out = py_strip(lhs_raw); *rhs_out = py_strip(rhs_raw);
        free(lhs_raw); free(rhs_raw);
        return true;
    }
    return false;
}
/* ^-?\d+$ */
static bool match_plain_maybe_neg_int(const char *s) {
    size_t n = strlen(s), i = 0;
    if (i < n && s[i] == '-') i++;
    if (i >= n) return false;
    for (; i < n; i++) if (!is_digit_char((unsigned char)s[i])) return false;
    return true;
}
/* ^(\w+)((?:\s*─\s*△\s*\w+)+)(?:\s*\[([^\]]+)\])?$
 * Captures: obj, list-of-field-names (via repeated group), optional idx. */
static bool match_multilevel_field(const char *s, char **obj_out, char ***fields_out, size_t *nfields_out, char **idx_out) {
    size_t n = strlen(s);
    size_t os, oe;
    if (!capture_word_run(s, n, 0, &os, &oe)) return false;
    StrVec fields; sv_init(&fields);
    size_t p = oe;
    while (1) {
        size_t save = p;
        size_t q = skip_ws(s, n, p);
        q = expect_lit(s, n, q, G_DASH);
        if (q == (size_t)-1) { p = save; break; }
        q = skip_ws(s, n, q);
        q = expect_lit(s, n, q, G_TRIANGLE_UP);
        if (q == (size_t)-1) { p = save; break; }
        q = skip_ws(s, n, q);
        size_t fs, fe;
        if (!capture_word_run(s, n, q, &fs, &fe)) { p = save; break; }
        sv_push_owned(&fields, xstrndup(s+fs, fe-fs));
        p = fe;
    }
    if (fields.count == 0) { sv_free(&fields); return false; } /* needs >=1 repetition */
    char *idx = NULL;
    size_t q2 = skip_ws(s, n, p);
    bool bracket_ok = false;
    if (q2 < n && s[q2] == '[') {
        size_t r = q2 + 1, idx_s = r;
        while (r < n && s[r] != ']') r++;
        if (r > idx_s && r < n) {
            size_t idx_e = r; r++;
            if (r == n) { idx = xstrndup(s + idx_s, idx_e - idx_s); bracket_ok = true; }
        }
    }
    if (!bracket_ok) {
        /* optional group backtracks to zero-width: $ must land right after
         * the last field capture, with no whitespace tolerance. */
        if (p != n) { sv_free(&fields); return false; }
        idx = NULL;
    }
    *obj_out = xstrndup(s+os, oe-os);
    *fields_out = fields.items; *nfields_out = fields.count;
    *idx_out = idx;
    return true;
}

/* ---------------------------------------------------------------------------
 * emit_load_value -- the expression compiler. Case numbering in comments
 * matches the original docstring/comments exactly.
 * ------------------------------------------------------------------------ */
static void emit_load_value(const char *val_in, const char *reg, FuncState *state, StrVec *out, const char *result_type) {
    char *val0 = py_strip(val_in);
    size_t vn = strlen(val0);
    size_t dlen = strlen(G_DIAMOND);
    while (vn >= dlen && memcmp(val0 + vn - dlen, G_DIAMOND, dlen) == 0) vn -= dlen;
    char *val1 = xstrndup(val0, vn);
    free(val0);
    char *val = py_strip(val1);
    free(val1);

    if (val[0] == 0) { sv_push_fmt(out, "\tMOV\t%s, XZR", reg); free(val); return; }

    /* 1. Immediate integer (decimal, hex 0x…, binary 0b…) */
    {
        size_t n = strlen(val), p = 0;
        bool neg = false;
        if (p < n && val[p] == '-') { neg = true; p++; }
        size_t body_start = p;
        bool matched_body = false;
        if (p + 1 < n && val[p] == '0' && (val[p+1] == 'x' || val[p+1] == 'X')) {
            size_t q = p + 2, ds = q;
            while (q < n && isxdigit((unsigned char)val[q])) q++;
            matched_body = (q > ds && q == n);
        } else if (p + 1 < n && val[p] == '0' && (val[p+1] == 'b' || val[p+1] == 'B')) {
            size_t q = p + 2, ds = q;
            while (q < n && (val[q]=='0'||val[q]=='1')) q++;
            matched_body = (q > ds && q == n);
        } else {
            size_t q = p, ds = q;
            while (q < n && is_digit_char((unsigned char)val[q])) q++;
            matched_body = (q > ds && q == n);
        }
        if (matched_body) {
            char *digits = xstrndup(val + body_start, n - body_start);
            int64_t nn;
            if (!py_int_parse_base0(digits, &nn)) {
                fatal("ValueError: invalid literal for int() with base 0: '%s'", digits);
            }
            free(digits);
            if (neg) nn = (int64_t)((uint64_t)0 - (uint64_t)nn);
            if (nn == 0) {
                sv_push_fmt(out, "\tMOV\t%s, XZR", reg);
            } else if (0 <= nn && nn <= 0xFFFF) {
                sv_push_fmt(out, "\tMOV\t%s, #%lld", reg, (long long)nn);
            } else if (neg && -0x8000 <= nn && nn < 0) { /* FIX: only true negatives; U64 >= 2^63 wraps negative */
                uint64_t un = (uint64_t)nn;
                sv_push_fmt(out, "\tMOVN\t%s, #%llu", reg, (unsigned long long)((~un) & 0xFFFF));
            } else {
                uint64_t un = (uint64_t)nn;
                sv_push_fmt(out, "\tMOVZ\t%s, #%llu", reg, (unsigned long long)(un & 0xFFFF));
                if ((un >> 16) & 0xFFFF) sv_push_fmt(out, "\tMOVK\t%s, #%llu, LSL #16", reg, (unsigned long long)((un >> 16) & 0xFFFF));
                /* Preserve every nonzero 16-bit part, including sign-extension
                 * bits of negative immediates outside the small MOVN case. */
                if ((un >> 32) & 0xFFFF) sv_push_fmt(out, "\tMOVK\t%s, #%llu, LSL #32", reg, (unsigned long long)((un >> 32) & 0xFFFF));
                if ((un >> 48) & 0xFFFF) sv_push_fmt(out, "\tMOVK\t%s, #%llu, LSL #48", reg, (unsigned long long)((un >> 48) & 0xFFFF));
            }
            free(val);
            return;
        }
    }

    /* 2. Named zero/null/bool */
    if (!strcmp(val,"0") || !strcmp(val,"NULL") || !strcmp(val,"false") || !strcmp(val,"VOID")) {
        sv_push_fmt(out, "\tMOV\t%s, XZR", reg); free(val); return;
    }
    if (!strcmp(val,"1") || !strcmp(val,"true")) {
        sv_push_fmt(out, "\tMOV\t%s, #1", reg); free(val); return;
    }

    /* 3. UAGL ─ ─ (add/increment) */
    {
        char *lhs_e, *rhs_e;
        if (match_double_dash_add(val, &lhs_e, &rhs_e)) {
            char *lt = operand_aarch64_type(lhs_e, state);
            emit_load_value(lhs_e, "X9", state, out, lt);
            free(lt);
            sv_push(out, "\tSTR\tX9, [SP, #-16]!");
            char *rt = operand_aarch64_type(rhs_e, state);
            emit_load_value(rhs_e, "X10", state, out, rt);
            free(rt);
            sv_push(out, "\tLDR\tX9, [SP], #16");
            sv_push_fmt(out, "\tADD\t%s, X9, X10", reg);
            free(lhs_e); free(rhs_e); free(val);
            return;
        }
    }

    /* 4. Outer parens — strip and recurse */
    if (vn = strlen(val), vn >= 2 && val[0]=='(' && val[vn-1]==')') {
        char *stripped = strip_outer_parens(val);
        if (strcmp(stripped, val) != 0) {
            emit_load_value(stripped, reg, state, out, result_type);
            free(stripped); free(val);
            return;
        }
        free(stripped);
    }

    /* 5. Array subscript: arr[idx_expr] */
    {
        char *arr_name, *idx_raw;
        if (match_array_subscript(val, &arr_name, &idx_raw)) {
            char *idx_expr = py_strip(idx_raw); free(idx_raw);
            if (!strcmp(arr_name, "mem")) {
                emit_load_value(idx_expr, "X10", state, out, "UINT64");
                char *wreg = reg_w_variant(reg);
                sv_push_fmt(out, "\tLDR\t%s, [X10]\t// mem[addr] MMIO read 32-bit", wreg);
                free(wreg); free(arr_name); free(idx_expr); free(val);
                return;
            }
            emit_load_value(idx_expr, "X10", state, out, "UINT64");
            int64_t off; bool has_off = state && funcstate_offset_of(state, arr_name, &off);
            if (has_off) {
                const char *arr_type = funcstate_type_of(state, arr_name);
                if (str_starts_with(arr_type, "@") || !strcmp(arr_type,"PTR")) {
                    sv_push_fmt(out, "\tLDR\tX11, [X29, #%lld]\t// load ptr %s", (long long)off, arr_name);
                } else {
                    aarch64_addsub_imm_lines(out, "ADD", "X11", "X29", off, "");
                }
            } else {
                sv_push_fmt(out, "\tADRP\tX11, %s", arr_name);
                sv_push_fmt(out, "\tADD\tX11, X11, :lo12:%s", arr_name);
            }
            char *elem_t;
            if (has_off) {
                const char *tname = funcstate_type_of(state, arr_name);
                if (str_starts_with(tname, "@")) elem_t = xstrdup(tname+1);
                else { long br = index_of_char(tname,'['); elem_t = br>=0 ? xstrndup(tname,(size_t)br) : xstrdup(tname); }
            } else {
                int log2v; global_array_elem_stride(arr_name, "INT32", &elem_t, &log2v);
            }
            char *wreg = reg_w_variant(reg);
            if (is_byte_type(elem_t)) {
                sv_push_fmt(out, "\tLDRB\t%s, [X11, X10]\t// %s[idx] byte", wreg, arr_name);
            } else if (is_int32_type(elem_t)) {
                sv_push_fmt(out, "\tLDRSW\t%s, [X11, X10, LSL #2]\t// %s[idx] INT32", reg, arr_name);
            } else if (is_uint32_type(elem_t)) {
                sv_push_fmt(out, "\tLDR\t%s, [X11, X10, LSL #2]\t// %s[idx] U32", wreg, arr_name);
            } else {
                sv_push_fmt(out, "\tLDR\t%s, [X11, X10, LSL #3]\t// %s[idx] 8B", reg, arr_name);
            }
            free(wreg); free(elem_t); free(arr_name); free(idx_expr); free(val);
            return;
        }
    }

    /* 5b. Unary minus prefix: -expr → load expr, NEG it */
    if (val[0] == '-' && !match_plain_maybe_neg_int(val)) {
        char *inner = py_strip(val + 1);
        if (inner[0] != 0) {
            emit_load_value(inner, reg, state, out, result_type);
            sv_push_fmt(out, "\tNEG\t%s, %s", reg, reg);
            free(inner); free(val);
            return;
        }
        free(inner);
    }

    /* 5b'. Bitwise NOT prefix: ~expr → load expr, MVN */
    if (val[0] == '~') {
        char *inner = py_strip(val + 1);
        if (inner[0] != 0) {
            emit_load_value(inner, reg, state, out, result_type);
            sv_push_fmt(out, "\tMVN\t%s, %s", reg, reg);
            free(inner); free(val);
            return;
        }
        free(inner);
    }

    /* 5c. Address-of: &var / &arr[idx] / &obj ─ △ field / &obj ─ △ field[idx] */
    if (val[0] == '&') {
        char *inner = py_strip(val + 1);
        if (match_bare_identifier(inner)) {
            int64_t off;
            if (state && funcstate_offset_of(state, inner, &off)) {
                aarch64_addsub_imm_lines(out, "ADD", reg, "X29", off, "");
            } else {
                sv_push_fmt(out, "\tADRP\t%s, %s", reg, inner);
                sv_push_fmt(out, "\tADD\t%s, %s, :lo12:%s", reg, reg, inner);
            }
            free(inner); free(val);
            return;
        }
        char *arr, *idx_raw;
        if (match_array_subscript(inner, &arr, &idx_raw)) {
            char *idx = py_strip(idx_raw); free(idx_raw);
            emit_load_value(idx, "X10", state, out, "UINT64");
            int64_t off; char *elem_t;
            if (state && funcstate_offset_of(state, arr, &off)) {
                const char *arr_type = funcstate_type_of(state, arr);
                if (str_starts_with(arr_type,"@") || !strcmp(arr_type,"PTR")) {
                    sv_push_fmt(out, "\tLDR\t%s, [X29, #%lld]\t// load ptr %s", reg, (long long)off, arr);
                    elem_t = str_starts_with(arr_type,"@") ? xstrdup(arr_type+1) : xstrdup("UINT8");
                } else {
                    aarch64_addsub_imm_lines(out, "ADD", reg, "X29", off, "");
                    long br = index_of_char(arr_type, '[');
                    elem_t = br>=0 ? xstrndup(arr_type,(size_t)br) : xstrdup(arr_type);
                }
            } else {
                sv_push_fmt(out, "\tADRP\t%s, %s", reg, arr);
                sv_push_fmt(out, "\tADD\t%s, %s, :lo12:%s", reg, reg, arr);
                int log2v; global_array_elem_stride(arr, "INT32", &elem_t, &log2v);
            }
            int log2 = elem_log2(elem_t);
            if (log2 == 0) sv_push_fmt(out, "\tADD\t%s, %s, X10\t// &%s[idx] byte addr", reg, reg, arr);
            else sv_push_fmt(out, "\tADD\t%s, %s, X10, LSL #%d\t// &%s[idx] %s", reg, reg, log2, arr, elem_t);
            free(elem_t); free(arr); free(idx); free(inner); free(val);
            return;
        }
        char *obj, *field, *sub_idx;
        if (match_struct_field_subscript(inner, &obj, &field, &sub_idx)) {
            char *idx = py_strip(sub_idx); free(sub_idx);
            const char *obj_t = state ? funcstate_type_of(state, obj) : "@";
            char *elem; int log2;
            struct_field_elem_stride(obj_t, field, "INT32", &elem, &log2);
            int64_t f_off = field_offset(obj_t, field);
            emit_struct_base_addr(obj, obj_t, reg, state, out);
            if (f_off) {
                char *c = xsprintf("// .%s offset", field);
                aarch64_addsub_imm_lines(out, "ADD", reg, reg, f_off, c);
                free(c);
            }
            emit_load_value(idx, "X10", state, out, "UINT64");
            sv_push_fmt(out, "\tADD\t%s, %s, X10, LSL #%d\t// &.%s[idx] %s", reg, reg, log2, field, elem);
            free(elem); free(obj); free(field); free(idx); free(inner); free(val);
            return;
        }
        char *obj2, *field2;
        if (match_struct_field(inner, &obj2, &field2)) {
            const char *obj_t = state ? funcstate_type_of(state, obj2) : "@";
            int64_t f_off = field_offset(obj_t, field2);
            emit_struct_base_addr(obj2, obj_t, reg, state, out);
            if (f_off) {
                char *c = xsprintf("// &.%s", field2);
                aarch64_addsub_imm_lines(out, "ADD", reg, reg, f_off, c);
                free(c);
            } else {
                sv_push_fmt(out, "\t// &.%s  (offset 0)", field2);
            }
            free(obj2); free(field2); free(inner); free(val);
            return;
        }
        free(inner);
    }

    /* 5d. Struct field with subscript: obj ─ △ field[idx] */
    {
        char *obj, *field, *idx_raw;
        if (match_struct_field_subscript(val, &obj, &field, &idx_raw)) {
            char *idx = py_strip(idx_raw); free(idx_raw);
            const char *obj_t = state ? funcstate_type_of(state, obj) : "@";
            char *elem; int log2;
            struct_field_elem_stride(obj_t, field, "INT32", &elem, &log2);
            int64_t f_off = field_offset(obj_t, field);
            emit_struct_base_addr(obj, obj_t, "X11", state, out);
            if (f_off) {
                char *c = xsprintf("// .%s offset", field);
                aarch64_addsub_imm_lines(out, "ADD", "X11", "X11", f_off, c);
                free(c);
            }
            emit_load_value(idx, "X10", state, out, "UINT64");
            char *wreg = reg_w_variant(reg);
            if (is_byte_type(elem)) {
                sv_push_fmt(out, "\tLDRB\t%s, [X11, X10]\t// .%s[idx] byte", wreg, field);
            } else if (is_int32_type(elem)) {
                sv_push_fmt(out, "\tLDRSW\t%s, [X11, X10, LSL #%d]\t// .%s[idx] INT32", reg, log2, field);
            } else if (is_uint32_or_float_type(elem)) {
                sv_push_fmt(out, "\tLDR\t%s, [X11, X10, LSL #%d]\t// .%s[idx] U32", wreg, log2, field);
            } else if (log2 > 3) {
                sv_push_fmt(out, "\tADD\t%s, X11, X10, LSL #%d\t// &.%s[idx] %s (addr)", reg, log2, field, elem);
            } else {
                sv_push_fmt(out, "\tLDR\t%s, [X11, X10, LSL #%d]\t// .%s[idx] 8B", reg, log2, field);
            }
            free(wreg); free(elem); free(obj); free(field); free(idx); free(val);
            return;
        }
    }

    /* 6. Float literal — compare as integer bits */
    {
        char *endp = NULL;
        char *vstripped = py_strip(val);
        if (vstripped[0] != 0) {
            errno = 0;
            double f = strtod(vstripped, &endp);
            /* Python float(x): whole string must be consumed (after its own
             * internal whitespace stripping, already done via vstripped) */
            if (endp && *endp == 0 && endp != vstripped) {
                float f32 = (float)f;
                uint32_t bits; memcpy(&bits, &f32, 4);
                uint32_t lo16 = bits & 0xFFFF, hi16 = (bits >> 16) & 0xFFFF;
                char fbuf[64];
                py_repr_float_g(f, fbuf, sizeof(fbuf)); /* value as printed in the comment */
                sv_push_fmt(out, "\tMOVZ\tW9, #0x%04x  // float %s lo", lo16, fbuf);
                if (hi16) sv_push_fmt(out, "\tMOVK\tW9, #0x%04x, LSL #16  // float %s hi", hi16, fbuf);
                if (strcmp(reg,"X9") && strcmp(reg,"W9")) sv_push_fmt(out, "\tMOV\t%s, X9  // float %s", reg, fbuf);
                free(vstripped); free(val);
                return;
            }
        }
        free(vstripped);
    }

    /* 6b. Function call (must come before binary op) */
    if (has_top_level(val, G_CIRCLE)) {
        size_t n = strlen(val);
        size_t fs, fe;
        if (capture_word_run(val, n, 0, &fs, &fe)) {
            size_t p = skip_ws(val, n, fe);
            p = expect_lit(val, n, p, G_CIRCLE);
            if (p != (size_t)-1) {
                p = skip_ws(val, n, p);
                char *fname = xstrndup(val+fs, fe-fs);
                char *args = xstrndup(val+p, n-p);
                emit_call(fname, args, state, out);
                if (strcmp(reg, "X0")) sv_push_fmt(out, "\tMOV\t%s, X0", reg);
                free(fname); free(args); free(val);
                return;
            }
        }
    }

    /* 7. Binary operator (precedence-aware, paren-aware, register save/restore) */
    {
        char *lhs_e, *op, *rhs_e;
        if (split_binop(val, &lhs_e, &op, &rhs_e)) {
            char *lhs_t = operand_aarch64_type(lhs_e, state);
            char *rhs_t = operand_aarch64_type(rhs_e, state);
            emit_load_value(lhs_e, "X9", state, out, lhs_t);
            sv_push(out, "\tSTR\tX9, [SP, #-16]!");
            emit_load_value(rhs_e, "X10", state, out, rhs_t);
            sv_push(out, "\tLDR\tX9, [SP], #16");

            bool signed_op = str_starts_with(lhs_t, "INT") || str_starts_with(rhs_t, "INT") || str_starts_with(result_type, "INT");
            if (!strcmp(op, "*")) {
                static const char *narrow[] = {"INT32","UINT32","INT16","UINT16","INT8","UINT8","BOOL","CHAR","BYTE","S32","U32","S16","U16","S8","U8"};
                bool lhs_narrow = false, rhs_narrow = false;
                for (size_t k = 0; k < sizeof(narrow)/sizeof(narrow[0]); k++) {
                    if (!strcmp(lhs_t, narrow[k])) lhs_narrow = true;
                    if (!strcmp(rhs_t, narrow[k])) rhs_narrow = true;
                }
                bool result_64 = !strcmp(result_type,"INT64")||!strcmp(result_type,"UINT64")||!strcmp(result_type,"S64")||!strcmp(result_type,"U64");
                if (result_64 && lhs_narrow && rhs_narrow) {
                    sv_push_fmt(out, "\t%s\t%s, W9, W10", signed_op ? "SMULL" : "UMULL", reg);
                } else {
                    sv_push_fmt(out, "\tMUL\t%s, X9, X10", reg);
                }
            } else if (!strcmp(op, "/")) {
                sv_push_fmt(out, "\t%s\t%s, X9, X10", signed_op ? "SDIV" : "UDIV", reg);
            } else if (!strcmp(op, "%")) {
                const char *div = signed_op ? "SDIV" : "UDIV";
                sv_push_fmt(out, "\t%s\tX11, X9, X10", div);
                sv_push_fmt(out, "\tMSUB\t%s, X11, X10, X9", reg);
            } else if (!strcmp(op, "<<")) {
                sv_push_fmt(out, "\tLSL\t%s, X9, X10", reg);
            } else if (!strcmp(op, ">>")) {
                sv_push_fmt(out, "\t%s\t%s, X9, X10", signed_op ? "ASR" : "LSR", reg);
            } else {
                const char *asmop = "ADD";
                if (!strcmp(op,"+")) asmop = "ADD"; else if (!strcmp(op,"-")) asmop = "SUB";
                else if (!strcmp(op,"&")) asmop = "AND"; else if (!strcmp(op,"|")) asmop = "ORR";
                else if (!strcmp(op,"^")) asmop = "EOR";
                sv_push_fmt(out, "\t%s\t%s, X9, X10", asmop, reg);
            }
            free(lhs_t); free(rhs_t); free(lhs_e); free(op); free(rhs_e); free(val);
            return;
        }
    }

    /* 7 (second): multi-level field access obj ─ △ f1 [─ △ f2 …] [idx] */
    {
        char *obj; char **fields; size_t nfields; char *idx_raw;
        if (match_multilevel_field(val, &obj, &fields, &nfields, &idx_raw)) {
            const char *obj_t0 = state ? funcstate_type_of(state, obj) : "@";
            char *cur_t = lstrip_at(obj_t0);
            { char *cs = py_strip(cur_t); free(cur_t); cur_t = cs; }
            { long br = index_of_char(cur_t, '['); if (br >= 0) { char *t2 = xstrndup(cur_t,(size_t)br); free(cur_t); cur_t = t2; } }
            emit_struct_base_addr(obj, obj_t0, reg, state, out);
            char *leaf_t = xstrdup(cur_t);
            for (size_t fi = 0; fi < nfields; fi++) {
                int64_t f_off = field_offset(cur_t, fields[fi]);
                if (f_off) {
                    char *c = xsprintf("// .%s", fields[fi]);
                    aarch64_addsub_imm_lines(out, "ADD", reg, reg, f_off, c);
                    free(c);
                }
                const char *ftype = field_type(cur_t, fields[fi]);
                char *inner = lstrip_at(ftype);
                { char *is2 = py_strip(inner); free(inner); inner = is2; }
                { long br = index_of_char(inner, '['); if (br >= 0) { char *t2 = xstrndup(inner,(size_t)br); free(inner); inner = t2; } }
                free(cur_t); cur_t = xstrdup(inner);
                free(leaf_t); leaf_t = inner;
            }
            char *wreg = reg_w_variant(reg);
            if (idx_raw) {
                char *idx = py_strip(idx_raw);
                emit_load_value(idx, "X10", state, out, "UINT64");
                int log2 = elem_log2(leaf_t);
                if (is_byte_type(leaf_t)) sv_push_fmt(out, "\tLDRB\t%s, [%s, X10]", wreg, reg);
                else if (is_int32_type(leaf_t)) sv_push_fmt(out, "\tLDRSW\t%s, [%s, X10, LSL #%d]", reg, reg, log2);
                else if (is_uint32_or_float_type(leaf_t)) sv_push_fmt(out, "\tLDR\t%s, [%s, X10, LSL #%d]", wreg, reg, log2);
                else sv_push_fmt(out, "\tLDR\t%s, [%s, X10, LSL #%d]", reg, reg, log2);
                free(idx);
            } else {
                if (is_byte_type(leaf_t)) sv_push_fmt(out, "\tLDRB\t%s, [%s]", wreg, reg);
                else if (is_int32_type(leaf_t)) sv_push_fmt(out, "\tLDRSW\t%s, [%s]", reg, reg);
                else if (is_uint32_or_float_type(leaf_t)) sv_push_fmt(out, "\tLDR\t%s, [%s]", wreg, reg);
                else sv_push_fmt(out, "\tLDR\t%s, [%s]", reg, reg);
            }
            free(wreg); free(cur_t); free(leaf_t); free(obj);
            for (size_t fi = 0; fi < nfields; fi++) free(fields[fi]);
            free(fields);
            if (idx_raw) free(idx_raw);
            free(val);
            return;
        }
    }

    /* 8. Function call result: func ○ args  (see build notes: reachable in
     * principle, kept for exact fidelity even though case 6b already
     * intercepts every input this could match). */
    {
        size_t n = strlen(val), fs, fe;
        if (capture_word_run(val, n, 0, &fs, &fe)) {
            size_t p = skip_ws(val, n, fe);
            p = expect_lit(val, n, p, G_CIRCLE);
            if (p != (size_t)-1) {
                p = skip_ws(val, n, p);
                char *fname = xstrndup(val+fs, fe-fs);
                char *args = xstrndup(val+p, n-p);
                emit_call(fname, args, state, out);
                if (strcmp(reg, "X0")) sv_push_fmt(out, "\tMOV\t%s, X0", reg);
                free(fname); free(args); free(val);
                return;
            }
        }
    }

    /* 9. Local variable / parameter (unified: params spill to locals) */
    if (state) {
        int64_t off;
        if (funcstate_offset_of(state, val, &off)) {
            const char *ltype = funcstate_type_of(state, val);
            if ((!strcmp(ltype,"INT32") || !strcmp(ltype,"S32")) && str_starts_with(reg, "X")) {
                sv_push_fmt(out, "\tLDRSW\t%s, [X29, #%lld]\t// signed-load INT32 local", reg, (long long)off);
            } else {
                sv_push_fmt(out, "\tLDR\t%s, [X29, #%lld]", reg, (long long)off);
            }
            free(val);
            return;
        }
    }

    /* 11. Global symbol (ADRP + LDR) */
    if (match_bare_identifier(val)) {
        sv_push_fmt(out, "\tADRP\tX9, %s", val);
        sv_push_fmt(out, "\tADD\tX9, X9, :lo12:%s", val);
        sv_push_fmt(out, "\tLDR\t%s, [X9]", reg);
        free(val);
        return;
    }

    /* Fallback */
    sv_push_fmt(out, "\t// unresolved: %s", val);
    free(val);
}

/* ---------------------------------------------------------------------------
 * SYSREG_MAP / CMP_TO_BRANCH (every SYSREG_MAP value equals its key, so a
 * membership test suffices).
 * ------------------------------------------------------------------------ */
static bool is_known_sysreg(const char *name_upper) {
    static const char *names[] = {
        "MPIDR_EL1","CPACR_EL1","SCTLR_EL1","DAIF","VBAR_EL1","ELR_EL1","SPSR_EL1",
        "SP_EL0","SP_EL1","TTBR0_EL1","TTBR1_EL1","TCR_EL1","ESR_EL1","FAR_EL1",
        "TPIDR_EL0","TPIDR_EL1","CNTPCT_EL0","CNTP_CTL_EL0",
    };
    for (size_t i = 0; i < sizeof(names)/sizeof(names[0]); i++) if (!strcmp(names[i], name_upper)) return true;
    return false;
}
static char *str_upper(const char *s) {
    char *r = xstrdup(s);
    for (char *p = r; *p; p++) *p = (char)toupper((unsigned char)*p);
    return r;
}
static const char *cmp_to_branch(const char *op) {
    if (!strcmp(op, ">")) return "B.GT";
    if (!strcmp(op, "<")) return "B.LT";
    if (!strcmp(op, ">=")) return "B.GE";
    if (!strcmp(op, "<=")) return "B.LE";
    if (!strcmp(op, G_TRIANGLE_UP)) return "B.EQ";
    if (!strcmp(op, G_NEQ_SLASH)) return "B.NE";
    if (!strcmp(op, G_LAND)) return "B.NE";
    if (!strcmp(op, G_LOR)) return "B.NE";
    return "B.NE";
}

/* ---------------------------------------------------------------------------
 * _split_call_args (corrected: a top-level ─ immediately followed by △,
 * after skipping whitespace, is a struct-field accessor, NOT an argument
 * separator -- e.g. "obj ─ △ field" stays as ONE argument) / emit_call /
 * emit_comparison / emit_scope
 * ------------------------------------------------------------------------ */
static StrVec split_call_args(const char *args_raw) {
    size_t n = strlen(args_raw);
    while (n > 0 && is_ascii_space((unsigned char)args_raw[n-1])) n--;
    size_t dlen = strlen(G_DIAMOND);
    while (n >= dlen && memcmp(args_raw + n - dlen, G_DIAMOND, dlen) == 0) n -= dlen;
    while (n > 0 && is_ascii_space((unsigned char)args_raw[n-1])) n--;
    char *args = xstrndup(args_raw, n);

    StrVec parts; sv_init(&parts);
    int paren = 0, bracket = 0;
    Buf cur; buf_init(&cur);
    size_t dashlen = strlen(G_DASH), trilen = strlen(G_TRIANGLE_UP);
    size_t i = 0;
    while (i < n) {
        unsigned char c = (unsigned char)args[i];
        if (c == '(') { paren++; buf_append_char(&cur, (char)c); i++; continue; }
        if (c == ')') { paren--; buf_append_char(&cur, (char)c); i++; continue; }
        if (c == '[') { bracket++; buf_append_char(&cur, (char)c); i++; continue; }
        if (c == ']') { bracket--; buf_append_char(&cur, (char)c); i++; continue; }
        if (paren == 0 && bracket == 0 && i + dashlen <= n && memcmp(args+i, G_DASH, dashlen) == 0) {
            size_t rest = skip_ws(args, n, i + dashlen);
            if (rest + trilen <= n && memcmp(args+rest, G_TRIANGLE_UP, trilen) == 0) {
                buf_append(&cur, G_DASH, dashlen);
                i += dashlen;
                continue;
            }
            char *piece = py_strip(cur.data ? cur.data : "");
            if (piece[0] != 0) sv_push_owned(&parts, piece); else free(piece);
            cur.len = 0; if (cur.data) cur.data[0] = 0;
            i += dashlen;
            continue;
        }
        buf_append_char(&cur, (char)c);
        i++;
    }
    char *last = py_strip(cur.data ? cur.data : "");
    if (last[0] != 0) sv_push_owned(&parts, last); else free(last);
    buf_free(&cur);
    free(args);
    return parts;
}

static void emit_call(const char *func, const char *args_raw, FuncState *state, StrVec *out) {
    StrVec args = split_call_args(args_raw);

    if (!strcmp(func, "__memcpy")) {
        if (args.count != 3) {
            sv_push_fmt(out, "\t// __memcpy expects (dst, src, n), got %zu args", args.count);
            sv_free(&args); return;
        }
        emit_load_value(args.items[0], "X0", state, out, "UINT64");
        emit_load_value(args.items[1], "X1", state, out, "UINT64");
        emit_load_value(args.items[2], "X2", state, out, "UINT64");
        char *tag = state ? funcstate_next_label(state, "memcpy") : xstrdup(".memcpy_tmp");
        sv_push_fmt(out, "%s_top:", tag);
        sv_push_fmt(out, "\tCBZ\tX2, %s_end", tag);
        sv_push(out, "\tLDRB\tW9, [X1], #1");
        sv_push(out, "\tSTRB\tW9, [X0], #1");
        sv_push(out, "\tSUB\tX2, X2, #1");
        sv_push_fmt(out, "\tB\t%s_top", tag);
        sv_push_fmt(out, "%s_end:", tag);
        free(tag); sv_free(&args);
        return;
    }
    if (!strcmp(func, "__asm__")) {
        char *a0s = args.count >= 1 ? py_strip(args.items[0]) : xstrdup("");
        if (args.count != 1 || !str_starts_with(a0s, "\"")) {
            /* Python: f"... got: {args}" formats the whole Python list repr;
             * reproduce that exact bracketed/quoted list rendering. */
            Buf listrepr; buf_init(&listrepr);
            buf_append_char(&listrepr, '[');
            for (size_t i = 0; i < args.count; i++) {
                if (i) buf_append_cstr(&listrepr, ", ");
                buf_append_char(&listrepr, '\'');
                buf_append_cstr(&listrepr, args.items[i]);
                buf_append_char(&listrepr, '\'');
            }
            buf_append_char(&listrepr, ']');
            sv_push_fmt(out, "\t// __asm__ expects single string literal, got: %s", listrepr.data);
            buf_free(&listrepr);
            free(a0s); sv_free(&args);
            return;
        }
        size_t alen = strlen(a0s);
        char *raw = xstrndup(a0s + 1, alen >= 2 ? alen - 2 : 0);
        free(a0s);
        Buf decoded; decode_uagl_string(raw, &decoded);
        free(raw);
        Buf sanitized; utf8_sanitize_replace((const unsigned char*)decoded.data, decoded.len, &sanitized);
        buf_free(&decoded);
        StrVec lines = split_lines(sanitized.data);
        buf_free(&sanitized);
        for (size_t i = 0; i < lines.count; i++) {
            char *ln = py_strip(lines.items[i]);
            if (ln[0] != 0) sv_push_fmt(out, "\t%s", ln);
            free(ln);
        }
        sv_free(&lines);
        sv_free(&args);
        return;
    }
    if (!strcmp(func, "__memset")) {
        if (args.count != 3) {
            sv_push_fmt(out, "\t// __memset expects (dst, byte_val, n), got %zu args", args.count);
            sv_free(&args); return;
        }
        emit_load_value(args.items[0], "X0", state, out, "UINT64");
        emit_load_value(args.items[1], "X9", state, out, "UINT64");
        emit_load_value(args.items[2], "X2", state, out, "UINT64");
        char *tag = state ? funcstate_next_label(state, "memset") : xstrdup(".memset_tmp");
        sv_push_fmt(out, "%s_top:", tag);
        sv_push_fmt(out, "\tCBZ\tX2, %s_end", tag);
        sv_push(out, "\tSTRB\tW9, [X0], #1");
        sv_push(out, "\tSUB\tX2, X2, #1");
        sv_push_fmt(out, "\tB\t%s_top", tag);
        sv_push_fmt(out, "%s_end:", tag);
        free(tag); sv_free(&args);
        return;
    }

    bool is_indirect = false;
    int64_t tmp_off;
    if (state && funcstate_offset_of(state, func, &tmp_off)) is_indirect = true;
    else if (global_table_get(func)) is_indirect = true;

    if (is_indirect) {
        emit_load_value(func, "X9", state, out, "UINT64");
        sv_push(out, "\tSTR\tX9, [SP, #-16]!\t// spill fn ptr across arg loads");
        for (size_t i = 0; i < args.count && i < 8; i++) {
            char reg[8]; snprintf(reg, sizeof(reg), "X%zu", i);
            emit_load_value(args.items[i], reg, state, out, "UINT64");
        }
        sv_push(out, "\tLDR\tX9, [SP], #16\t// reload fn ptr");
        sv_push_fmt(out, "\tBLR\tX9\t// indirect call via %s", func);
        sv_free(&args);
        return;
    }

    for (size_t i = 0; i < args.count && i < 8; i++) {
        char reg[8]; snprintf(reg, sizeof(reg), "X%zu", i);
        emit_load_value(args.items[i], reg, state, out, "UINT64");
    }
    if (!strcmp(func, "println")) sv_push(out, "\tBL\tuagl_println");
    else if (!strcmp(func, "print")) sv_push(out, "\tBL\tuagl_print");
    else sv_push_fmt(out, "\tBL\t%s", func);
    sv_free(&args);
}

static void emit_comparison(const char *cond, const char *true_label, FuncState *state, StrVec *out) {
    char *lhs, *op, *rhs;
    parse_condition(cond, &lhs, &op, &rhs);
    emit_load_value(lhs, "X9", state, out, "UINT64");
    if (!strcmp(rhs, "0") && (!strcmp(op, G_NEQ_SLASH) || !strcmp(op, "!="))) {
        sv_push_fmt(out, "\tCBNZ\tX9, %s", true_label);
        free(lhs); free(op); free(rhs);
        return;
    }
    if (!strcmp(rhs, "0") && (!strcmp(op, G_TRIANGLE_UP) || !strcmp(op, "=="))) {
        sv_push_fmt(out, "\tCBZ\tX9, %s", true_label);
        free(lhs); free(op); free(rhs);
        return;
    }
    emit_load_value(rhs, "X10", state, out, "UINT64");
    sv_push(out, "\tCMP\tX9, X10");
    sv_push_fmt(out, "\t%s\t%s", cmp_to_branch(op), true_label);
    free(lhs); free(op); free(rhs);
}

/* ^(\w+)\s*─\s*(\w+)$ */
static bool match_two_words_dash(const char *s, char **a, char **b) {
    size_t n = strlen(s);
    size_t as_, ae;
    if (!capture_word_run(s, n, 0, &as_, &ae)) return false;
    size_t p = skip_ws(s, n, ae);
    p = expect_lit(s, n, p, G_DASH);
    if (p == (size_t)-1) return false;
    p = skip_ws(s, n, p);
    size_t bs, be;
    if (!capture_word_run(s, n, p, &bs, &be)) return false;
    if (be != n) return false;
    *a = xstrndup(s+as_, ae-as_); *b = xstrndup(s+bs, be-bs);
    return true;
}
static void emit_scope(const char *args_in, FuncState *state, StrVec *out) {
    char *args = py_strip(args_in);
    char *dst, *sysreg;
    if (match_two_words_dash(args, &dst, &sysreg)) {
        char *sysreg_u = str_upper(sysreg);
        if (is_known_sysreg(sysreg_u)) {
            sv_push_fmt(out, "\tMRS\tX9, %s", sysreg_u);
            int64_t off; bool has_off = state && funcstate_offset_of(state, dst, &off);
            if (has_off && off != 0) {
                sv_push_fmt(out, "\tSTR\tX9, [X29, #%lld]", (long long)off);
            } else {
                sv_push_fmt(out, "\tMOV\tX0, X9\t// %s = %s", dst, sysreg);
            }
            free(sysreg_u); free(dst); free(sysreg); free(args);
            return;
        }
        free(sysreg_u);
        char *dst_u = str_upper(dst);
        if (is_known_sysreg(dst_u)) {
            emit_load_value(sysreg, "X9", state, out, "UINT64");
            sv_push_fmt(out, "\tMSR\t%s, X9", dst_u);
            free(dst_u); free(dst); free(sysreg); free(args);
            return;
        }
        free(dst_u); free(dst); free(sysreg);
    }
    if (match_bare_identifier(args)) {
        int64_t off; bool has_off = state && funcstate_offset_of(state, args, &off);
        if (has_off && off != 0) {
            sv_push_fmt(out, "\tLDR\tX9, [X29, #%lld]", (long long)off);
        } else {
            sv_push_fmt(out, "\tADRP\tX9, %s", args);
            sv_push_fmt(out, "\tADD\tX9, X9, :lo12:%s", args);
        }
        sv_push_fmt(out, "\tMOV\tSP, X9\t// set SP from %s", args);
        free(args);
        return;
    }
    /* dead code in the original (unreachable: identical pattern to the SP-set
     * check above, which already returns) -- kept for exact fidelity. */
    if (match_bare_identifier(args)) {
        emit_load_value(args, "X9", state, out, "UINT64");
        sv_push(out, "\tDC\tCIVAC, X9");
        free(args);
        return;
    }
    sv_push_fmt(out, "\t// SCOPE: %s", args);
    free(args);
}

/* ---------------------------------------------------------------------------
 * Small helpers needed by the generator.
 * ------------------------------------------------------------------------ */
/* ^(\w+)\s*\[\s*(\d+)\s*\]$ */
/* re.search(r'\[(\d+)\]', s): first [digits] occurring anywhere. Every real
 * type string in this language has the form NAME[N] with at most one
 * bracket group, so "first '[' then digits then ']'" is exact for all
 * valid inputs. */
static bool extract_bracket_count(const char *s, int64_t *count) {
    const char *br = strchr(s, '[');
    if (!br) return false;
    const char *p = br + 1, *ds = p;
    while (isdigit((unsigned char)*p)) p++;
    if (p == ds || *p != ']') return false;
    char *digits = xstrndup(ds, (size_t)(p - ds));
    *count = atoll(digits);
    free(digits);
    return true;
}
static bool match_simple_array_type(const char *s, char **elem, int64_t *n) {
    size_t len = strlen(s);
    size_t es, ee;
    if (!capture_word_run(s, len, 0, &es, &ee)) return false;
    size_t p = skip_ws(s, len, ee);
    if (!(p < len && s[p] == '[')) return false;
    p++;
    p = skip_ws(s, len, p);
    size_t ds = p;
    while (p < len && is_digit_char((unsigned char)s[p])) p++;
    if (p == ds) return false;
    size_t de = p;
    p = skip_ws(s, len, p);
    if (!(p < len && s[p] == ']')) return false;
    p++;
    if (p != len) return false;
    *elem = xstrndup(s+es, ee-es);
    char *digits = xstrndup(s+ds, de-ds);
    *n = atoll(digits);
    free(digits);
    return true;
}
static void py_repr_str_append(Buf *b, const char *s) {
    bool has_single = strchr(s, '\'') != NULL;
    bool has_double = strchr(s, '"') != NULL;
    char quote = (has_single && !has_double) ? '"' : '\'';
    buf_append_char(b, quote);
    for (const unsigned char *p = (const unsigned char*)s; *p; p++) {
        if (*p == (unsigned char)quote || *p == '\\') { buf_append_char(b, '\\'); buf_append_char(b, (char)*p); }
        else if (*p == '\n') buf_append_cstr(b, "\\n");
        else if (*p == '\r') buf_append_cstr(b, "\\r");
        else if (*p == '\t') buf_append_cstr(b, "\\t");
        else if (*p < 0x20 || *p == 0x7f) buf_append_fmt(b, "\\x%02x", *p);
        else buf_append_char(b, (char)*p);
    }
    buf_append_char(b, quote);
}
static char *py_repr_params_list(char **names, char **types, size_t count) {
    Buf b; buf_init(&b);
    buf_append_char(&b, '[');
    for (size_t i = 0; i < count; i++) {
        if (i) buf_append_cstr(&b, ", ");
        buf_append_char(&b, '(');
        py_repr_str_append(&b, names[i]);
        buf_append_cstr(&b, ", ");
        py_repr_str_append(&b, types[i]);
        buf_append_char(&b, ')');
    }
    buf_append_char(&b, ']');
    return b.data;
}
/* ^-?\d+ */ /* not used; retained note only */

/* ---------------------------------------------------------------------------
 * AArch64Generator
 * ------------------------------------------------------------------------ */
typedef struct {
    char *kind; /* "function" | "if" | "else" | "loop" */
    char *name;
    char *else_label, *end_label, *top_label;
    bool else_emitted;
} BlockCtx;

typedef struct { char *name, *type, *value; } GlobalDeclEntry;
typedef struct { char *label; Buf payload; char *original; } RodataStringEntry;

typedef struct {
    char *source_name;
    StrVec out;
    FuncState *func;
    bool in_struct;
    bool in_module;
    BlockCtx *block_stack; size_t block_count, block_cap;
    GlobalDeclEntry *globals; size_t globals_count, globals_cap;
    RodataStringEntry *rodata; size_t rodata_count, rodata_cap;
    char *pending_if_end;
    /* self.structs (instance-level, parallel to _STRUCT_TABLE): populated
     * by _dispatch's STRUCT_DEF/FIELD handling. Confirmed dead (only read by
     * the also-dead _struct_field_type/_array_field_stride) -- kept for
     * fidelity but intentionally never consulted for real codegen. */
    StructTable structs_shadow;
} Generator;

static void gen_init(Generator *g, const char *source_name) {
    memset(g, 0, sizeof(*g));
    g->source_name = xstrdup(source_name);
    sv_init(&g->out);
}
static void gen_emit(Generator *g, const char *line) { sv_push(&g->out, line); }
static void gen_emit_fmt(Generator *g, const char *fmt, ...) {
    va_list ap; va_start(ap, fmt);
    Buf tmp; buf_init(&tmp);
    buf_append_vfmt(&tmp, fmt, ap);
    va_end(ap);
    sv_push_owned(&g->out, tmp.data);
}
static void block_push(Generator *g, BlockCtx ctx) {
    if (g->block_count == g->block_cap) {
        g->block_cap = g->block_cap ? g->block_cap * 2 : 8;
        g->block_stack = (BlockCtx*)realloc(g->block_stack, g->block_cap * sizeof(BlockCtx));
    }
    g->block_stack[g->block_count++] = ctx;
}
static bool block_pop(Generator *g, BlockCtx *out) {
    if (g->block_count == 0) return false;
    *out = g->block_stack[--g->block_count];
    return true;
}
static BlockCtx *block_top(Generator *g) {
    if (g->block_count == 0) return NULL;
    return &g->block_stack[g->block_count - 1];
}

static void gen_emit_file_header(Generator *g) {
    gen_emit(g, "// Generated by UAGL v3 " G_RIGHTARROW " AArch64 Assembler");
    gen_emit_fmt(g, "// Source: %s", g->source_name);
    gen_emit(g, "// AArch64 GNU assembly (AArch64 ELF)");
    gen_emit(g, "");
    gen_emit(g, "\t.arch\tarmv8-a");
    gen_emit(g, "\t.text");
    gen_emit(g, "");
}
static void global_emit_shape(const char *elem_t, int64_t *elem_sz, const char **directive, int *align_log2) {
    if (is_byte_type(elem_t)) { *elem_sz = 1; *directive = ".byte"; *align_log2 = 0; return; }
    if (!strcmp(elem_t,"UINT16")||!strcmp(elem_t,"U16")||!strcmp(elem_t,"INT16")||!strcmp(elem_t,"S16")) {
        *elem_sz = 2; *directive = ".short"; *align_log2 = 1; return;
    }
    if (!strcmp(elem_t,"UINT32")||!strcmp(elem_t,"U32")||!strcmp(elem_t,"INT32")||!strcmp(elem_t,"S32")||!strcmp(elem_t,"FLOAT")) {
        *elem_sz = 4; *directive = ".word"; *align_log2 = 2; return;
    }
    *elem_sz = 8; *directive = ".quad"; *align_log2 = 3;
}

static void gen_emit_file_footer(Generator *g) {
    if (g->globals_count > 0) {
        gen_emit(g, "\n\t.section\t.data");
        char *current_section = xstrdup(".data");
        for (size_t gi = 0; gi < g->globals_count; gi++) {
            const char *name = g->globals[gi].name;
            const char *utype = g->globals[gi].type;
            char *val_full = py_strip(g->globals[gi].value && g->globals[gi].value[0] ? g->globals[gi].value : "0");
            const char *val = val_full;

            const char *want_section = ".data";
            bool is_array0 = strchr(utype, '[') != NULL;
            if (is_array0 && (
                    (val[0]=='[' && val[strlen(val)-1]==']') ||
                    (val[0]=='{' && val[strlen(val)-1]=='}') ||
                    (val[0]=='"' && strlen(val)>=2 && val[strlen(val)-1]=='"'))) {
                want_section = ".rodata";
            } else if (!is_array0) {
                int64_t n; if (py_int_parse_base0(val, &n) && n != 0) want_section = ".rodata";
            }
            if (strcmp(want_section, current_section) != 0) {
                gen_emit_fmt(g, "\t.section\t%s", want_section);
                free(current_section); current_section = xstrdup(want_section);
            }

            bool is_array = strchr(utype, '[') != NULL;
            char *elem_t; int64_t elem_sz; const char *directive; int align_log2;
            if (is_array) {
                const char *br = strchr(utype, '[');
                char *tmp = xstrndup(utype, (size_t)(br - utype));
                elem_t = py_strip(tmp); free(tmp);
                global_emit_shape(elem_t, &elem_sz, &directive, &align_log2);
            } else {
                elem_t = py_strip(utype);
                global_emit_shape(elem_t, &elem_sz, &directive, &align_log2);
                align_log2 = 3;
            }
            if (struct_table_get(elem_t)) {
                StructLayoutEntry *layout; compute_struct_layout(elem_t, &layout);
                elem_sz = layout->total_size;
                align_log2 = 3;
                directive = ".skip";
            }

            gen_emit_fmt(g, "\t.global\t%s", name);
            gen_emit_fmt(g, "\t.align\t%d", align_log2);
            gen_emit_fmt(g, "%s:", name);

            if (is_array && is_byte_type_for_string_init(elem_t) && val[0]=='"' && str_ends_with(val,"\"") && strlen(val) >= 2) {
                Buf decoded; decode_uagl_string_n(val+1, strlen(val)-2, &decoded);
                int64_t declared = 1;
                { int64_t cnt; if (extract_bracket_count(utype, &cnt)) declared = cnt; }
                bool has_nul = memchr(decoded.data, 0, decoded.len) != NULL;
                if (!has_nul && (int64_t)decoded.len < declared) buf_append_char(&decoded, 0);
                if ((int64_t)decoded.len > declared) decoded.len = (size_t)declared;
                Buf line; buf_init(&line);
                buf_append_cstr(&line, "\t.byte\t");
                for (size_t bi = 0; bi < decoded.len; bi++) {
                    if (bi) buf_append_cstr(&line, ", ");
                    buf_append_fmt(&line, "0x%02x", (unsigned char)decoded.data[bi]);
                }
                buf_append_fmt(&line, "\t// %s", val);
                gen_emit(g, line.data);
                buf_free(&line);
                if ((int64_t)decoded.len < declared) gen_emit_fmt(g, "\t.zero\t%lld", (long long)(declared - (int64_t)decoded.len));
                buf_free(&decoded); free(elem_t); free(val_full);
                continue;
            }

            if (is_array && ((val[0]=='[' && str_ends_with(val,"]")) || (val[0]=='{' && str_ends_with(val,"}")))) {
                size_t vlen = strlen(val);
                char *inner = xstrndup(val+1, vlen>=2?vlen-2:0);
                StrVec elems_raw; sv_init(&elems_raw);
                { size_t s0=0, iln=strlen(inner);
                  for (size_t k=0;k<=iln;k++) if (k==iln||inner[k]==',') { char *t=xstrndup(inner+s0,k-s0); char *ts=py_strip(t); free(t); if (ts[0]) sv_push_owned(&elems_raw, ts); else free(ts); s0=k+1; } }
                free(inner);
                int64_t declared = 1;
                { int64_t cnt; if (extract_bracket_count(utype, &cnt)) declared = cnt; }
                size_t lim = (size_t)declared < elems_raw.count ? (size_t)declared : elems_raw.count;
                for (size_t ei = 0; ei < lim; ei++) {
                    int64_t n;
                    if (py_int_parse_base0(elems_raw.items[ei], &n)) gen_emit_fmt(g, "\t%s\t%lld", directive, (long long)n);
                    else gen_emit_fmt(g, "\t%s\t0  // unparsed: %s", directive, elems_raw.items[ei]);
                }
                if (declared > (int64_t)elems_raw.count) gen_emit_fmt(g, "\t.zero\t%lld", (long long)((declared - (int64_t)elems_raw.count) * elem_sz));
                sv_free(&elems_raw);
                free(elem_t); free(val_full);
                continue;
            }

            if (!is_array && struct_table_get(elem_t)) {
                gen_emit_fmt(g, "\t.zero\t%lld\t// struct %s (%lldB)", (long long)elem_sz, elem_t, (long long)elem_sz);
                free(elem_t); free(val_full);
                continue;
            }

            if (is_array) {
                int64_t count = 1;
                { int64_t cnt; if (extract_bracket_count(utype, &cnt)) count = cnt; }
                int64_t n = 0; py_int_parse_base0(val, &n);
                if (n == 0) {
                    gen_emit_fmt(g, "\t.zero\t%lld\t// %s", (long long)(count * elem_sz), utype);
                } else {
                    gen_emit_fmt(g, "\t%s\t%lld\t// %s[0]", directive, (long long)n, utype);
                    if (count > 1) gen_emit_fmt(g, "\t.zero\t%lld", (long long)((count - 1) * elem_sz));
                }
                free(elem_t); free(val_full);
                continue;
            }

            {
                int64_t n;
                if (py_int_parse_base0(val, &n)) {
                    { /* FIX: Python bignum printed positive literals >= 2^63 as unsigned decimals */
                        const char *vv = val; while (*vv == ' ' || *vv == '\t') vv++;
                        if (*vv == '-') gen_emit_fmt(g, "\t.quad\t%lld\t// %s", (long long)n, utype);
                        else gen_emit_fmt(g, "\t.quad\t%llu\t// %s", (unsigned long long)n, utype); }
                } else if (val[0] == '&') {
                    char *sym = py_strip(val + 1);
                    if (match_bare_identifier(sym)) { gen_emit_fmt(g, "\t.quad\t%s\t// %s = &%s", sym, utype, sym); free(sym); free(elem_t); free(val_full); continue; }
                    free(sym);
                    gen_emit_fmt(g, "\t.quad\t0  // %s", val);
                } else {
                    gen_emit_fmt(g, "\t.quad\t0  // %s", val);
                }
            }
            free(elem_t); free(val_full);
        }
        free(current_section);
    }

    if (g->rodata_count > 0) {
        gen_emit(g, "\n\t.section\t.rodata");
        for (size_t i = 0; i < g->rodata_count; i++) {
            gen_emit(g, "\t.align\t0");
            gen_emit_fmt(g, "%s:", g->rodata[i].label);
            Buf line; buf_init(&line);
            buf_append_cstr(&line, "\t.byte\t");
            for (size_t bi = 0; bi < g->rodata[i].payload.len; bi++) {
                if (bi) buf_append_cstr(&line, ", ");
                buf_append_fmt(&line, "0x%02x", (unsigned char)g->rodata[i].payload.data[bi]);
            }
            buf_append_fmt(&line, "\t// %s", g->rodata[i].original);
            gen_emit(g, line.data);
            buf_free(&line);
        }
    }
    gen_emit(g, "\n\t.end");
    gen_emit(g, "");
}

static void gen_emit_global(Generator *g, const char *name, const char *type, const char *value) {
    if (g->globals_count == g->globals_cap) {
        g->globals_cap = g->globals_cap ? g->globals_cap * 2 : 16;
        g->globals = (GlobalDeclEntry*)realloc(g->globals, g->globals_cap * sizeof(GlobalDeclEntry));
    }
    g->globals[g->globals_count].name = xstrdup(name);
    g->globals[g->globals_count].type = xstrdup(type);
    g->globals[g->globals_count].value = xstrdup(value ? value : "");
    g->globals_count++;
    char *typ = py_strip(type);
    char *elem;
    { const char *br = strchr(typ, '['); elem = br ? xstrndup(typ, (size_t)(br - typ)) : xstrdup(typ); }
    global_table_set(name, elem);
    free(elem); free(typ);
    gen_emit_fmt(g, "\t// global: %s : %s", name, type);
}

static void gen_begin_function(Generator *g, Token *tok) {
    ParsedParams pp = parse_params(tok->params_raw);
    if (g->func) funcstate_free(g->func); /* defensive: malformed nested FUNC_DEF without a close */
    g->func = funcstate_new(tok->name, pp.names, pp.types, pp.count, pp.ret_type);
    for (size_t i = 0; i < g->block_count; i++) {
        free(g->block_stack[i].kind); free(g->block_stack[i].name);
        free(g->block_stack[i].else_label); free(g->block_stack[i].end_label); free(g->block_stack[i].top_label);
    }
    g->block_count = 0;

    bool is_header = str_ends_with(g->source_name, ".h") || str_contains(g->source_name, ".h.");
    if (is_header) gen_emit_fmt(g, "\n\t.weak\t%s  // header decl", tok->name);
    else gen_emit_fmt(g, "\n\t.global\t%s", tok->name);
    gen_emit_fmt(g, "\t.type\t%s, %%function", tok->name);
    gen_emit_fmt(g, "%s:", tok->name);
    char *paramsrepr = py_repr_params_list(pp.names, pp.types, pp.count);
    gen_emit_fmt(g, "\t// params: %s  ret: %s", paramsrepr, pp.ret_type);
    free(paramsrepr);

    gen_emit(g, "\tSTP\tX29, X30, [SP, #-16]!");
    g->func->stack_alloc_idx = (long)g->out.count;
    gen_emit(g, "");
    gen_emit(g, "\tMOV\tX29, SP");

    for (size_t i = 0; i < pp.count && i < 8; i++) {
        int64_t off = funcstate_alloc_local(g->func, pp.names[i], pp.types[i]);
        gen_emit_fmt(g, "\tSTR\tX%zu, [X29, #%lld]\t// spill param %s", i, (long long)off, pp.names[i]);
    }
    for (size_t i = 0; i < pp.count; i++) { free(pp.names[i]); free(pp.types[i]); }
    free(pp.names); free(pp.types); free(pp.ret_type);

    BlockCtx ctx = {0}; ctx.kind = xstrdup("function"); ctx.name = xstrdup(tok->name);
    block_push(g, ctx);
}

static void gen_end_block(Generator *g) {
    if (g->in_struct) { g->in_struct = false; return; }
    BlockCtx ctx;
    if (!block_pop(g, &ctx)) return;

    if (!strcmp(ctx.kind, "function")) {
        const char *name = ctx.name;
        if (g->func && g->func->stack_alloc_idx >= 0) {
            if (g->func->stack_size) {
                int64_t aligned = (g->func->stack_size + 15) & ~15LL;
                StrVec lines; sv_init(&lines);
                char *c = xsprintf("// alloc %lldB locals", (long long)aligned);
                aarch64_addsub_imm_lines(&lines, "SUB", "SP", "SP", aligned, c);
                free(c);
                char *joined = sv_join(&lines, "\n");
                sv_set_owned(&g->out, (size_t)g->func->stack_alloc_idx, joined);
                sv_free(&lines);
            }
        }
        gen_emit_fmt(g, "\n.%s_return:", name);
        if (g->func && g->func->stack_size) {
            int64_t aligned = (g->func->stack_size + 15) & ~15LL;
            StrVec lines; sv_init(&lines);
            aarch64_addsub_imm_lines(&lines, "ADD", "SP", "SP", aligned, "// free locals");
            for (size_t i = 0; i < lines.count; i++) gen_emit(g, lines.items[i]);
            sv_free(&lines);
        }
        gen_emit(g, "\tLDP\tX29, X30, [SP], #16");
        gen_emit(g, "\tRET");
        gen_emit_fmt(g, "\t.size\t%s, . - %s", name, name);
        funcstate_free(g->func);
        g->func = NULL;
        g->in_module = false;
    } else if (!strcmp(ctx.kind, "if")) {
        const char *end_label = ctx.end_label, *else_label = ctx.else_label;
        if (!ctx.else_emitted) {
            if (else_label && end_label) {
                gen_emit_fmt(g, "\tB\t%s", end_label);
                gen_emit_fmt(g, "%s:", else_label);
                free(g->pending_if_end); g->pending_if_end = xstrdup(end_label);
            } else if (else_label) {
                gen_emit_fmt(g, "%s:", else_label);
            }
        } else if (end_label) {
            gen_emit_fmt(g, "%s:", end_label);
        }
    } else if (!strcmp(ctx.kind, "else")) {
        if (ctx.end_label) gen_emit_fmt(g, "%s:", ctx.end_label);
    } else if (!strcmp(ctx.kind, "loop")) {
        gen_emit_fmt(g, "\tB\t%s", ctx.top_label);
        gen_emit_fmt(g, "%s:", ctx.end_label);
    }
    free(ctx.kind); free(ctx.name); free(ctx.else_label); free(ctx.end_label); free(ctx.top_label);
}

static void gen_emit_zero_block(Generator *g, int64_t off, int64_t total_bytes) {
    if (total_bytes <= 0) return;
    if (total_bytes <= 256) {
        int64_t pos = 0;
        while (pos + 16 <= total_bytes) {
            int64_t cur = off + pos;
            if (-512 <= cur && cur <= 504 && cur % 8 == 0) {
                gen_emit_fmt(g, "\tSTP\tXZR, XZR, [X29, #%lld]", (long long)cur);
            } else {
                gen_emit_fmt(g, "\tSTR\tWZR, [X29, #%lld]", (long long)cur);
                gen_emit_fmt(g, "\tSTR\tWZR, [X29, #%lld]", (long long)(cur+4));
                gen_emit_fmt(g, "\tSTR\tWZR, [X29, #%lld]", (long long)(cur+8));
                gen_emit_fmt(g, "\tSTR\tWZR, [X29, #%lld]", (long long)(cur+12));
            }
            pos += 16;
        }
        while (pos + 8 <= total_bytes) {
            int64_t cur = off + pos;
            if (0 <= cur && cur <= 32760 && cur % 8 == 0) {
                gen_emit_fmt(g, "\tSTR\tXZR, [X29, #%lld]", (long long)cur);
            } else {
                gen_emit_fmt(g, "\tSTR\tWZR, [X29, #%lld]", (long long)cur);
                gen_emit_fmt(g, "\tSTR\tWZR, [X29, #%lld]", (long long)(cur+4));
            }
            pos += 8;
        }
        while (pos + 4 <= total_bytes) {
            int64_t cur = off + pos;
            gen_emit_fmt(g, "\tSTR\tWZR, [X29, #%lld]", (long long)cur);
            pos += 4;
        }
        while (pos < total_bytes) {
            int64_t cur = off + pos;
            gen_emit_fmt(g, "\tSTRB\tWZR, [X29, #%lld]", (long long)cur);
            pos += 1;
        }
        return;
    }
    aarch64_addsub_imm_lines(&g->out, "ADD", "X10", "X29", off, "// zero-init cursor");
    /* the two addsub calls append onto g->out directly since aarch64_addsub_imm_lines
     * takes a StrVec* and Generator.out IS a StrVec -- consistent with every
     * other call site in this port. */
    aarch64_addsub_imm_lines(&g->out, "ADD", "X11", "X10", total_bytes, "// zero-init end");
    char *top = funcstate_next_label(g->func, "zinit_top");
    char *end = funcstate_next_label(g->func, "zinit_end");
    gen_emit_fmt(g, "%s:", top);
    gen_emit(g, "\tCMP\tX10, X11");
    gen_emit_fmt(g, "\tB.HS\t%s", end);
    gen_emit(g, "\tSTP\tXZR, XZR, [X10], #16");
    gen_emit_fmt(g, "\tB\t%s", top);
    gen_emit_fmt(g, "%s:", end);
    free(top); free(end);
}

static void gen_emit_local_decl(Generator *g, Token *tok) {
    if (!g->func) return;
    const char *name = tok->name;
    const char *utype = tok->type;
    const char *val = tok->value ? tok->value : "0";

    if (!funcstate_has_local(g->func, name)) funcstate_alloc_local(g->func, name, utype);
    int64_t off = 0;
    funcstate_offset_of(g->func, name, &off); /* guaranteed to succeed: local was just ensured above */
    gen_emit_fmt(g, "\t// let %s: %s = %s", name, utype, val);

    char *utype_s = py_strip(utype);
    char *val_s = py_strip(val);
    char *arr_elem; int64_t arr_n;
    bool arr_m = match_simple_array_type(utype_s, &arr_elem, &arr_n);
    if (arr_m && (!strcmp(val_s,"0")||!strcmp(val_s,"{}")||!strcmp(val_s,"{ 0 }")||val_s[0]==0)) {
        int64_t total_bytes = arr_n << elem_log2(arr_elem);
        free(arr_elem);
        gen_emit_zero_block(g, off, total_bytes);
        free(utype_s); free(val_s);
        return;
    }
    if (arr_m && is_byte_type_for_string_init(arr_elem) && val_s[0]=='"' && str_ends_with(val_s,"\"") && strlen(val_s) >= 2) {
        size_t vlen = strlen(val_s);
        Buf decoded; decode_uagl_string_n(val_s+1, vlen>=2?vlen-2:0, &decoded);
        if (memchr(decoded.data, 0, decoded.len) == NULL && (int64_t)decoded.len < arr_n) buf_append_char(&decoded, 0);
        if ((int64_t)decoded.len > arr_n) decoded.len = (size_t)arr_n;
        char *label = funcstate_next_label(g->func, "strlit");
        if (g->rodata_count == g->rodata_cap) {
            g->rodata_cap = g->rodata_cap ? g->rodata_cap * 2 : 8;
            g->rodata = (RodataStringEntry*)realloc(g->rodata, g->rodata_cap * sizeof(RodataStringEntry));
        }
        g->rodata[g->rodata_count].label = xstrdup(label);
        g->rodata[g->rodata_count].payload = decoded; /* transfer ownership */
        g->rodata[g->rodata_count].original = xstrdup(val_s);
        g->rodata_count++;

        gen_emit_fmt(g, "\tADRP\tX10, %s", label);
        gen_emit_fmt(g, "\tADD\tX10, X10, :lo12:%s", label);
        char *c = xsprintf("// &%s = stack base", name);
        aarch64_addsub_imm_lines(&g->out, "ADD", "X11", "X29", off, c);
        free(c);
        gen_emit_fmt(g, "\tMOV\tX12, #%zu", decoded.len);
        char *tag = funcstate_next_label(g->func, "strlit_cp");
        gen_emit_fmt(g, "%s:", tag);
        gen_emit_fmt(g, "\tCBZ\tX12, %s_end", tag);
        gen_emit(g, "\tLDRB\tW9, [X10], #1");
        gen_emit(g, "\tSTRB\tW9, [X11], #1");
        gen_emit(g, "\tSUB\tX12, X12, #1");
        gen_emit_fmt(g, "\tB\t%s", tag);
        gen_emit_fmt(g, "%s_end:", tag);
        int64_t tail = arr_n - (int64_t)decoded.len;
        if (tail > 0) gen_emit_zero_block(g, off + (int64_t)decoded.len, tail);
        free(label); free(tag); free(arr_elem);
        free(utype_s); free(val_s);
        return;
    }
    if (arr_m) free(arr_elem);
    if (struct_table_get(utype_s) && (!strcmp(val_s,"0")||!strcmp(val_s,"{}")||!strcmp(val_s,"{ 0 }")||val_s[0]==0)) {
        StructLayoutEntry *layout; compute_struct_layout(utype_s, &layout);
        gen_emit_zero_block(g, off, layout->total_size);
        free(utype_s); free(val_s);
        return;
    }
    free(val_s);

    /* FIX: pass the declared type (reference/Rust: utype), not "UINT64", so INT* locals get ASR/SDIV etc. */
    emit_load_value(val, "X9", g->func, &g->out, utype_s);
    free(utype_s);
    gen_emit_fmt(g, "\tSTR\tX9, [X29, #%lld]", (long long)off);
}

static void gen_emit_assign(Generator *g, Token *tok) {
    char *target = py_strip(tok->target);
    char *val = py_strip(tok->value);

    if (!strcmp(val, G_DASH)) {
        /* simple_var = ^\w+$ (note: \w+ allows an all-digit run too, unlike
         * our identifier matcher which requires a non-digit first char --
         * implement \w+$ directly here for fidelity, though real target
         * text is never all-digit anyway). */
        size_t tlen = strlen(target);
        bool simple_var = tlen > 0;
        for (size_t i = 0; i < tlen && simple_var; i++) if (!is_word_char((unsigned char)target[i])) simple_var = false;
        char *a1, *a2;
        bool array_elem = match_array_subscript(target, &a1, &a2);
        if (array_elem) { free(a1); free(a2); }
        char *b1, *b2;
        bool struct_field = match_struct_field(target, &b1, &b2);
        if (struct_field) { free(b1); free(b2); }
        else {
            char *c1, *c2, *c3;
            struct_field = match_struct_field_subscript(target, &c1, &c2, &c3);
            if (struct_field) { free(c1); free(c2); free(c3); }
        }
        if (simple_var || array_elem || struct_field) {
            free(val);
            val = xsprintf("%s + 1", target);
        }
    }

    gen_emit_fmt(g, "\t// %s = %s", target, val);
    emit_load_value(val, "X9", g->func, &g->out, "UINT64");

    char *obj, *field, *idx;
    if (match_struct_field_subscript(target, &obj, &field, &idx)) {
        char *idxs = py_strip(idx); free(idx);
        const char *obj_t = g->func ? funcstate_type_of(g->func, obj) : "@";
        char *elem; int log2v;
        struct_field_elem_stride(obj_t, field, "INT32", &elem, &log2v);
        int64_t f_off = field_offset(obj_t, field);
        gen_emit(g, "\tSTR\tX9, [SP, #-16]!");
        emit_struct_base_addr(obj, obj_t, "X11", g->func, &g->out);
        if (f_off) {
            char *c = xsprintf("// .%s offset", field);
            aarch64_addsub_imm_lines(&g->out, "ADD", "X11", "X11", f_off, c);
            free(c);
        }
        emit_load_value(idxs, "X10", g->func, &g->out, "UINT64");
        gen_emit(g, "\tLDR\tX9, [SP], #16");
        if (is_byte_type(elem)) gen_emit_fmt(g, "\tSTRB\tW9, [X11, X10]\t// .%s[idx] byte", field);
        else if (is_uint32_type(elem)||is_int32_type(elem)||!strcmp(elem,"FLOAT")) gen_emit_fmt(g, "\tSTR\tW9, [X11, X10, LSL #%d]\t// .%s[idx] 32b", log2v, field);
        else gen_emit_fmt(g, "\tSTR\tX9, [X11, X10, LSL #%d]\t// .%s[idx] %s", log2v, field, elem);
        free(elem); free(obj); free(field); free(idxs);
        free(target); free(val);
        return;
    }
    if (match_struct_field(target, &obj, &field)) {
        const char *obj_t = g->func ? funcstate_type_of(g->func, obj) : "@";
        int64_t f_off = field_offset(obj_t, field);
        const char *ftype = field_type(obj_t, field);
        emit_struct_base_addr(obj, obj_t, "X10", g->func, &g->out);
        if (f_off) {
            char *c = xsprintf("// .%s offset", field);
            aarch64_addsub_imm_lines(&g->out, "ADD", "X10", "X10", f_off, c);
            free(c);
        }
        char *inner = lstrip_at(ftype);
        { char *s2 = py_strip(inner); free(inner); inner = s2; }
        { long br = index_of_char(inner,'['); if (br>=0) { char *t2=xstrndup(inner,(size_t)br); free(inner); inner=t2; } }
        if (is_byte_type(inner)) gen_emit_fmt(g, "\tSTRB\tW9, [X10]\t// .%s byte", field);
        else if (is_uint32_type(inner)||is_int32_type(inner)||!strcmp(inner,"FLOAT")) gen_emit_fmt(g, "\tSTR\tW9, [X10]\t// .%s 32b", field);
        else gen_emit_fmt(g, "\tSTR\tX9, [X10]\t// .%s", field);
        free(inner); free(obj); free(field);
        free(target); free(val);
        return;
    }
    char *arr, *aidx;
    if (match_array_subscript(target, &arr, &aidx)) {
        char *idxs = py_strip(aidx); free(aidx);
        if (!strcmp(arr, "mem")) {
            gen_emit(g, "\tSTR\tX9, [SP, #-16]!");
            emit_load_value(idxs, "X10", g->func, &g->out, "UINT64");
            gen_emit(g, "\tLDR\tX9, [SP], #16");
            gen_emit(g, "\tSTR\tW9, [X10]\t// mem[addr] = val (MMIO 32b)");
            free(arr); free(idxs); free(target); free(val);
            return;
        }
        gen_emit(g, "\tSTR\tX9, [SP, #-16]!");
        emit_load_value(idxs, "X10", g->func, &g->out, "UINT64");
        gen_emit(g, "\tLDR\tX9, [SP], #16");
        int64_t off; bool has_off = g->func && funcstate_offset_of(g->func, arr, &off);
        char *arr_t = NULL;
        if (has_off) {
            const char *at = funcstate_type_of(g->func, arr);
            if (str_starts_with(at,"@") || !strcmp(at,"PTR")) {
                gen_emit_fmt(g, "\tLDR\tX11, [X29, #%lld]\t// load ptr %s", (long long)off, arr);
            } else {
                aarch64_addsub_imm_lines(&g->out, "ADD", "X11", "X29", off, "");
            }
            arr_t = xstrdup(at);
        } else {
            gen_emit_fmt(g, "\tADRP\tX11, %s", arr);
            gen_emit_fmt(g, "\tADD\tX11, X11, :lo12:%s", arr);
            int log2v; char *e; global_array_elem_stride(arr, "INT32", &e, &log2v);
            arr_t = e;
        }
        char *elem_t;
        if (arr_t[0] == '@') elem_t = xstrdup(arr_t + 1);
        else { long br = index_of_char(arr_t, '['); elem_t = br>=0 ? xstrndup(arr_t,(size_t)br) : xstrdup(arr_t); }
        if (is_byte_type(elem_t)) gen_emit_fmt(g, "\tSTRB\tW9, [X11, X10]\t// %s[idx] byte", arr);
        else if (!strcmp(elem_t,"INT32")||!strcmp(elem_t,"UINT32")||!strcmp(elem_t,"S32")||!strcmp(elem_t,"U32")) gen_emit_fmt(g, "\tSTR\tW9, [X11, X10, LSL #2]\t// %s[idx] 32b", arr);
        else gen_emit_fmt(g, "\tSTR\tX9, [X11, X10, LSL #3]\t// %s[idx] 64b", arr);
        free(elem_t); free(arr_t); free(arr); free(idxs);
        free(target); free(val);
        return;
    }
    if (g->func) {
        int64_t off;
        if (funcstate_offset_of(g->func, target, &off)) {
            gen_emit_fmt(g, "\tSTR\tX9, [X29, #%lld]", (long long)off);
            free(target); free(val);
            return;
        }
    }
    if (match_bare_identifier(target)) {
        gen_emit_fmt(g, "\tADRP\tX11, %s", target);
        gen_emit_fmt(g, "\tADD\tX11, X11, :lo12:%s", target);
        gen_emit(g, "\tSTR\tX9, [X11]");
    }
    free(target); free(val);
}

static void gen_emit_return(Generator *g, Token *tok) {
    const char *val_raw = tok->value ? tok->value : "0";
    if (strcmp(val_raw, G_DIAMOND) != 0) {
        char *stripped_check = py_strip(val_raw);
        bool nonempty = stripped_check[0] != 0;
        free(stripped_check);
        if (nonempty) {
            const char *ret_t = g->func ? g->func->ret_type : "UINT64";
            long dbar = str_find(val_raw, G_DBLVERTBAR);
            if (dbar >= 0) {
                char *lhs_raw = xstrndup(val_raw, (size_t)dbar);
                char *rhs_raw = xstrdup(val_raw + dbar + strlen(G_DBLVERTBAR));
                char *p0 = py_strip(lhs_raw), *p1 = py_strip(rhs_raw);
                free(lhs_raw); free(rhs_raw);
                if (p0[0] != 0 && p1[0] != 0) {
                    emit_load_value(p1, "X9", g->func, &g->out, ret_t);
                    gen_emit(g, "\tSTR\tX9, [SP, #-16]!\t// spill v2 across v1 eval");
                    emit_load_value(p0, "X0", g->func, &g->out, ret_t);
                    gen_emit(g, "\tLDR\tX1, [SP], #16\t// reload v2 into X1");
                    const char *fname = g->func ? g->func->name : "unknown";
                    gen_emit_fmt(g, "\tB\t.%s_return", fname);
                    free(p0); free(p1);
                    return;
                }
                free(p0); free(p1);
            }
            emit_load_value(val_raw, "X0", g->func, &g->out, ret_t);
        }
    }
    const char *fname = g->func ? g->func->name : "unknown";
    gen_emit_fmt(g, "\tB\t.%s_return", fname);
}

static void gen_emit_tuple_recv(Generator *g, Token *tok) {
    char *var1 = py_strip(tok->var1);
    char *var2 = py_strip(tok->var2);
    char *func = py_strip(tok->func);
    const char *args = tok->args ? tok->args : "";
    gen_emit_fmt(g, "\t// " G_LEFTARROW " %s " G_DASH " %s " G_DASH " %s " G_CIRCLE " %s", var1, var2, func, args);
    emit_call(func, args, g->func, &g->out);
    const char *names[2] = { var2, var1 };
    const char *regs[2] = { "X1", "X0" };
    for (int i = 0; i < 2; i++) {
        int64_t off;
        if (g->func && funcstate_offset_of(g->func, names[i], &off)) {
            gen_emit_fmt(g, "\tSTR\t%s, [X29, #%lld]\t// %s " G_LEFTARROW " %s", regs[i], (long long)off, names[i], regs[i]);
        } else {
            gen_emit_fmt(g, "\tADRP\tX11, %s", names[i]);
            gen_emit_fmt(g, "\tADD\tX11, X11, :lo12:%s", names[i]);
            gen_emit_fmt(g, "\tSTR\t%s, [X11]\t// %s " G_LEFTARROW " %s (global)", regs[i], names[i], regs[i]);
        }
    }
    free(var1); free(var2); free(func);
}

static void gen_emit_simple_cmp(Generator *g, const char *cond_in, const char *else_label) {
    char *cond = strip_outer_parens(cond_in);
    char *lhs, *op, *rhs;
    parse_condition(cond, &lhs, &op, &rhs);
    free(cond);
    emit_load_value(lhs, "X9", g->func, &g->out, "UINT64");
    if (!strcmp(rhs,"0") && (!strcmp(op,G_NEQ_SLASH)||!strcmp(op,"!="))) {
        gen_emit_fmt(g, "\tCBZ\tX9, %s", else_label);
    } else if (!strcmp(rhs,"0") && (!strcmp(op,G_TRIANGLE_UP)||!strcmp(op,"=="))) {
        gen_emit_fmt(g, "\tCBNZ\tX9, %s", else_label);
    } else {
        gen_emit(g, "\tSTR\tX9, [SP, #-16]!");
        emit_load_value(rhs, "X10", g->func, &g->out, "UINT64");
        gen_emit(g, "\tLDR\tX9, [SP], #16");
        gen_emit(g, "\tCMP\tX9, X10");
        const char *inv;
        if (!strcmp(op,">")) inv="B.LE"; else if (!strcmp(op,"<")) inv="B.GE";
        else if (!strcmp(op,">=")) inv="B.LT"; else if (!strcmp(op,"<=")) inv="B.GT";
        else if (!strcmp(op,"==")) inv="B.NE"; else if (!strcmp(op,"!=")) inv="B.EQ";
        else if (!strcmp(op,G_TRIANGLE_UP)) inv="B.NE"; else if (!strcmp(op,G_NEQ_SLASH)) inv="B.EQ";
        else inv = "B.EQ";
        gen_emit_fmt(g, "\t%s\t%s", inv, else_label);
    }
    free(lhs); free(op); free(rhs);
}

static bool split_top_level(const char *s, const char *ch, char **lhs, char **rhs) {
    int paren = 0, bracket = 0;
    size_t n = strlen(s), chlen = strlen(ch);
    for (size_t i = 0; i < n; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '(') paren++;
        else if (c == ')') paren--;
        else if (c == '[') bracket++;
        else if (c == ']') bracket--;
        else if (paren == 0 && bracket == 0 && i + chlen <= n && memcmp(s+i, ch, chlen) == 0) {
            char *l = xstrndup(s, i), *r = xstrdup(s + i + chlen);
            *lhs = py_strip(l); *rhs = py_strip(r);
            free(l); free(r);
            return true;
        }
    }
    return false;
}

static void gen_emit_if(Generator *g, Token *tok) {
    if (!g->func) return;
    char *else_label = funcstate_next_label(g->func, "else");
    char *end_label = funcstate_next_label(g->func, "end");
    char *cond_stripped = strip_outer_parens(tok->cond);

    char *a, *b;
    if (split_top_level(cond_stripped, G_LAND, &a, &b)) {
        gen_emit_simple_cmp(g, a, else_label);
        gen_emit_simple_cmp(g, b, else_label);
        free(a); free(b);
    } else if (split_top_level(cond_stripped, G_LOR, &a, &b)) {
        char *body_label = funcstate_next_label(g->func, "orbody");
        char *a_else = funcstate_next_label(g->func, "orelse");
        gen_emit_simple_cmp(g, a, a_else);
        gen_emit_fmt(g, "\tB\t%s", body_label);
        gen_emit_fmt(g, "%s:", a_else);
        gen_emit_simple_cmp(g, b, else_label);
        gen_emit_fmt(g, "%s:", body_label);
        free(a); free(b); free(body_label); free(a_else);
    } else {
        gen_emit_simple_cmp(g, cond_stripped, else_label);
    }
    free(cond_stripped);

    BlockCtx ctx = {0};
    ctx.kind = xstrdup("if"); ctx.else_label = else_label; ctx.end_label = end_label; ctx.else_emitted = false;
    block_push(g, ctx);
}

static void gen_emit_else(Generator *g) {
    if (g->pending_if_end) {
        char *end_label = g->pending_if_end;
        g->pending_if_end = NULL;
        BlockCtx ctx = {0}; ctx.kind = xstrdup("else"); ctx.end_label = end_label;
        block_push(g, ctx);
        return;
    }
    BlockCtx *top = block_top(g);
    if (!top) return;
    if (strcmp(top->kind, "if") != 0) return;
    char *end_label = xstrdup(top->end_label);
    char *else_label = xstrdup(top->else_label);
    gen_emit_fmt(g, "\tB\t%s", end_label);
    gen_emit_fmt(g, "%s:", else_label);
    /* replace top of stack with an 'else' ctx */
    free(top->kind); free(top->name); free(top->else_label); free(top->top_label);
    /* keep end_label (transfer ownership into the new ctx) */
    free(top->end_label);
    top->kind = xstrdup("else"); top->name = NULL; top->else_label = NULL; top->top_label = NULL;
    top->end_label = end_label;
    top->else_emitted = false;
    free(else_label);
}

static void gen_emit_loop(Generator *g, Token *tok) {
    if (!g->func) return;
    char *top_label = funcstate_next_label(g->func, "loop_top");
    char *end_label = funcstate_next_label(g->func, "loop_end");
    gen_emit_fmt(g, "%s:", top_label);

    char *cond_stripped = strip_outer_parens(tok->cond);
    char *lhs, *op, *rhs;
    parse_condition(cond_stripped, &lhs, &op, &rhs);
    free(cond_stripped);
    emit_load_value(lhs, "X9", g->func, &g->out, "UINT64");
    if (!strcmp(rhs,"0") && (!strcmp(op,G_NEQ_SLASH)||!strcmp(op,"!="))) {
        gen_emit_fmt(g, "\tCBZ\tX9, %s", end_label);
    } else if (!strcmp(rhs,"0") && (!strcmp(op,G_TRIANGLE_UP)||!strcmp(op,"=="))) {
        gen_emit_fmt(g, "\tCBNZ\tX9, %s", end_label);
    } else {
        gen_emit(g, "\tSTR\tX9, [SP, #-16]!");
        emit_load_value(rhs, "X10", g->func, &g->out, "UINT64");
        gen_emit(g, "\tLDR\tX9, [SP], #16");
        gen_emit(g, "\tCMP\tX9, X10");
        const char *inv;
        if (!strcmp(op,">")) inv="B.LE"; else if (!strcmp(op,"<")) inv="B.GE";
        else if (!strcmp(op,">=")) inv="B.LT"; else if (!strcmp(op,"<=")) inv="B.GT";
        else if (!strcmp(op,"==")) inv="B.NE"; else if (!strcmp(op,"!=")) inv="B.EQ";
        else if (!strcmp(op,G_TRIANGLE_UP)) inv="B.NE"; else if (!strcmp(op,G_NEQ_SLASH)) inv="B.EQ";
        else inv = "B.EQ";
        gen_emit_fmt(g, "\t%s\t%s", inv, end_label);
    }
    free(lhs); free(op); free(rhs);

    BlockCtx ctx = {0}; ctx.kind = xstrdup("loop"); ctx.top_label = top_label; ctx.end_label = end_label;
    block_push(g, ctx);
}

static void gen_dispatch(Generator *g, Token *tok) {
    switch (tok->kind) {
        case TK_PRAGMA:
            gen_emit_fmt(g, "\t// #PRAGMA %s", tok->value ? tok->value : "");
            break;
        case TK_COMMENT: {
            char *t1 = py_strip_charset(tok->text ? tok->text : "", "/* ");
            char *t2 = py_strip_charset(t1, " */");
            free(t1);
            gen_emit_fmt(g, "\t// %s", t2);
            free(t2);
            break;
        }
        case TK_MODULE_OPEN:
            g->in_module = true;
            gen_emit_fmt(g, "\n\t// MODULE: %s", tok->name);
            break;
        case TK_STRUCT_DEF:
            g->in_struct = true;
            gen_emit_fmt(g, "\t// STRUCT %s", tok->name);
            break;
        case TK_FIELD:
            /* self.structs bookkeeping intentionally omitted: confirmed dead
             * (only consumed by the also-dead _struct_field_type/
             * _array_field_stride methods -- see build notes). */
            break;
        case TK_GLOBAL:
            gen_emit_global(g, tok->name, tok->type, tok->value);
            break;
        case TK_FUNC_DEF:
            gen_begin_function(g, tok);
            break;
        case TK_BLOCK_CLOSE:
            gen_end_block(g);
            break;
        case TK_VAR_DECL:
            if (g->func) gen_emit_local_decl(g, tok);
            break;
        case TK_ASSIGN:
            if (g->func) gen_emit_assign(g, tok);
            break;
        case TK_RETURN:
            if (g->func) gen_emit_return(g, tok);
            break;
        case TK_TUPLE_RECV:
            if (g->func) gen_emit_tuple_recv(g, tok);
            break;
        case TK_IF:
            if (g->func) gen_emit_if(g, tok);
            break;
        case TK_ELSE:
            if (g->func) gen_emit_else(g);
            break;
        case TK_LOOP:
            if (g->func) gen_emit_loop(g, tok);
            break;
        case TK_CALL:
            if (g->func) emit_call(tok->func, tok->args ? tok->args : "", g->func, &g->out);
            break;
        case TK_BARRIER:
            gen_emit(g, "\tDSB\tSY");
            gen_emit(g, "\tISB");
            break;
        case TK_SCOPE:
            if (g->func) emit_scope(tok->args, g->func, &g->out);
            break;
        case TK_VALIDATE: {
            if (!g->func) break;
            StrVec split = split_ws_literal_ws(tok->args ? tok->args : "", G_DASH);
            StrVec arg_list; sv_init(&arg_list);
            for (size_t i = 0; i < split.count; i++) {
                char *s = py_strip(split.items[i]);
                if (s[0] != 0) sv_push_owned(&arg_list, s); else free(s);
            }
            sv_free(&split);
            for (size_t i = 0; i < arg_list.count && i < 4; i++) {
                char reg[8]; snprintf(reg, sizeof(reg), "X%zu", i);
                emit_load_value(arg_list.items[i], reg, g->func, &g->out, "UINT64");
            }
            sv_free(&arg_list);
            gen_emit(g, "\tSMC\t#0");
            break;
        }
        case TK_NOP:
            gen_emit(g, "\tNOP");
            break;
        default:
            break;
    }
}

static char *gen_run(Generator *g, TokenVec *tokens) {
    gen_emit_file_header(g);

    char *cur_struct = NULL;
    for (size_t i = 0; i < tokens->count; i++) {
        Token *tok = &tokens->items[i];
        if (tok->kind == TK_STRUCT_DEF) {
            free(cur_struct); cur_struct = xstrdup(tok->name);
            struct_table_setdefault(cur_struct);
        } else if (tok->kind == TK_FIELD && cur_struct != NULL) {
            StructDefEntry *sd = struct_table_setdefault(cur_struct);
            struct_def_set_field(sd, tok->name, tok->type);
        } else if (tok->kind == TK_BLOCK_CLOSE && cur_struct != NULL) {
            free(cur_struct); cur_struct = NULL;
        }
    }
    free(cur_struct);

    for (size_t i = 0; i < tokens->count; i++) {
        Token *tok = &tokens->items[i];
        if (g->pending_if_end != NULL && tok->kind != TK_ELSE && tok->kind != TK_COMMENT) {
            gen_emit_fmt(g, "%s:", g->pending_if_end);
            free(g->pending_if_end); g->pending_if_end = NULL;
        }
        gen_dispatch(g, tok);
    }
    if (g->pending_if_end != NULL) {
        gen_emit_fmt(g, "%s:", g->pending_if_end);
        free(g->pending_if_end); g->pending_if_end = NULL;
    }

    gen_emit_file_footer(g);
    return sv_join(&g->out, "\n");
}

/* ---------------------------------------------------------------------------
 * Top-level API: assemble_uagl / assemble_file / assemble_batch / main.
 * ------------------------------------------------------------------------ */
static void token_free(Token *t) {
    free(t->name); free(t->params_raw); free(t->type); free(t->value); free(t->target);
    free(t->cond); free(t->func); free(t->args); free(t->text); free(t->var1); free(t->var2);
}
static void tv_free(TokenVec *v) {
    for (size_t i = 0; i < v->count; i++) token_free(&v->items[i]);
    free(v->items);
}
static void gen_dispose(Generator *g) {
    sv_free(&g->out);
    free(g->source_name);
    for (size_t i = 0; i < g->block_count; i++) {
        free(g->block_stack[i].kind); free(g->block_stack[i].name);
        free(g->block_stack[i].else_label); free(g->block_stack[i].end_label); free(g->block_stack[i].top_label);
    }
    free(g->block_stack);
    for (size_t i = 0; i < g->globals_count; i++) { free(g->globals[i].name); free(g->globals[i].type); free(g->globals[i].value); }
    free(g->globals);
    for (size_t i = 0; i < g->rodata_count; i++) { free(g->rodata[i].label); buf_free(&g->rodata[i].payload); free(g->rodata[i].original); }
    free(g->rodata);
    free(g->pending_if_end);
    funcstate_free(g->func);
}

static char *assemble_uagl_text(const char *uagl_src_text, const char *source_name) {
    TokenVec tokens = lex_uagl(uagl_src_text);
    Generator g; gen_init(&g, source_name);
    char *result = gen_run(&g, &tokens);
    tv_free(&tokens);
    gen_dispose(&g);
    return result;
}

typedef struct { bool ok; char *error; char *asm_text; } AssembleResult;

/* bytes-input variant of assemble_uagl (auto-detects a .uaglbr container via
 * its magic prefix, independent of the source_name's own extension --
 * mirrors the original exactly, including the ValueError text). Not
 * reachable from the CLI (assemble_file always supplies already-decoded
 * text via load_uagl_source), but implemented for full API fidelity. */
static AssembleResult assemble_uagl_bytes(const unsigned char *raw, size_t raw_len, const char *source_name_in) {
    AssembleResult r; memset(&r, 0, sizeof(r));
    size_t magic_len = strlen(UAGLBR_MAGIC);
    bool has_magic = raw_len >= magic_len && memcmp(raw, UAGLBR_MAGIC, magic_len) == 0;
    char *source_name = xstrdup(source_name_in);
    if (str_ends_with(source_name, ".uaglbr") && !has_magic) {
        r.ok = false; r.error = xstrdup("invalid UAGL Braille container magic");
        free(source_name);
        return r;
    }
    char *text_owned;
    if (has_magic) {
        UaglResult dr = decode_uaglbr_bytes(raw, raw_len);
        if (!dr.ok) { r.ok = false; r.error = dr.error; free(source_name); return r; }
        if (str_ends_with(source_name, ".uaglbr")) {
            source_name[strlen(source_name) - strlen(".uaglbr")] = 0;
            if (!str_ends_with(source_name, ".uagl")) {
                char *tmp = xsprintf("%s.uagl", source_name);
                free(source_name); source_name = tmp;
            }
        }
        text_owned = xstrndup(dr.value.data, dr.value.len); /* strict-valid by construction */
        buf_free(&dr.value);
    } else {
        Buf sanitized;
        utf8_sanitize_replace(raw, raw_len, &sanitized);
        text_owned = xstrndup(sanitized.data, sanitized.len);
        buf_free(&sanitized);
    }
    r.asm_text = assemble_uagl_text(text_owned, source_name);
    r.ok = true;
    free(text_owned); free(source_name);
    return r;
}

typedef struct {
    bool ok; char *error;
    char *src, *out, *source_name; bool uaglbr_decoded;
    long lines_in, lines_out;
} FileResult;

static bool make_dirs(const char *path) {
    /* mkdir -p for the PARENT directory of `path` (mirrors
     * Path(out_path).parent.mkdir(parents=True, exist_ok=True)). */
    const char *slash = strrchr(path, '/');
    if (!slash) return true; /* no parent component */
    size_t n = (size_t)(slash - path);
    if (n == 0) return true;
    char *dir = xstrndup(path, n);
    char *p = dir;
    for (size_t i = 1; i <= strlen(dir); i++) {
        if (dir[i] == '/' || dir[i] == 0) {
            char save = dir[i];
            dir[i] = 0;
            if (dir[0] != 0) mkdir(dir, 0755);
            dir[i] = save;
        }
    }
    (void)p;
    bool ok = true;
    free(dir);
    return ok;
}

static FileResult assemble_file_c(const char *src_path, const char *out_path) {
    FileResult r; memset(&r, 0, sizeof(r));
    LoadResult lr = load_uagl_source(src_path);
    if (!lr.ok) { r.ok = false; r.error = lr.error; return r; }
    char *asm_text = assemble_uagl_text(lr.source_text.data, lr.source_name);

    make_dirs(out_path);
    FILE *f = fopen(out_path, "wb");
    if (!f) {
        r.ok = false;
        r.error = xsprintf("[Errno %d] %s: '%s'", errno, strerror(errno), out_path);
        free(asm_text); buf_free(&lr.source_text); free(lr.source_name);
        return r;
    }
    fwrite(asm_text, 1, strlen(asm_text), f);
    fclose(f);

    r.ok = true;
    r.src = xstrdup(src_path);
    r.out = xstrdup(out_path);
    r.source_name = xstrdup(lr.source_name);
    r.uaglbr_decoded = lr.was_uaglbr;
    r.lines_in = str_count_char(lr.source_text.data, '\n');
    r.lines_out = str_count_char(asm_text, '\n');
    free(asm_text);
    buf_free(&lr.source_text);
    free(lr.source_name);
    return r;
}

/* Path(p).with_suffix('.s'): replace the final path component's suffix
 * (text from its last '.' onward) with ".s"; if that component has no
 * '.', append ".s". Operates only on the final component, matching
 * pathlib (a '.' earlier in a directory name is not affected). */
static char *with_suffix_s(const char *path) {
    const char *slash = strrchr(path, '/');
    const char *base = slash ? slash + 1 : path;
    const char *dot = strrchr(base, '.');
    size_t prefix_len = dot ? (size_t)(dot - path) : strlen(path);
    return xsprintf("%.*s.s", (int)prefix_len, path);
}

/* ---- assemble_batch: recursive *.uagl / *.uaglbr collection, sorted,
 * sequential processing (thread ordering doesn't affect per-file output
 * bytes or the final aggregate counts -- see build notes). ---- */
typedef struct { char **items; size_t count, cap; } PathList;
static void pl_push(PathList *pl, const char *p) {
    if (pl->count == pl->cap) { pl->cap = pl->cap ? pl->cap*2 : 64; pl->items = (char**)realloc(pl->items, pl->cap*sizeof(char*)); }
    pl->items[pl->count++] = xstrdup(p);
}
static int pathcmp(const void *a, const void *b) { return strcmp(*(const char**)a, *(const char**)b); }
static void collect_uagl_files(const char *dir, PathList *out) {
    DIR *d = opendir(dir);
    if (!d) return;
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
        char *full = xsprintf("%s/%s", dir, ent->d_name);
        struct stat st;
        if (stat(full, &st) == 0) {
            if (S_ISDIR(st.st_mode)) {
                collect_uagl_files(full, out);
            } else if (str_ends_with(full, ".uagl") || str_ends_with(full, ".uaglbr")) {
                pl_push(out, full);
            }
        }
        free(full);
    }
    closedir(d);
}
static char *format_with_commas(long long v) {
    Buf b; buf_init(&b);
    char digits[32];
    snprintf(digits, sizeof(digits), "%lld", v < 0 ? -v : v);
    size_t n = strlen(digits);
    if (v < 0) buf_append_char(&b, '-');
    for (size_t i = 0; i < n; i++) {
        if (i > 0 && (n - i) % 3 == 0) buf_append_char(&b, ',');
        buf_append_char(&b, digits[i]);
    }
    return b.data;
}
static void assemble_batch_c(const char *uagl_dir, const char *out_dir) {
    PathList files; memset(&files, 0, sizeof(files));
    collect_uagl_files(uagl_dir, &files);
    qsort(files.items, files.count, sizeof(char*), pathcmp);

    size_t total = files.count;
    printf("Assembling %zu UAGL files " G_RIGHTARROW " AArch64...\n", total);

    size_t ok = 0, errors = 0;
    long long total_asm_lines = 0;
    size_t dirlen = strlen(uagl_dir);
    for (size_t i = 0; i < files.count; i++) {
        const char *f = files.items[i];
        const char *rel = f;
        if (strncmp(f, uagl_dir, dirlen) == 0) {
            rel = f + dirlen;
            while (*rel == '/') rel++;
        }
        char *rel_s = with_suffix_s(rel);
        char *outpath = xsprintf("%s/%s", out_dir, rel_s);
        free(rel_s);
        FileResult r = assemble_file_c(f, outpath);
        free(outpath);
        if (r.ok) { ok++; total_asm_lines += r.lines_out; free(r.src); free(r.out); free(r.source_name); }
        else { errors++; free(r.error); }
    }
    printf("  OK: %zu/%zu | Errors: %zu\n", ok, total, errors);
    char *commafmt = format_with_commas(total_asm_lines);
    printf("  Total ASM lines: %s\n", commafmt);
    free(commafmt);
    for (size_t i = 0; i < files.count; i++) free(files.items[i]);
    free(files.items);
}

#ifndef UAGL_NO_MAIN
int main(int argc, char **argv) {
    uaglbr_maps_init();
    if (argc > 1) {
        char *out_path = with_suffix_s(argv[1]);
        FileResult r = assemble_file_c(argv[1], out_path);
        if (!r.ok) {
            fatal("%s", r.error);
        }
        printf("Output: %s (%ld lines)\n", r.out, r.lines_out);
        free(out_path);
        free(r.src); free(r.out); free(r.source_name);
        return 0;
    }
    fprintf(stderr, "usage: uagl-c FILE.uagl\n");
    return 2;
}
#endif

/*
╔═ Samet Doğan ─ UAGL ─ MÜHÜR 1 ═╗
║  dosya ─ uagl_assembler.c ◇
║  kapsam ─ 230908 bayt ◇
║  tarih ─ 2026-12-28 ◇
║  imza ─ Ed25519 ─ RFC 8032 ─ UAGL 2a74c9cb ◇
║  imza ─ ML-DSA-87 ─ FIPS 204 ─ UAGL 2a74c9cb ◇
║  anahtar ─ feccab47accb68ec15b16e0c508789fb00c77fdc6af4452cf52f8db4d88f17c4 ◇
║
║  0c51be3fa40492ee237dfc42b183eb7f40ebf2781c1a66a5723d201bfb89f6a4d10f1ce06640f77148e226ce7ef9f23ff1038aded1ede0a6b7a8a39657134601
║
║  e6e0023d45405f5cede2976f0eb781158520c397429ea0dad3fe8fc796aa912a429368ed32b4d16a7e891a1300474540517e60023f81cb19c8c917d5a0edc426
║  2944cca393e15d0668caa290d0f8804d18a6ff3c5b8ab3ba180c03b01bba7803a5c646445d881c8ccd488170d350a9c2cd7ee8a2c4ae3d29814e18a57315885f
║  bb6230d67f9af212e7a5fd326da1cf719d7ee86860af82f62a3fb508669e61ec4a08927e882cc43c608472843bb5d00042d597d85b6c90b63e8c89d924d75bce
║  578c150a905b40ae5529919f55df7c89987b7ac010b3d2c9be72aa292ad39d855265073f03ea858b507813f33eaa109f85fadff2d2955c5d8eb95e73d5e7cf62
║  e88e05247bccb887edd882fe2f6886d1ba7a413fb197f00f9619a58574f71e66baa1eeb11a86839b26de6a65c1d2a4f6575680848f8994a8e0b9f2714e8d6b0f
║  245ad5e646614d950dc97372b34cf933df04a5b3b413ee558897f65e4f002faf7cc4afc5d72ad371d1894eee6c46bbc1fa1a0ed1269682daeae02bd07d357213
║  b464c9bc95f3e0c660858424b13d3e96f4c78b006e70aebbab16d27e6c42184067ab8a4b37299841b4a6604d6ac7891ff3f78eb4e785a8dbd3c55e4f6cb35ad2
║  e3cd5c8e79eeae5b044e78b72f10948ad7e9f091086ab93b6971d510f5976fe0bd987aff407041f168309fe5c2c291fe2c2a2a5c3cd8cac118366010c63d8398
║  344d946ca75db4e90b39b33b3d78cfea95f07bee0c448eb6aebe22104f4796bf55d2fd32ce4c8895211bfd5e24ee83b6d8ee892c82e7e14f0bc0c682071d6719
║  4dd0a6a1a8a175b52509b913b8e4463ea8a65cb4cb2a4a78f72db35467bffa614ac56bace4198666de7bd1b184f97621b5b5a1debf280e7da65fd7e2dd8b476f
║  f0993d32fd3116dc259d583540da2c8e1a50334eee3e1a591020c6341070b13522dd07d74c0187a64402ab46c4538407252fe3c799464e41c6bae46bb34d189b
║  01066fe208048e05feb5057578203c51cc2aacac0798f37ea5fdc9e3fab25a8c649926f60d54b94a23fd836df22b9695f548a63d4b28b73ec0aa3c083086954b
║  179145dc82e5e7e24bc7213db7994399b706155fb54531f9ae6925fe64d910b46ad20cc22afcdb17464e11f634c2ef7021a631d3a29dbd515bd55cc8ce3a4891
║  abc437c58b4b6c7cd78d70e64a8d8efc1831530202a4b3db741b7e7e788484bb00c404db10fd54c0e8b154059a0d96a1eccc7faac584773a86e477c24f884ee2
║  f83046f9c9b0a45f6940f941935cdd5a0858a6969aea383c1243047f90684bb6907520a386aa21ce1228899a07881e8596006b19f1cc6989a52f39a6637179fd
║  d8c6ea24b0ee89a914b83f4de79e6c3ab9427cec3fd138595dcd880961d07d8bdcfbb96b8fcd620016adeeb3a628a3b72a43991e89ffd4d6d9c0a06ba3c77b11
║  f41c8ffdef736398284c0348bf7f6a3c7660712eac3e7dc04a9f63690bc8ed5febd0d6ad4f2fb756e66e56e799fe6ea5d587c59e345f2704acdc529406a773d9
║  59a73c612058e2a1095c1b0878cc3bbee665fe9b604baa9173e45542e684e3df873c45c58388721037f5c06157b7d562bf6c8d13f4ab86849be6ffd30a55a1a1
║  d28e66575afcd6481abc9c02208cf9ffa8f9fd1343b40fae9076d1dc0c33e6e2c6ab833649f243e44600b85d421cf1ccd8be12970a06b3e18875ef16899fbfc3
║  9688ffea68b7bc354dccc4f55f942cbd3a57989c5c1c239650abea0213263b5fed28c52e7db58fdf3673de7bde16864bc1a5498893951132ffadb98fdb212eba
║  58802939d8a7d877a02a054db0e7f1b57af7f2219f9889d84709741d345486a6604fdf951631b1b5472d5c6c68cf35334d6b737525fe14e94f9c39c6e2ece25f
║  3c2a646a99a645fcb141fa95d7a93d448206469c12f6a7b16f561975a3803d5da06e240766376520b5487a9e6320a987aeca8ad51b6a83d7821c7809c0a720e7
║  bba7b7a0f2f43e0674e7ff0227aad1040137e93d637c6f0a9961daaedf32156d199012282c71e96945856bb1ab003842c0c26a582535107b8a7198ea80635ad7
║  0e8b77b73b7a03180039f8f94edb5416d879665ff548174edc27e658b35e17a7e25c5a4069a76818ef48538efa8f5f30b25da3ce57dfcf34a1eb2c17226ac160
║  b8f41580f16b2fbfd71cb4c3142d9cf94ff840c58b847159c64998555156125481978bdd03a1b8a7de69d4d3988fa9d5d88fc09bc8e6dc5f9dd83053aab0d6b8
║  7139776f39f0534832a0bd6a4a783cbfae139cbf728604ddd9dfcc20b78e07b4f8a7d44551b9bc3aa067884e388bab0855b46ff360b1a2e30c0d7b228b2c80a7
║  f33fb156e9c3287685fe0cbdd041f2a0476810288d85c7df413336794bd17ce3b36df26819a2ddd006c7b62ee59a17698f8706b4ec16728057f90e33231e2ec4
║  6b5132036e246ea5731915651505c7c993960d664195472527be37c4ea3724c0853a6fd10645cc6eaeeb1caac2f830b3990cf711653307d3d55dc8d7feeb5f11
║  4c25a1af456bf45237fb6392c27adac2e89173a6b12aff1dabc86729aa9be09f174426fd2d97099a6ab5bf787fd4f104d1f32e7db7e7013ace412e879bd67e2f
║  a6d2be9969ebd18402345474550f270d0bbea1a6e7965f31ea63124753e543ff39c1b6bfdc2ffc06d8f0c822747c8dc83e913616930d65520d0d0e6dc915cf12
║  6e5c7de23bf502652fc98eef081352f1771118c534939b4ade10a5cc3ad3d54e3db6d6786b39387c4ad0f951e4e094898d43906f00bfdfb2475908498f114263
║  ab97fb6e839f3a2af1670ad945890c2104ee43ddbf6ddb01a0fdfc19b985b509e2c85e0b75319c1bb9c7daba5503345626566ced6f1588c0163c641659606124
║  85e7c987cfe6adc8a6a767abc677c9515ac84c3f81272e432f390066256e0fc2a7818ec468d8de56f61b9e330218d79fad2296f1ec9b0778fe4244d1278758c6
║  2f0aec28d9f560a7bb8949c353cdc5f1e6f1102d21641b3d25cf0b79e622c219027ee52b36a1d3f2b3a34067ff19ed233dc675ab8a1f6eff7e0629f5126a58db
║  49daf749d1c2ad0b6a4f53c7d870d202561f36f581a4ea1c4054e0d91a9f563dd7098ff52cae47a844f1b26d09ce4731d3470e3abadbcfb1d8f0de64fe275028
║  32edfdee526757fc6a3d604a250353c73790822f0e79fd4b67ccba5f26c029ed6fa67e3a4f848f4bee77690e9e5c879640d2523106a42a07c8f81b79e93a8e9e
║  e0e60553ac7e28ea65d2cb21a4f88827856271b986c11097cbb070d090c8ff755a078263805e80dee84f9bd288788277d829eea5021983ee1536bfb74932f96b
║  d7aac54c8189a2ff45b2498995c34190a5ef676804f9ef759726ec6547dcbe6198aa2937ec4f674c5687e913c5c5d3b8d49adefaca5084635d8af2bcf89ea0b1
║  08a14f72bfb29eeaa8740b919137849a285bafff24ba6fe86886f3580fccda6eb370a325bab6ea433efc2cd7c34039f4a441f6a6383ad5be2aae28190a67dc1e
║  e78c5121366670963765650279840b66850c4b269052cad94df038ae0a27cfeb171fb08d5f0adba80675a89b5e9a2a2c9ff06e4734a91fc0e352b29ff3753131
║  051ba0d232c4de8240e0cf85102f0d039ab538f48ca9c1a3216b193e2343434330f2a8fb324064c009ad86007dda4157b75f51ebde38a0b1a919a796b19efa54
║  f3572d24621c521fb588dea4bc106d98d61b4ffe551e1c70ca7f4b8f31903549338a0156824ef8b824c5793936497c536b147aa6bab850a0d665c947950a8094
║  6ede71b4b03b8de508cad0db9098af188558aa7a682b6d7c03c4d90a314379f2ef23c5d5ed5be47d9e9011a1104ef614a939308adf41c09015e420e071b5fcf1
║  321f09b9c6e7da436e8fd50112214374f86372c5d687df32dd4d21c99ad332dbb118565462a8fe2f0a4658560b2b4e2a65996f391ee98f537ebf5f9f94ac6ac6
║  ec8b4b8395a36b4f05aca1836b92771198c5433be0ecff9c95cc0b4164b266b855a2e73b16a5c80277a88adfa1d1b9a38bb54a73baa7c53dfdf7da37a58e81bf
║  b0e27a81d6e2448ef625931264a8d6ee378f1d8678d0de79c91a11b0316a7640fa498bab3f8468684c454d817fd1d91181155860138a58e0eef484de813a9f35
║  c24bbf1b417a9db969ffd02a885da59c2caf76f1cf86c01529afbd02cb5511fded52d5162cc6c69afb1fae9f7f4a255801c25691473ba1266d256a21173ac177
║  ea406dd9f74a5c8c3cff153bf4cd944c8da7d211d02ae040dec2575811797802e94619266a2bfc93824ca2cd1618865ea285acdbfc288f1fd88a66e6d9c138a8
║  1c9e3a179ea3ad16cd782130290afc2b2a8911af7c278c1c32c920337e55a7b1805a9e433624bf57cae1a132eb9f1e235b8298eb41b730466e22bc6d193f33dd
║  8cd23d61ba7390cc08349c2d1dcf89de00719d2795780890dd8370901afe6e22f1665ec50d125b58a332e30abac3d29d29569a1a6cb6c25f33763bdc9ee4841b
║  a5e0708a5f3b89f491d66df12033c734a2504f229c26caa2ef0af56d46318c0e2488ab2c829baf53e7dc536a5ea314902856f8b24fb6ce93ce9ed6f83767690c
║  465f3f9e2c736f41e0281374d8fb8d84c8d1733484f9d789f1cf6e3f0d62e846cf0cbeb559257328b76f4a66b8bdea4ec5a31957ba88069c6e0f9c2a4a0359ca
║  3bc62cd2b8d6cc8cd37ebb4b83e5c36a09281243f42d9345c3c4aebecd33224eebc4d99cc0caa4cf5518e230184d1f0cf90cb34fc2cfaf1e86acdf807b2f7eb9
║  a4860752d3d818b05db687e3f7dba69ca5fd893bb87930ec9227da115530a98b94f8a00fe995a92854b5fe7462b0f7c0ad5f25af3c7f1740a9cc052de57406f4
║  74d630e8052cc3e14972e5fdc81e499d9e868c227edd3470afd6cc726d57b2b432b8901779bb4f22b4478206a71895d86745a6e4ac182cd13334e9c1abd5f5f7
║  7ef7ec1e418d957cdce2e4e13270cf713c667a7e5886c573b41a78a060c31b6b7db6b011f1bf33582ad194df428d6fcdad1e35357a7aa82a8bb3c321984877a5
║  4c93f27119b04bf1109aea72fb98d51f745bb1df9412b4105d7a7cf781097daf19ce594c74ac9d25fc0145a3af8d9ad776b714131756ff3fed329acfa59747d5
║  d9a83a388b3484b14eed4d61efb7627c038f5394acb8fb64129dfd993698aa325084b9002f9bbff3d65a37450843dc128605613a81613682eb58265cbd12b5f6
║  7df7736fbfbd231a708c86d5c4bd25446c44085d92b55cb30137a3acbfa98e96946abe5a72a5264cfcd1020c3240f0b3211dc3a6027f6b7682600d26ab2115e3
║  f82fd419a268ba56b5443f10833c58a28bf6ee024b7e8aa81546dec3ea8b68255807cf7c930704273db936cad2daee7504e8012b3d26775decf1071254197aa8
║  bff9eb62702d54c2fc865203651e65b7649505b036d0bc76501809b90b13ce9fbd45c7ba6f7204b97acc6c287e618e8c50d67eff6aa68d4f15883fa9722b84ad
║  2d338887df2eaf4e679bef0b8744aaa4d457534e3a9b9fd3e8d92fc758fe9a3f580f336b005ad5236f98c5a883b702bccf878c5e70d5382e872c12b7fb031beb
║  8ce70b3294b7ca71180be025b5abadb445a17f8ac4159e5496814bdc59d633aec4f442a635ba391e674fa52a1db8197722284d0cd590e1c30109515b75723c29
║  263e99b46eb171049ad5563d052a276f020a72da209929be21e2188ed76d7b45a3c217ed944dc7422b2dce2a0a3a66d1d0eef95b7629a23d182bd35ab9290cf8
║  2921dd210ffb4e63e2743bfcb8b670bf462fb397b66a8cf7f8994661649218a66bfdc8e37a767bfa0d02a7eb8bbbba3b1f4d4a0b639cced9522b1c46c6cb8381
║  e2f7c90961429245b60fd1defa31def7aa24136a3c84ee5bca47b2988a5638df913083f8395f17e47bf2b1062fb691cda1cb10b9fc1d4ac6822b88efb075e1bb
║  389f1662ad0595ecd96c7b5e4d6aca0d067a42a905d3420894d70171726731ac1a7e420f89ca7999948ca16dffd490fc2acb2c1b46dfe53577e8f6e45b536d1f
║  d4cfaf2b89af69ad188a6525fa191d6c85a8490908f00d0467ba688b9198c30a212fe805405b448c581d893419178a1b47bdcbaf9de2a8439d2570ca97c178ef
║  30f97b69b7b6e7d4ad38b64ed9c67934f27050e8c3b18c75fb453a01994bd6900336e01bf518a07db1e773a2a9e4e3ee4e6ab0b8d57190e7607ce532fbd1cef7
║  245b3db7f2b314bcef979723b3dd2403fb0dfc99b2a2548f9e05ac96749d6fc929158e8a3688933e2a6ed645edeaa7c1fde43fb54946435cdedeeaf29fcc908a
║  f3616fccb3fd9ef9ea6a651500a756b680f65e9f44a246f2d65733ba8558281fc0920d8d1d78f6af94697e876d1dbaa11ea33ae54b91ffa7786b5044dbdb4444
║  1f47495cccce21354c96b956657c8daae80c5b93a9c4cbebee092b3c666bbcd8eaf901335264779ddf02082425456eb3b9d7f970b5b8cdfdff00000000000000
║  0000000000000000000000060b111922293339
╚═══ 1 ═══╝
*/
