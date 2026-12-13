/*
 * Independent strict ISO C11 exact integer/interval Krawczyk & Poincare-Hopf
 * certifier for 3D harmonic polynomial gradient equilibria (grad h = 0, Delta h = 0).
 *
 * Zero external libraries. Zero floating-point arithmetic in verification logic
 * (only double wall-clock timing in --bench output).
 *
 * Build (-O3):
 *   cc -std=c11 -Wall -Wextra -Werror -O3 harmonic_cert.c -o harmonic_cert
 * Build (ASan + UBSan):
 *   cc -std=c11 -Wall -Wextra -Werror -O1 -g -fsanitize=address,undefined \
 *      -fno-omit-frame-pointer harmonic_cert.c -o harmonic_cert_asan
 *
 * Usage:
 *   ./harmonic_cert [--bench N] <cert1.json> [cert2.json ...]
 */

#include <ctype.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ============================================================================
 * 1. Arbitrary-precision signed BigInt (base 2^32, dynamic limbs)
 * ============================================================================ */

typedef struct {
    int sign;        /* 0 for zero, +1 for positive, -1 for negative */
    size_t len;
    size_t cap;
    uint32_t *limbs; /* little-endian base 2^32 */
} BigInt;

static void die_oom(void) {
    fprintf(stderr, "FATAL: out of memory\n");
    exit(2);
}

static void bi_init(BigInt *a) {
    a->sign = 0;
    a->len = 0;
    a->cap = 0;
    a->limbs = NULL;
}

static void bi_free(BigInt *a) {
    free(a->limbs);
    a->limbs = NULL;
    a->len = 0;
    a->cap = 0;
    a->sign = 0;
}

static void bi_reserve(BigInt *a, size_t need) {
    if (need <= a->cap) {
        return;
    }
    size_t nc = a->cap ? a->cap : 4;
    while (nc < need) {
        if (nc > (SIZE_MAX / 2)) {
            die_oom();
        }
        nc *= 2;
    }
    uint32_t *nl = (uint32_t *)realloc(a->limbs, nc * sizeof(uint32_t));
    if (!nl) {
        die_oom();
    }
    a->limbs = nl;
    a->cap = nc;
}

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->limbs[a->len - 1] == 0) {
        a->len--;
    }
    if (a->len == 0) {
        a->sign = 0;
    }
}

static void bi_set_zero(BigInt *a) {
    a->sign = 0;
    a->len = 0;
}

static void bi_set_u64(BigInt *a, uint64_t v) {
    if (v == 0) {
        bi_set_zero(a);
        return;
    }
    bi_reserve(a, 2);
    a->limbs[0] = (uint32_t)(v & 0xFFFFFFFFu);
    if (v >> 32) {
        a->limbs[1] = (uint32_t)(v >> 32);
        a->len = 2;
    } else {
        a->len = 1;
    }
    a->sign = 1;
}

static void bi_set_i64(BigInt *a, int64_t v) {
    if (v == 0) {
        bi_set_zero(a);
        return;
    }
    if (v > 0) {
        bi_set_u64(a, (uint64_t)v);
        a->sign = 1;
    } else {
        uint64_t uv = (uint64_t)(-(v + 1)) + 1u;
        bi_set_u64(a, uv);
        a->sign = -1;
    }
}

static void bi_copy(BigInt *dst, const BigInt *src) {
    if (dst == src) {
        return;
    }
    bi_reserve(dst, src->len);
    if (src->len > 0) {
        memcpy(dst->limbs, src->limbs, src->len * sizeof(uint32_t));
    }
    dst->len = src->len;
    dst->sign = src->sign;
}

static void bi_neg_inplace(BigInt *a) {
    if (a->sign != 0) {
        a->sign = -a->sign;
    }
}

static void bi_abs_copy(BigInt *dst, const BigInt *src) {
    bi_copy(dst, src);
    if (dst->sign < 0) {
        dst->sign = 1;
    }
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) {
        return a->len < b->len ? -1 : 1;
    }
    for (size_t i = a->len; i > 0; i--) {
        uint32_t av = a->limbs[i - 1];
        uint32_t bv = b->limbs[i - 1];
        if (av != bv) {
            return av < bv ? -1 : 1;
        }
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) {
        return a->sign < b->sign ? -1 : 1;
    }
    if (a->sign == 0) {
        return 0;
    }
    int c = bi_cmp_abs(a, b);
    return a->sign > 0 ? c : -c;
}

static bool bi_is_zero(const BigInt *a) {
    return a->sign == 0;
}

static void bi_add_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    size_t n = a->len > b->len ? a->len : b->len;
    BigInt tmp;
    bi_init(&tmp);
    bi_reserve(&tmp, n + 1);
    uint64_t carry = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t av = i < a->len ? a->limbs[i] : 0;
        uint64_t bv = i < b->len ? b->limbs[i] : 0;
        uint64_t s = av + bv + carry;
        tmp.limbs[i] = (uint32_t)(s & 0xFFFFFFFFu);
        carry = s >> 32;
    }
    if (carry) {
        tmp.limbs[n] = (uint32_t)carry;
        tmp.len = n + 1;
    } else {
        tmp.len = n;
    }
    tmp.sign = tmp.len ? 1 : 0;
    bi_norm(&tmp);
    bi_copy(out, &tmp);
    bi_free(&tmp);
}

/* Requires |a| >= |b| */
static void bi_sub_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt tmp;
    bi_init(&tmp);
    bi_reserve(&tmp, a->len);
    int64_t borrow = 0;
    for (size_t i = 0; i < a->len; i++) {
        int64_t av = (int64_t)a->limbs[i];
        int64_t bv = (i < b->len) ? (int64_t)b->limbs[i] : 0;
        int64_t d = av - bv - borrow;
        if (d < 0) {
            d += ((int64_t)1 << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        tmp.limbs[i] = (uint32_t)d;
    }
    tmp.len = a->len;
    tmp.sign = 1;
    bi_norm(&tmp);
    bi_copy(out, &tmp);
    bi_free(&tmp);
}

static void bi_add(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0) {
        bi_copy(out, b);
        return;
    }
    if (b->sign == 0) {
        bi_copy(out, a);
        return;
    }
    if (a->sign == b->sign) {
        int s = a->sign;
        bi_add_abs(out, a, b);
        if (out->sign != 0) {
            out->sign = s;
        }
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_set_zero(out);
        } else if (c > 0) {
            int s = a->sign;
            bi_sub_abs(out, a, b);
            if (out->sign != 0) {
                out->sign = s;
            }
        } else {
            int s = b->sign;
            bi_sub_abs(out, b, a);
            if (out->sign != 0) {
                out->sign = s;
            }
        }
    }
}

static void bi_sub(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt nb;
    bi_init(&nb);
    bi_copy(&nb, b);
    bi_neg_inplace(&nb);
    bi_add(out, a, &nb);
    bi_free(&nb);
}

static void bi_mul(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_set_zero(out);
        return;
    }
    size_t n = a->len + b->len;
    BigInt tmp;
    bi_init(&tmp);
    bi_reserve(&tmp, n);
    memset(tmp.limbs, 0, n * sizeof(uint32_t));
    for (size_t i = 0; i < a->len; i++) {
        uint64_t av = a->limbs[i];
        uint64_t carry = 0;
        for (size_t j = 0; j < b->len; j++) {
            uint64_t cur = (uint64_t)tmp.limbs[i + j] + av * (uint64_t)b->limbs[j] + carry;
            tmp.limbs[i + j] = (uint32_t)(cur & 0xFFFFFFFFu);
            carry = cur >> 32;
        }
        tmp.limbs[i + b->len] = (uint32_t)carry;
    }
    tmp.len = n;
    tmp.sign = a->sign * b->sign;
    bi_norm(&tmp);
    bi_copy(out, &tmp);
    bi_free(&tmp);
}

static void bi_mul_u32_add(BigInt *a, uint32_t m, uint32_t add_v) {
    if (a->sign == 0) {
        if (add_v > 0) {
            bi_set_u64(a, add_v);
        }
        return;
    }
    bi_reserve(a, a->len + 1);
    uint64_t carry = add_v;
    for (size_t i = 0; i < a->len; i++) {
        uint64_t v = (uint64_t)a->limbs[i] * (uint64_t)m + carry;
        a->limbs[i] = (uint32_t)(v & 0xFFFFFFFFu);
        carry = v >> 32;
    }
    if (carry) {
        a->limbs[a->len++] = (uint32_t)carry;
    }
    bi_norm(a);
}

static void bi_pow_u32(BigInt *out, const BigInt *base, unsigned int exp) {
    BigInt res, b;
    bi_init(&res);
    bi_init(&b);
    bi_set_u64(&res, 1);
    bi_copy(&b, base);
    while (exp > 0) {
        if (exp & 1u) {
            bi_mul(&res, &res, &b);
        }
        exp >>= 1u;
        if (exp > 0) {
            bi_mul(&b, &b, &b);
        }
    }
    bi_copy(out, &res);
    bi_free(&res);
    bi_free(&b);
}

static size_t bi_bitlen(const BigInt *a) {
    if (a->len == 0) {
        return 0;
    }
    uint32_t top = a->limbs[a->len - 1];
    size_t bits = (a->len - 1) * 32;
    while (top > 0) {
        bits++;
        top >>= 1;
    }
    return bits;
}

static void bi_shl1(BigInt *a) {
    if (a->sign == 0) {
        return;
    }
    bi_reserve(a, a->len + 1);
    uint32_t carry = 0;
    for (size_t i = 0; i < a->len; i++) {
        uint32_t next_c = a->limbs[i] >> 31;
        a->limbs[i] = (a->limbs[i] << 1) | carry;
        carry = next_c;
    }
    if (carry) {
        a->limbs[a->len++] = carry;
    }
}

static void bi_shr1(BigInt *a) {
    if (a->sign == 0) {
        return;
    }
    uint32_t carry = 0;
    for (size_t i = a->len; i > 0; i--) {
        uint32_t next_c = a->limbs[i - 1] & 1u;
        a->limbs[i - 1] = (a->limbs[i - 1] >> 1) | (carry << 31);
        carry = next_c;
    }
    bi_norm(a);
}

static bool bi_is_even(const BigInt *a) {
    return a->len == 0 || ((a->limbs[0] & 1u) == 0);
}

static bool bi_get_bit(const BigInt *a, size_t bit) {
    size_t limb = bit / 32;
    size_t off = bit % 32;
    if (limb >= a->len) {
        return false;
    }
    return ((a->limbs[limb] >> off) & 1u) != 0;
}

static void bi_set_bit(BigInt *a, size_t bit) {
    size_t limb = bit / 32;
    size_t off = bit % 32;
    if (limb >= a->len) {
        bi_reserve(a, limb + 1);
        for (size_t i = a->len; i <= limb; i++) {
            a->limbs[i] = 0;
        }
        a->len = limb + 1;
        if (a->sign == 0) {
            a->sign = 1;
        }
    }
    a->limbs[limb] |= (uint32_t)1u << off;
}

/* Unsigned binary division: q = |a| / |b|, r = |a| % |b|. Requires |b| > 0. */
static void bi_divmod_abs(BigInt *q, BigInt *r, const BigInt *a, const BigInt *b) {
    BigInt qq, rr;
    bi_init(&qq);
    bi_init(&rr);
    size_t nbits = bi_bitlen(a);
    for (size_t i = nbits; i > 0; i--) {
        bi_shl1(&rr);
        if (bi_get_bit(a, i - 1)) {
            if (rr.sign == 0) {
                bi_set_u64(&rr, 1);
            } else {
                rr.limbs[0] |= 1u;
            }
        }
        if (bi_cmp_abs(&rr, b) >= 0) {
            bi_sub_abs(&rr, &rr, b);
            bi_set_bit(&qq, i - 1);
        }
    }
    bi_norm(&qq);
    bi_norm(&rr);
    if (q) {
        bi_copy(q, &qq);
    }
    if (r) {
        bi_copy(r, &rr);
    }
    bi_free(&qq);
    bi_free(&rr);
}

/* Stein's binary GCD for positive/non-negative BigInts */
static void bi_gcd(BigInt *out, const BigInt *a_in, const BigInt *b_in) {
    BigInt u, v;
    bi_init(&u);
    bi_init(&v);
    bi_abs_copy(&u, a_in);
    bi_abs_copy(&v, b_in);
    if (bi_is_zero(&u)) {
        bi_copy(out, &v);
        bi_free(&u);
        bi_free(&v);
        return;
    }
    if (bi_is_zero(&v)) {
        bi_copy(out, &u);
        bi_free(&u);
        bi_free(&v);
        return;
    }
    size_t shift = 0;
    while (bi_is_even(&u) && bi_is_even(&v)) {
        bi_shr1(&u);
        bi_shr1(&v);
        shift++;
    }
    while (bi_is_even(&u)) {
        bi_shr1(&u);
    }
    while (!bi_is_zero(&v)) {
        while (bi_is_even(&v)) {
            bi_shr1(&v);
        }
        if (bi_cmp_abs(&u, &v) > 0) {
            BigInt tmp = u;
            u = v;
            v = tmp;
        }
        bi_sub_abs(&v, &v, &u);
    }
    for (size_t i = 0; i < shift; i++) {
        bi_shl1(&u);
    }
    bi_copy(out, &u);
    bi_free(&u);
    bi_free(&v);
}

static void bi_lcm(BigInt *out, const BigInt *a, const BigInt *b) {
    if (bi_is_zero(a) || bi_is_zero(b)) {
        bi_set_zero(out);
        return;
    }
    BigInt g, q;
    bi_init(&g);
    bi_init(&q);
    bi_gcd(&g, a, b);
    bi_divmod_abs(&q, NULL, a, &g);
    bi_mul(out, &q, b);
    if (out->sign < 0) {
        out->sign = 1;
    }
    bi_free(&g);
    bi_free(&q);
}

static bool bi_parse_dec(BigInt *out, const char *s, size_t len) {
    while (len > 0 && isspace((unsigned char)*s)) {
        s++;
        len--;
    }
    while (len > 0 && isspace((unsigned char)s[len - 1])) {
        len--;
    }
    if (len == 0) {
        return false;
    }
    int sign = 1;
    size_t pos = 0;
    if (s[pos] == '-') {
        sign = -1;
        pos++;
    } else if (s[pos] == '+') {
        pos++;
    }
    if (pos >= len) {
        return false;
    }
    bi_set_zero(out);
    for (; pos < len; pos++) {
        unsigned char ch = (unsigned char)s[pos];
        if (!isdigit(ch)) {
            return false;
        }
        bi_mul_u32_add(out, 10u, (uint32_t)(ch - '0'));
    }
    if (out->sign != 0) {
        out->sign = sign;
    }
    return true;
}

/* ============================================================================
 * 2. Exact BigInt closed interval arithmetic [lo, hi]
 * ============================================================================ */

typedef struct {
    BigInt lo;
    BigInt hi;
} BInterval;

static void biv_init(BInterval *iv) {
    bi_init(&iv->lo);
    bi_init(&iv->hi);
}

static void biv_free(BInterval *iv) {
    bi_free(&iv->lo);
    bi_free(&iv->hi);
}

static void biv_set_point(BInterval *iv, const BigInt *v) {
    bi_copy(&iv->lo, v);
    bi_copy(&iv->hi, v);
}

static void biv_set_zero(BInterval *iv) {
    bi_set_zero(&iv->lo);
    bi_set_zero(&iv->hi);
}

static void biv_copy(BInterval *dst, const BInterval *src) {
    bi_copy(&dst->lo, &src->lo);
    bi_copy(&dst->hi, &src->hi);
}

static void biv_add(BInterval *out, const BInterval *a, const BInterval *b) {
    bi_add(&out->lo, &a->lo, &b->lo);
    bi_add(&out->hi, &a->hi, &b->hi);
}

static void biv_sub(BInterval *out, const BInterval *a, const BInterval *b) {
    BigInt nlo, nhi;
    bi_init(&nlo);
    bi_init(&nhi);
    bi_sub(&nlo, &a->lo, &b->hi);
    bi_sub(&nhi, &a->hi, &b->lo);
    bi_copy(&out->lo, &nlo);
    bi_copy(&out->hi, &nhi);
    bi_free(&nlo);
    bi_free(&nhi);
}

static void biv_scale(BInterval *out, const BInterval *a, const BigInt *c) {
    BigInt nlo, nhi;
    bi_init(&nlo);
    bi_init(&nhi);
    if (c->sign >= 0) {
        bi_mul(&nlo, &a->lo, c);
        bi_mul(&nhi, &a->hi, c);
    } else {
        bi_mul(&nlo, &a->hi, c);
        bi_mul(&nhi, &a->lo, c);
    }
    bi_copy(&out->lo, &nlo);
    bi_copy(&out->hi, &nhi);
    bi_free(&nlo);
    bi_free(&nhi);
}

static void biv_mul(BInterval *out, const BInterval *a, const BInterval *b) {
    BigInt p[4];
    for (int i = 0; i < 4; i++) {
        bi_init(&p[i]);
    }
    bi_mul(&p[0], &a->lo, &b->lo);
    bi_mul(&p[1], &a->lo, &b->hi);
    bi_mul(&p[2], &a->hi, &b->lo);
    bi_mul(&p[3], &a->hi, &b->hi);
    int imin = 0, imax = 0;
    for (int i = 1; i < 4; i++) {
        if (bi_cmp(&p[i], &p[imin]) < 0) {
            imin = i;
        }
        if (bi_cmp(&p[i], &p[imax]) > 0) {
            imax = i;
        }
    }
    bi_copy(&out->lo, &p[imin]);
    bi_copy(&out->hi, &p[imax]);
    for (int i = 0; i < 4; i++) {
        bi_free(&p[i]);
    }
}

static void biv_pow_nat(BInterval *out, const BInterval *a, unsigned int exp) {
    if (exp == 0) {
        BigInt one;
        bi_init(&one);
        bi_set_u64(&one, 1);
        biv_set_point(out, &one);
        bi_free(&one);
        return;
    }
    if (exp == 1) {
        biv_copy(out, a);
        return;
    }
    BigInt plo, phi;
    bi_init(&plo);
    bi_init(&phi);
    bi_pow_u32(&plo, &a->lo, exp);
    bi_pow_u32(&phi, &a->hi, exp);
    if ((exp & 1u) == 1u) {
        bi_copy(&out->lo, &plo);
        bi_copy(&out->hi, &phi);
    } else if (a->lo.sign >= 0) {
        bi_copy(&out->lo, &plo);
        bi_copy(&out->hi, &phi);
    } else if (a->hi.sign <= 0) {
        bi_copy(&out->lo, &phi);
        bi_copy(&out->hi, &plo);
    } else {
        bi_set_zero(&out->lo);
        bi_copy(&out->hi, bi_cmp(&plo, &phi) >= 0 ? &plo : &phi);
    }
    bi_free(&plo);
    bi_free(&phi);
}

static void biv_abs_max(BigInt *out, const BInterval *a) {
    BigInt alo, ahi;
    bi_init(&alo);
    bi_init(&ahi);
    bi_abs_copy(&alo, &a->lo);
    bi_abs_copy(&ahi, &a->hi);
    bi_copy(out, bi_cmp(&alo, &ahi) >= 0 ? &alo : &ahi);
    bi_free(&alo);
    bi_free(&ahi);
}

/* ============================================================================
 * 3. Minimal strict JSON parser for harmonic_krawczyk_cert_v1
 * ============================================================================ */

typedef struct {
    const char *buf;
    size_t len;
    size_t pos;
    char err[256];
} JsonParser;

static void jp_set_err(JsonParser *p, const char *msg) {
    if (p->err[0] == '\0') {
        snprintf(p->err, sizeof(p->err), "%s (offset %zu)", msg, p->pos);
    }
}

static void jp_skip_ws(JsonParser *p) {
    while (p->pos < p->len && isspace((unsigned char)p->buf[p->pos])) {
        p->pos++;
    }
}

static bool jp_expect_char(JsonParser *p, char c) {
    jp_skip_ws(p);
    if (p->pos >= p->len || p->buf[p->pos] != c) {
        char m[64];
        snprintf(m, sizeof(m), "expected '%c'", c);
        jp_set_err(p, m);
        return false;
    }
    p->pos++;
    return true;
}

static bool jp_parse_string_raw(JsonParser *p, const char **start_out, size_t *len_out) {
    jp_skip_ws(p);
    if (p->pos >= p->len || p->buf[p->pos] != '"') {
        jp_set_err(p, "expected string");
        return false;
    }
    p->pos++;
    size_t start = p->pos;
    while (p->pos < p->len && p->buf[p->pos] != '"') {
        if (p->buf[p->pos] == '\\') {
            p->pos++;
            if (p->pos >= p->len) {
                jp_set_err(p, "unterminated escape in string");
                return false;
            }
        }
        p->pos++;
    }
    if (p->pos >= p->len) {
        jp_set_err(p, "unterminated string");
        return false;
    }
    *start_out = p->buf + start;
    *len_out = p->pos - start;
    p->pos++;
    return true;
}

static bool jp_parse_exact_bigint(JsonParser *p, BigInt *out) {
    jp_skip_ws(p);
    if (p->pos >= p->len) {
        jp_set_err(p, "unexpected EOF reading exact integer");
        return false;
    }
    if (p->buf[p->pos] == '"') {
        const char *s = NULL;
        size_t slen = 0;
        if (!jp_parse_string_raw(p, &s, &slen)) {
            return false;
        }
        if (!bi_parse_dec(out, s, slen)) {
            jp_set_err(p, "invalid integer string");
            return false;
        }
        return true;
    }
    /* JSON integer literal (reject floats, booleans, null) */
    size_t start = p->pos;
    if (p->buf[p->pos] == '-') {
        p->pos++;
    }
    size_t dstart = p->pos;
    while (p->pos < p->len && isdigit((unsigned char)p->buf[p->pos])) {
        p->pos++;
    }
    if (p->pos == dstart) {
        jp_set_err(p, "expected exact integer or base-10 string");
        return false;
    }
    if (p->pos < p->len && (p->buf[p->pos] == '.' || p->buf[p->pos] == 'e' || p->buf[p->pos] == 'E')) {
        jp_set_err(p, "floating-point literal not allowed");
        return false;
    }
    if (!bi_parse_dec(out, p->buf + start, p->pos - start)) {
        jp_set_err(p, "failed parsing integer literal");
        return false;
    }
    return true;
}

static bool jp_parse_i64(JsonParser *p, int64_t *out) {
    BigInt bi;
    bi_init(&bi);
    if (!jp_parse_exact_bigint(p, &bi)) {
        bi_free(&bi);
        return false;
    }
    if (bi.len > 2) {
        bi_free(&bi);
        jp_set_err(p, "integer out of int64 range");
        return false;
    }
    uint64_t mag = 0;
    if (bi.len >= 1) {
        mag |= (uint64_t)bi.limbs[0];
    }
    if (bi.len == 2) {
        mag |= ((uint64_t)bi.limbs[1]) << 32;
    }
    if (bi.sign >= 0) {
        if (mag > (uint64_t)INT64_MAX) {
            bi_free(&bi);
            jp_set_err(p, "positive int64 overflow");
            return false;
        }
        *out = (int64_t)mag;
    } else {
        if (mag > (uint64_t)INT64_MAX + 1u) {
            bi_free(&bi);
            jp_set_err(p, "negative int64 overflow");
            return false;
        }
        *out = (mag == (uint64_t)INT64_MAX + 1u) ? INT64_MIN : -(int64_t)mag;
    }
    bi_free(&bi);
    return true;
}

static bool jp_skip_value(JsonParser *p) {
    jp_skip_ws(p);
    if (p->pos >= p->len) {
        jp_set_err(p, "unexpected EOF skipping value");
        return false;
    }
    char c = p->buf[p->pos];
    if (c == '"') {
        const char *s = NULL;
        size_t slen = 0;
        return jp_parse_string_raw(p, &s, &slen);
    }
    if (c == '{') {
        p->pos++;
        jp_skip_ws(p);
        if (p->pos < p->len && p->buf[p->pos] == '}') {
            p->pos++;
            return true;
        }
        while (true) {
            const char *k = NULL;
            size_t klen = 0;
            if (!jp_parse_string_raw(p, &k, &klen)) {
                return false;
            }
            if (!jp_expect_char(p, ':')) {
                return false;
            }
            if (!jp_skip_value(p)) {
                return false;
            }
            jp_skip_ws(p);
            if (p->pos < p->len && p->buf[p->pos] == ',') {
                p->pos++;
                continue;
            }
            return jp_expect_char(p, '}');
        }
    }
    if (c == '[') {
        p->pos++;
        jp_skip_ws(p);
        if (p->pos < p->len && p->buf[p->pos] == ']') {
            p->pos++;
            return true;
        }
        while (true) {
            if (!jp_skip_value(p)) {
                return false;
            }
            jp_skip_ws(p);
            if (p->pos < p->len && p->buf[p->pos] == ',') {
                p->pos++;
                continue;
            }
            return jp_expect_char(p, ']');
        }
    }
    /* literal */
    while (p->pos < p->len && !isspace((unsigned char)p->buf[p->pos]) &&
           p->buf[p->pos] != ',' && p->buf[p->pos] != '}' && p->buf[p->pos] != ']') {
        p->pos++;
    }
    return true;
}

/* ============================================================================
 * 4. Certificate structures & loader
 * ============================================================================ */

typedef struct {
    int a;
    int b;
    int c;
    BigInt num;
} Monomial;

typedef struct {
    BigInt num;
    BigInt den;
} RawFrac;

typedef struct {
    int64_t morse_index;
    RawFrac x0[3];
    RawFrac radius;
    RawFrac Y[9];
} RootCert;

typedef struct {
    char schema[64];
    char case_id[128];
    bool has_schema;
    bool has_degree;
    bool has_bezout;
    bool has_d_top;
    bool has_n_real;
    bool has_m1;
    bool has_m2;
    bool has_common_den;
    bool has_monomials;
    bool has_roots;
    int64_t degree;
    int64_t bezout_bound;
    int64_t d_top;
    int64_t n_real_claimed;
    int64_t m1_claimed;
    int64_t m2_claimed;
    BigInt common_den;
    Monomial *monoms;
    size_t n_monoms;
    RootCert *roots;
    size_t n_roots;
} CertData;

static void cert_init(CertData *c) {
    memset(c, 0, sizeof(*c));
    bi_init(&c->common_den);
}

static void cert_free(CertData *c) {
    bi_free(&c->common_den);
    for (size_t i = 0; i < c->n_monoms; i++) {
        bi_free(&c->monoms[i].num);
    }
    free(c->monoms);
    for (size_t i = 0; i < c->n_roots; i++) {
        for (int k = 0; k < 3; k++) {
            bi_free(&c->roots[i].x0[k].num);
            bi_free(&c->roots[i].x0[k].den);
        }
        bi_free(&c->roots[i].radius.num);
        bi_free(&c->roots[i].radius.den);
        for (int k = 0; k < 9; k++) {
            bi_free(&c->roots[i].Y[k].num);
            bi_free(&c->roots[i].Y[k].den);
        }
    }
    free(c->roots);
}

static bool jp_parse_raw_frac_pair(JsonParser *p, RawFrac *rf) {
    if (!jp_expect_char(p, '[')) {
        return false;
    }
    if (!jp_parse_exact_bigint(p, &rf->num)) {
        return false;
    }
    if (!jp_expect_char(p, ',')) {
        return false;
    }
    if (!jp_parse_exact_bigint(p, &rf->den)) {
        return false;
    }
    if (!jp_expect_char(p, ']')) {
        return false;
    }
    if (rf->den.sign <= 0) {
        jp_set_err(p, "rational denominator must be strictly positive");
        return false;
    }
    return true;
}

static bool jp_parse_monomials(JsonParser *p, CertData *c) {
    if (!jp_expect_char(p, '[')) {
        return false;
    }
    jp_skip_ws(p);
    if (p->pos < p->len && p->buf[p->pos] == ']') {
        p->pos++;
        jp_set_err(p, "monomials must be non-empty");
        return false;
    }
    size_t cap = 32;
    c->monoms = (Monomial *)calloc(cap, sizeof(Monomial));
    if (!c->monoms) {
        die_oom();
    }
    while (true) {
        if (c->n_monoms == cap) {
            cap *= 2;
            c->monoms = (Monomial *)realloc(c->monoms, cap * sizeof(Monomial));
            if (!c->monoms) {
                die_oom();
            }
        }
        Monomial *m = &c->monoms[c->n_monoms];
        bi_init(&m->num);
        int64_t a = 0, b = 0, cc = 0;
        if (!jp_expect_char(p, '[')) {
            return false;
        }
        if (!jp_parse_i64(p, &a) || !jp_expect_char(p, ',') ||
            !jp_parse_i64(p, &b) || !jp_expect_char(p, ',') ||
            !jp_parse_i64(p, &cc) || !jp_expect_char(p, ',') ||
            !jp_parse_exact_bigint(p, &m->num) || !jp_expect_char(p, ']')) {
            bi_free(&m->num);
            return false;
        }
        if (a < 0 || a > 64 || b < 0 || b > 64 || cc < 0 || cc > 64) {
            bi_free(&m->num);
            jp_set_err(p, "monomial exponent out of bounds");
            return false;
        }
        m->a = (int)a;
        m->b = (int)b;
        m->c = (int)cc;
        c->n_monoms++;
        jp_skip_ws(p);
        if (p->pos < p->len && p->buf[p->pos] == ',') {
            p->pos++;
            continue;
        }
        return jp_expect_char(p, ']');
    }
}

static bool jp_parse_roots(JsonParser *p, CertData *c) {
    if (!jp_expect_char(p, '[')) {
        return false;
    }
    jp_skip_ws(p);
    if (p->pos < p->len && p->buf[p->pos] == ']') {
        p->pos++;
        return true;
    }
    size_t cap = 32;
    c->roots = (RootCert *)calloc(cap, sizeof(RootCert));
    if (!c->roots) {
        die_oom();
    }
    while (true) {
        if (c->n_roots == cap) {
            cap *= 2;
            c->roots = (RootCert *)realloc(c->roots, cap * sizeof(RootCert));
            if (!c->roots) {
                die_oom();
            }
        }
        RootCert *rc = &c->roots[c->n_roots];
        memset(rc, 0, sizeof(*rc));
        for (int k = 0; k < 3; k++) {
            bi_init(&rc->x0[k].num);
            bi_init(&rc->x0[k].den);
        }
        bi_init(&rc->radius.num);
        bi_init(&rc->radius.den);
        for (int k = 0; k < 9; k++) {
            bi_init(&rc->Y[k].num);
            bi_init(&rc->Y[k].den);
        }
        c->n_roots++;

        if (!jp_expect_char(p, '{')) {
            return false;
        }
        bool has_morse = false, has_x0 = false, has_rad = false, has_Y = false;
        jp_skip_ws(p);
        if (p->pos < p->len && p->buf[p->pos] == '}') {
            p->pos++;
        } else {
            while (true) {
                const char *k = NULL;
                size_t klen = 0;
                if (!jp_parse_string_raw(p, &k, &klen) || !jp_expect_char(p, ':')) {
                    return false;
                }
                if (klen == 11 && memcmp(k, "morse_index", 11) == 0) {
                    if (!jp_parse_i64(p, &rc->morse_index)) {
                        return false;
                    }
                    has_morse = true;
                } else if (klen == 2 && memcmp(k, "x0", 2) == 0) {
                    if (!jp_expect_char(p, '[')) {
                        return false;
                    }
                    for (int j = 0; j < 3; j++) {
                        if (j > 0 && !jp_expect_char(p, ',')) {
                            return false;
                        }
                        if (!jp_parse_exact_bigint(p, &rc->x0[j].num) ||
                            !jp_expect_char(p, ',') ||
                            !jp_parse_exact_bigint(p, &rc->x0[j].den)) {
                            return false;
                        }
                        if (rc->x0[j].den.sign <= 0) {
                            jp_set_err(p, "x0 denominator must be > 0");
                            return false;
                        }
                    }
                    if (!jp_expect_char(p, ']')) {
                        return false;
                    }
                    has_x0 = true;
                } else if (klen == 6 && memcmp(k, "radius", 6) == 0) {
                    if (!jp_parse_raw_frac_pair(p, &rc->radius)) {
                        return false;
                    }
                    has_rad = true;
                } else if (klen == 1 && memcmp(k, "Y", 1) == 0) {
                    if (!jp_expect_char(p, '[')) {
                        return false;
                    }
                    for (int j = 0; j < 9; j++) {
                        if (j > 0 && !jp_expect_char(p, ',')) {
                            return false;
                        }
                        if (!jp_parse_raw_frac_pair(p, &rc->Y[j])) {
                            return false;
                        }
                    }
                    if (!jp_expect_char(p, ']')) {
                        return false;
                    }
                    has_Y = true;
                } else {
                    if (!jp_skip_value(p)) {
                        return false;
                    }
                }
                jp_skip_ws(p);
                if (p->pos < p->len && p->buf[p->pos] == ',') {
                    p->pos++;
                    continue;
                }
                if (!jp_expect_char(p, '}')) {
                    return false;
                }
                break;
            }
        }
        if (!has_morse || !has_x0 || !has_rad || !has_Y) {
            jp_set_err(p, "root entry missing required field");
            return false;
        }
        jp_skip_ws(p);
        if (p->pos < p->len && p->buf[p->pos] == ',') {
            p->pos++;
            continue;
        }
        return jp_expect_char(p, ']');
    }
}

static bool parse_cert_json(const char *buf, size_t len, CertData *c, char *err_out, size_t err_sz) {
    JsonParser p;
    p.buf = buf;
    p.len = len;
    p.pos = 0;
    p.err[0] = '\0';

    if (!jp_expect_char(&p, '{')) {
        snprintf(err_out, err_sz, "%s", p.err);
        return false;
    }
    jp_skip_ws(&p);
    if (p.pos < p.len && p.buf[p.pos] == '}') {
        p.pos++;
    } else {
        while (true) {
            const char *k = NULL;
            size_t klen = 0;
            if (!jp_parse_string_raw(&p, &k, &klen) || !jp_expect_char(&p, ':')) {
                snprintf(err_out, err_sz, "%s", p.err);
                return false;
            }
            if (klen == 6 && memcmp(k, "schema", 6) == 0) {
                const char *v = NULL;
                size_t vlen = 0;
                if (!jp_parse_string_raw(&p, &v, &vlen)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                size_t cp = vlen < sizeof(c->schema) - 1 ? vlen : sizeof(c->schema) - 1;
                memcpy(c->schema, v, cp);
                c->schema[cp] = '\0';
                c->has_schema = true;
            } else if (klen == 7 && memcmp(k, "case_id", 7) == 0) {
                const char *v = NULL;
                size_t vlen = 0;
                if (!jp_parse_string_raw(&p, &v, &vlen)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                size_t cp = vlen < sizeof(c->case_id) - 1 ? vlen : sizeof(c->case_id) - 1;
                memcpy(c->case_id, v, cp);
                c->case_id[cp] = '\0';
            } else if (klen == 6 && memcmp(k, "degree", 6) == 0) {
                if (!jp_parse_i64(&p, &c->degree)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                c->has_degree = true;
            } else if (klen == 12 && memcmp(k, "bezout_bound", 12) == 0) {
                if (!jp_parse_i64(&p, &c->bezout_bound)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                c->has_bezout = true;
            } else if (klen == 5 && memcmp(k, "d_top", 5) == 0) {
                if (!jp_parse_i64(&p, &c->d_top)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                c->has_d_top = true;
            } else if (klen == 14 && memcmp(k, "n_real_claimed", 14) == 0) {
                if (!jp_parse_i64(&p, &c->n_real_claimed)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                c->has_n_real = true;
            } else if (klen == 10 && memcmp(k, "m1_claimed", 10) == 0) {
                if (!jp_parse_i64(&p, &c->m1_claimed)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                c->has_m1 = true;
            } else if (klen == 10 && memcmp(k, "m2_claimed", 10) == 0) {
                if (!jp_parse_i64(&p, &c->m2_claimed)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                c->has_m2 = true;
            } else if (klen == 16 && memcmp(k, "common_coeff_den", 16) == 0) {
                if (!jp_parse_exact_bigint(&p, &c->common_den)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                c->has_common_den = true;
            } else if (klen == 9 && memcmp(k, "monomials", 9) == 0) {
                if (!jp_parse_monomials(&p, c)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                c->has_monomials = true;
            } else if (klen == 5 && memcmp(k, "roots", 5) == 0) {
                if (!jp_parse_roots(&p, c)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
                c->has_roots = true;
            } else {
                if (!jp_skip_value(&p)) {
                    snprintf(err_out, err_sz, "%s", p.err);
                    return false;
                }
            }
            jp_skip_ws(&p);
            if (p.pos < p.len && p.buf[p.pos] == ',') {
                p.pos++;
                continue;
            }
            if (!jp_expect_char(&p, '}')) {
                snprintf(err_out, err_sz, "%s", p.err);
                return false;
            }
            break;
        }
    }
    jp_skip_ws(&p);
    if (p.pos != p.len) {
        snprintf(err_out, err_sz, "trailing characters after top-level JSON object");
        return false;
    }
    return true;
}

/* ============================================================================
 * 5. Exact harmonic, Krawczyk, Hessian-inertia & Poincare-Hopf verifier
 * ============================================================================ */

static void det3_bigint(BigInt *out, const BigInt *const M[3]) {
    BigInt t1, t2, sub, term, acc;
    bi_init(&t1);
    bi_init(&t2);
    bi_init(&sub);
    bi_init(&term);
    bi_init(&acc);
    bi_set_zero(&acc);

    /* + M00 * (M11*M22 - M12*M21) */
    bi_mul(&t1, &M[1][1], &M[2][2]);
    bi_mul(&t2, &M[1][2], &M[2][1]);
    bi_sub(&sub, &t1, &t2);
    bi_mul(&term, &M[0][0], &sub);
    bi_add(&acc, &acc, &term);

    /* - M01 * (M10*M22 - M12*M20) */
    bi_mul(&t1, &M[1][0], &M[2][2]);
    bi_mul(&t2, &M[1][2], &M[2][0]);
    bi_sub(&sub, &t1, &t2);
    bi_mul(&term, &M[0][1], &sub);
    bi_sub(&acc, &acc, &term);

    /* + M02 * (M10*M21 - M11*M20) */
    bi_mul(&t1, &M[1][0], &M[2][1]);
    bi_mul(&t2, &M[1][1], &M[2][0]);
    bi_sub(&sub, &t1, &t2);
    bi_mul(&term, &M[0][2], &sub);
    bi_add(&acc, &acc, &term);

    bi_copy(out, &acc);
    bi_free(&t1);
    bi_free(&t2);
    bi_free(&sub);
    bi_free(&term);
    bi_free(&acc);
}

static void det3_sym_binterval(
    BInterval *out,
    const BInterval *a, const BInterval *b, const BInterval *c,
    const BInterval *d, const BInterval *e, const BInterval *f
) {
    /* det = a*(d*f - e^2) - b*(b*f - e*c) + c*(b*e - d*c) */
    BInterval t1, t2, sub, m1, m2, m3, acc;
    biv_init(&t1); biv_init(&t2); biv_init(&sub);
    biv_init(&m1); biv_init(&m2); biv_init(&m3); biv_init(&acc);

    biv_mul(&t1, d, f);
    biv_pow_nat(&t2, e, 2);
    biv_sub(&sub, &t1, &t2);
    biv_mul(&m1, a, &sub);

    biv_mul(&t1, b, f);
    biv_mul(&t2, e, c);
    biv_sub(&sub, &t1, &t2);
    biv_mul(&m2, b, &sub);

    biv_mul(&t1, b, e);
    biv_mul(&t2, d, c);
    biv_sub(&sub, &t1, &t2);
    biv_mul(&m3, c, &sub);

    biv_sub(&acc, &m1, &m2);
    biv_add(out, &acc, &m3);

    biv_free(&t1); biv_free(&t2); biv_free(&sub);
    biv_free(&m1); biv_free(&m2); biv_free(&m3); biv_free(&acc);
}

static bool verify_harmonic_exact_c(const CertData *cert, char *err, size_t err_sz) {
    int deg = (int)cert->degree;
    /* Check uniqueness & exponent bounds, and sum integer Laplacian into dense grid */
    int sz = deg + 1;
    size_t grid_n = (size_t)sz * (size_t)sz * (size_t)sz;
    bool *seen = (bool *)calloc(grid_n, sizeof(bool));
    BigInt *lap = (BigInt *)calloc(grid_n, sizeof(BigInt));
    if (!seen || !lap) {
        die_oom();
    }
    for (size_t i = 0; i < grid_n; i++) {
        bi_init(&lap[i]);
    }

    bool ok = true;
    bool has_top = false;
    BigInt mult_bi, prod;
    bi_init(&mult_bi);
    bi_init(&prod);

    for (size_t i = 0; i < cert->n_monoms; i++) {
        const Monomial *m = &cert->monoms[i];
        int tot = m->a + m->b + m->c;
        if (m->a < 0 || m->b < 0 || m->c < 0 || tot == 0 || tot > deg) {
            snprintf(err, err_sz, "invalid monomial (%d,%d,%d) for degree %d", m->a, m->b, m->c, deg);
            ok = false;
            break;
        }
        size_t idx = ((size_t)m->a * (size_t)sz + (size_t)m->b) * (size_t)sz + (size_t)m->c;
        if (seen[idx]) {
            snprintf(err, err_sz, "duplicate monomial (%d,%d,%d)", m->a, m->b, m->c);
            ok = false;
            break;
        }
        seen[idx] = true;
        if (tot == deg && !bi_is_zero(&m->num)) {
            has_top = true;
        }
        if (m->a >= 2) {
            size_t kidx = ((size_t)(m->a - 2) * (size_t)sz + (size_t)m->b) * (size_t)sz + (size_t)m->c;
            bi_set_i64(&mult_bi, (int64_t)(m->a * (m->a - 1)));
            bi_mul(&prod, &m->num, &mult_bi);
            bi_add(&lap[kidx], &lap[kidx], &prod);
        }
        if (m->b >= 2) {
            size_t kidx = ((size_t)m->a * (size_t)sz + (size_t)(m->b - 2)) * (size_t)sz + (size_t)m->c;
            bi_set_i64(&mult_bi, (int64_t)(m->b * (m->b - 1)));
            bi_mul(&prod, &m->num, &mult_bi);
            bi_add(&lap[kidx], &lap[kidx], &prod);
        }
        if (m->c >= 2) {
            size_t kidx = ((size_t)m->a * (size_t)sz + (size_t)m->b) * (size_t)sz + (size_t)(m->c - 2);
            bi_set_i64(&mult_bi, (int64_t)(m->c * (m->c - 1)));
            bi_mul(&prod, &m->num, &mult_bi);
            bi_add(&lap[kidx], &lap[kidx], &prod);
        }
    }

    if (ok && !has_top) {
        snprintf(err, err_sz, "leading degree-%d homogeneous part is identically zero", deg);
        ok = false;
    }
    if (ok) {
        for (size_t i = 0; i < grid_n; i++) {
            if (!bi_is_zero(&lap[i])) {
                snprintf(err, err_sz, "polynomial is NOT harmonic (nonzero Laplacian coefficient)");
                ok = false;
                break;
            }
        }
    }

    bi_free(&mult_bi);
    bi_free(&prod);
    for (size_t i = 0; i < grid_n; i++) {
        bi_free(&lap[i]);
    }
    free(lap);
    free(seen);
    return ok;
}

static bool verify_cert_exact(const CertData *cert, char *err, size_t err_sz) {
    if (!cert->has_schema || strcmp(cert->schema, "harmonic_krawczyk_cert_v1") != 0) {
        snprintf(err, err_sz, "unsupported or missing schema");
        return false;
    }
    if (!cert->has_degree || !cert->has_bezout || !cert->has_d_top ||
        !cert->has_n_real || !cert->has_m1 || !cert->has_m2 ||
        !cert->has_common_den || !cert->has_monomials || !cert->has_roots) {
        snprintf(err, err_sz, "missing required top-level field");
        return false;
    }
    if (cert->degree < 2 || cert->degree > 12) {
        snprintf(err, err_sz, "unsupported degree %lld", (long long)cert->degree);
        return false;
    }
    int deg = (int)cert->degree;
    int64_t dm1 = cert->degree - 1;
    int64_t bezout_exp = dm1 * dm1 * dm1;
    if (cert->bezout_bound != bezout_exp) {
        snprintf(err, err_sz, "bezout_bound mismatch");
        return false;
    }
    if (cert->common_den.sign <= 0) {
        snprintf(err, err_sz, "common_coeff_den must be > 0");
        return false;
    }
    if ((int64_t)cert->n_roots != cert->n_real_claimed) {
        snprintf(err, err_sz, "roots count != n_real_claimed");
        return false;
    }
    if (cert->n_real_claimed < 0 || cert->n_real_claimed > bezout_exp) {
        snprintf(err, err_sz, "n_real_claimed out of [0, bezout_bound]");
        return false;
    }

    /* 1. Exact harmonicity Delta h == 0 and nonzero degree-d part */
    if (!verify_harmonic_exact_c(cert, err, err_sz)) {
        return false;
    }

    int64_t m1_cert = 0;
    int64_t m2_cert = 0;

    /* Per-root exact checks */
    for (size_t idx = 0; idx < cert->n_roots; idx++) {
        const RootCert *rc = &cert->roots[idx];
        if (rc->morse_index != 1 && rc->morse_index != 2) {
            snprintf(err, err_sz, "roots[%zu]: morse_index must be 1 or 2", idx);
            return false;
        }
        if (rc->radius.num.sign <= 0) {
            snprintf(err, err_sz, "roots[%zu]: radius must be > 0", idx);
            return false;
        }

        /* Common positive denominator D_Y for 3x3 preconditioner Y */
        BigInt D_Y, Y_int[3][3], detY;
        bi_init(&D_Y);
        bi_set_u64(&D_Y, 1);
        for (int k = 0; k < 9; k++) {
            bi_lcm(&D_Y, &D_Y, &rc->Y[k].den);
        }
        for (int r = 0; r < 3; r++) {
            for (int c = 0; c < 3; c++) {
                bi_init(&Y_int[r][c]);
                BigInt q;
                bi_init(&q);
                bi_divmod_abs(&q, NULL, &D_Y, &rc->Y[r * 3 + c].den);
                bi_mul(&Y_int[r][c], &rc->Y[r * 3 + c].num, &q);
                bi_free(&q);
            }
        }
        bi_init(&detY);
        const BigInt *const Y_rows[3] = { Y_int[0], Y_int[1], Y_int[2] };
        det3_bigint(&detY, Y_rows);
        bool y_singular = bi_is_zero(&detY);
        bi_free(&detY);
        if (y_singular) {
            bi_free(&D_Y);
            for (int r = 0; r < 3; r++) {
                for (int c = 0; c < 3; c++) {
                    bi_free(&Y_int[r][c]);
                }
            }
            snprintf(err, err_sz, "roots[%zu]: preconditioner Y is singular", idx);
            return false;
        }

        /* Common positive denominator D_pt for x0 = (Nx, Ny, Nz) / D_pt */
        BigInt D_pt, Npt[3];
        bi_init(&D_pt);
        bi_set_u64(&D_pt, 1);
        for (int k = 0; k < 3; k++) {
            bi_lcm(&D_pt, &D_pt, &rc->x0[k].den);
            bi_init(&Npt[k]);
        }
        for (int k = 0; k < 3; k++) {
            BigInt q;
            bi_init(&q);
            bi_divmod_abs(&q, NULL, &D_pt, &rc->x0[k].den);
            bi_mul(&Npt[k], &rc->x0[k].num, &q);
            bi_free(&q);
        }

        /* Precompute powers of Nx, Ny, Nz, D_pt up to deg */
        BigInt xp[13], yp[13], zp[13], dp[13];
        for (int k = 0; k <= deg; k++) {
            bi_init(&xp[k]); bi_init(&yp[k]); bi_init(&zp[k]); bi_init(&dp[k]);
        }
        bi_set_u64(&xp[0], 1); bi_set_u64(&yp[0], 1); bi_set_u64(&zp[0], 1); bi_set_u64(&dp[0], 1);
        for (int k = 1; k <= deg; k++) {
            bi_mul(&xp[k], &xp[k - 1], &Npt[0]);
            bi_mul(&yp[k], &yp[k - 1], &Npt[1]);
            bi_mul(&zp[k], &zp[k - 1], &Npt[2]);
            bi_mul(&dp[k], &dp[k - 1], &D_pt);
        }

        /* 3. Exact gradient F(x0) = F_int / (common_den * D_pt^(deg-1))
           4. Exact Hessian trace at x0 = tr_int / (common_den * D_pt^(deg-2)) */
        BigInt F_int[3], tr_int, mult_bi, tmp1, tmp2;
        for (int k = 0; k < 3; k++) {
            bi_init(&F_int[k]);
        }
        bi_init(&tr_int); bi_init(&mult_bi); bi_init(&tmp1); bi_init(&tmp2);

        for (size_t i = 0; i < cert->n_monoms; i++) {
            const Monomial *m = &cert->monoms[i];
            if (bi_is_zero(&m->num)) {
                continue;
            }
            int d_pad = deg - (m->a + m->b + m->c);
            if (m->a >= 1) {
                bi_set_i64(&mult_bi, (int64_t)m->a);
                bi_mul(&tmp1, &m->num, &mult_bi);
                bi_mul(&tmp2, &tmp1, &xp[m->a - 1]);
                bi_mul(&tmp1, &tmp2, &yp[m->b]);
                bi_mul(&tmp2, &tmp1, &zp[m->c]);
                bi_mul(&tmp1, &tmp2, &dp[d_pad]);
                bi_add(&F_int[0], &F_int[0], &tmp1);
            }
            if (m->b >= 1) {
                bi_set_i64(&mult_bi, (int64_t)m->b);
                bi_mul(&tmp1, &m->num, &mult_bi);
                bi_mul(&tmp2, &tmp1, &xp[m->a]);
                bi_mul(&tmp1, &tmp2, &yp[m->b - 1]);
                bi_mul(&tmp2, &tmp1, &zp[m->c]);
                bi_mul(&tmp1, &tmp2, &dp[d_pad]);
                bi_add(&F_int[1], &F_int[1], &tmp1);
            }
            if (m->c >= 1) {
                bi_set_i64(&mult_bi, (int64_t)m->c);
                bi_mul(&tmp1, &m->num, &mult_bi);
                bi_mul(&tmp2, &tmp1, &xp[m->a]);
                bi_mul(&tmp1, &tmp2, &yp[m->b]);
                bi_mul(&tmp2, &tmp1, &zp[m->c - 1]);
                bi_mul(&tmp1, &tmp2, &dp[d_pad]);
                bi_add(&F_int[2], &F_int[2], &tmp1);
            }
            if (m->a >= 2) {
                bi_set_i64(&mult_bi, (int64_t)(m->a * (m->a - 1)));
                bi_mul(&tmp1, &m->num, &mult_bi);
                bi_mul(&tmp2, &tmp1, &xp[m->a - 2]);
                bi_mul(&tmp1, &tmp2, &yp[m->b]);
                bi_mul(&tmp2, &tmp1, &zp[m->c]);
                bi_mul(&tmp1, &tmp2, &dp[d_pad]);
                bi_add(&tr_int, &tr_int, &tmp1);
            }
            if (m->b >= 2) {
                bi_set_i64(&mult_bi, (int64_t)(m->b * (m->b - 1)));
                bi_mul(&tmp1, &m->num, &mult_bi);
                bi_mul(&tmp2, &tmp1, &xp[m->a]);
                bi_mul(&tmp1, &tmp2, &yp[m->b - 2]);
                bi_mul(&tmp2, &tmp1, &zp[m->c]);
                bi_mul(&tmp1, &tmp2, &dp[d_pad]);
                bi_add(&tr_int, &tr_int, &tmp1);
            }
            if (m->c >= 2) {
                bi_set_i64(&mult_bi, (int64_t)(m->c * (m->c - 1)));
                bi_mul(&tmp1, &m->num, &mult_bi);
                bi_mul(&tmp2, &tmp1, &xp[m->a]);
                bi_mul(&tmp1, &tmp2, &yp[m->b]);
                bi_mul(&tmp2, &tmp1, &zp[m->c - 2]);
                bi_mul(&tmp1, &tmp2, &dp[d_pad]);
                bi_add(&tr_int, &tr_int, &tmp1);
            }
        }

        bool trace_nonzero = !bi_is_zero(&tr_int);
        /* Compute res_num = ||Y_int * F_int||_inf and D_res = D_Y * common_den * D_pt^(deg-1) */
        BigInt res_num, D_res;
        bi_init(&res_num);
        bi_init(&D_res);
        bi_set_zero(&res_num);
        for (int r = 0; r < 3; r++) {
            BigInt acc;
            bi_init(&acc);
            bi_set_zero(&acc);
            for (int c = 0; c < 3; c++) {
                bi_mul(&tmp1, &Y_int[r][c], &F_int[c]);
                bi_add(&acc, &acc, &tmp1);
            }
            bi_abs_copy(&tmp1, &acc);
            if (bi_cmp(&tmp1, &res_num) > 0) {
                bi_copy(&res_num, &tmp1);
            }
            bi_free(&acc);
        }
        bi_mul(&tmp1, &D_Y, &cert->common_den);
        bi_mul(&D_res, &tmp1, &dp[deg - 1]);

        /* Free point-eval temporaries */
        bi_free(&tr_int); bi_free(&mult_bi); bi_free(&tmp1); bi_free(&tmp2);
        for (int k = 0; k < 3; k++) {
            bi_free(&F_int[k]); bi_free(&Npt[k]);
        }
        for (int k = 0; k <= deg; k++) {
            bi_free(&xp[k]); bi_free(&yp[k]); bi_free(&zp[k]); bi_free(&dp[k]);
        }
        bi_free(&D_pt);

        if (trace_nonzero) {
            bi_free(&res_num); bi_free(&D_res); bi_free(&D_Y);
            for (int r = 0; r < 3; r++) {
                for (int c = 0; c < 3; c++) {
                    bi_free(&Y_int[r][c]);
                }
            }
            snprintf(err, err_sz, "roots[%zu]: Hessian trace at x0 is nonzero", idx);
            return false;
        }

        /* 5. Exact interval enclosure of Hessian H(B_inf(x0, rad)) over common D_box */
        BigInt D_box;
        bi_init(&D_box);
        bi_copy(&D_box, &rc->radius.den);
        for (int k = 0; k < 3; k++) {
            bi_lcm(&D_box, &D_box, &rc->x0[k].den);
        }
        BigInt rad_scaled;
        bi_init(&rad_scaled);
        {
            BigInt q;
            bi_init(&q);
            bi_divmod_abs(&q, NULL, &D_box, &rc->radius.den);
            bi_mul(&rad_scaled, &rc->radius.num, &q);
            bi_free(&q);
        }

        BInterval box[3];
        for (int k = 0; k < 3; k++) {
            biv_init(&box[k]);
            BigInt q, center;
            bi_init(&q); bi_init(&center);
            bi_divmod_abs(&q, NULL, &D_box, &rc->x0[k].den);
            bi_mul(&center, &rc->x0[k].num, &q);
            bi_sub(&box[k].lo, &center, &rad_scaled);
            bi_add(&box[k].hi, &center, &rad_scaled);
            bi_free(&q); bi_free(&center);
        }
        bi_free(&rad_scaled);

        BInterval ixp[13], iyp[13], izp[13];
        BigInt dbp[13];
        for (int k = 0; k <= deg; k++) {
            biv_init(&ixp[k]); biv_init(&iyp[k]); biv_init(&izp[k]);
            bi_init(&dbp[k]);
            biv_pow_nat(&ixp[k], &box[0], (unsigned int)k);
            biv_pow_nat(&iyp[k], &box[1], (unsigned int)k);
            biv_pow_nat(&izp[k], &box[2], (unsigned int)k);
            bi_pow_u32(&dbp[k], &D_box, (unsigned int)k);
        }

        /* H_iv[6] = (hxx, hxy, hxz, hyy, hyz, hzz), common denominator D_H = common_den * D_box^(deg-2) */
        BInterval H_iv[6];
        for (int k = 0; k < 6; k++) {
            biv_init(&H_iv[k]);
            biv_set_zero(&H_iv[k]);
        }

        {
            BInterval t_xy, t_xyz, t_scaled;
            BigInt mbi, coeff_scaled;
            biv_init(&t_xy); biv_init(&t_xyz); biv_init(&t_scaled);
            bi_init(&mbi); bi_init(&coeff_scaled);

            for (size_t i = 0; i < cert->n_monoms; i++) {
                const Monomial *m = &cert->monoms[i];
                if (bi_is_zero(&m->num)) {
                    continue;
                }
                int d_pad = deg - (m->a + m->b + m->c);
                BigInt base_c;
                bi_init(&base_c);
                bi_mul(&base_c, &m->num, &dbp[d_pad]);

                if (m->a >= 2) {
                    bi_set_i64(&mbi, (int64_t)(m->a * (m->a - 1)));
                    bi_mul(&coeff_scaled, &base_c, &mbi);
                    biv_mul(&t_xy, &ixp[m->a - 2], &iyp[m->b]);
                    biv_mul(&t_xyz, &t_xy, &izp[m->c]);
                    biv_scale(&t_scaled, &t_xyz, &coeff_scaled);
                    biv_add(&H_iv[0], &H_iv[0], &t_scaled);
                }
                if (m->a >= 1 && m->b >= 1) {
                    bi_set_i64(&mbi, (int64_t)(m->a * m->b));
                    bi_mul(&coeff_scaled, &base_c, &mbi);
                    biv_mul(&t_xy, &ixp[m->a - 1], &iyp[m->b - 1]);
                    biv_mul(&t_xyz, &t_xy, &izp[m->c]);
                    biv_scale(&t_scaled, &t_xyz, &coeff_scaled);
                    biv_add(&H_iv[1], &H_iv[1], &t_scaled);
                }
                if (m->a >= 1 && m->c >= 1) {
                    bi_set_i64(&mbi, (int64_t)(m->a * m->c));
                    bi_mul(&coeff_scaled, &base_c, &mbi);
                    biv_mul(&t_xy, &ixp[m->a - 1], &iyp[m->b]);
                    biv_mul(&t_xyz, &t_xy, &izp[m->c - 1]);
                    biv_scale(&t_scaled, &t_xyz, &coeff_scaled);
                    biv_add(&H_iv[2], &H_iv[2], &t_scaled);
                }
                if (m->b >= 2) {
                    bi_set_i64(&mbi, (int64_t)(m->b * (m->b - 1)));
                    bi_mul(&coeff_scaled, &base_c, &mbi);
                    biv_mul(&t_xy, &ixp[m->a], &iyp[m->b - 2]);
                    biv_mul(&t_xyz, &t_xy, &izp[m->c]);
                    biv_scale(&t_scaled, &t_xyz, &coeff_scaled);
                    biv_add(&H_iv[3], &H_iv[3], &t_scaled);
                }
                if (m->b >= 1 && m->c >= 1) {
                    bi_set_i64(&mbi, (int64_t)(m->b * m->c));
                    bi_mul(&coeff_scaled, &base_c, &mbi);
                    biv_mul(&t_xy, &ixp[m->a], &iyp[m->b - 1]);
                    biv_mul(&t_xyz, &t_xy, &izp[m->c - 1]);
                    biv_scale(&t_scaled, &t_xyz, &coeff_scaled);
                    biv_add(&H_iv[4], &H_iv[4], &t_scaled);
                }
                if (m->c >= 2) {
                    bi_set_i64(&mbi, (int64_t)(m->c * (m->c - 1)));
                    bi_mul(&coeff_scaled, &base_c, &mbi);
                    biv_mul(&t_xy, &ixp[m->a], &iyp[m->b]);
                    biv_mul(&t_xyz, &t_xy, &izp[m->c - 2]);
                    biv_scale(&t_scaled, &t_xyz, &coeff_scaled);
                    biv_add(&H_iv[5], &H_iv[5], &t_scaled);
                }
                bi_free(&base_c);
            }

            biv_free(&t_xy); biv_free(&t_xyz); biv_free(&t_scaled);
            bi_free(&mbi); bi_free(&coeff_scaled);
        }

        /* 6. Exact induced l_inf norm bound q = q_num / D_M < 1 */
        BigInt D_H, D_M, q_num;
        bi_init(&D_H); bi_init(&D_M); bi_init(&q_num);
        bi_mul(&D_H, &cert->common_den, &dbp[deg - 2]);
        bi_mul(&D_M, &D_Y, &D_H);
        bi_set_zero(&q_num);

        const BInterval *H_mat[3][3] = {
            { &H_iv[0], &H_iv[1], &H_iv[2] },
            { &H_iv[1], &H_iv[3], &H_iv[4] },
            { &H_iv[2], &H_iv[4], &H_iv[5] }
        };

        for (int row = 0; row < 3; row++) {
            BigInt row_sum;
            bi_init(&row_sum);
            bi_set_zero(&row_sum);
            for (int col = 0; col < 3; col++) {
                BInterval acc, prod_iv;
                biv_init(&acc);
                biv_init(&prod_iv);
                if (row == col) {
                    biv_set_point(&acc, &D_M);
                } else {
                    biv_set_zero(&acc);
                }
                for (int k = 0; k < 3; k++) {
                    biv_scale(&prod_iv, H_mat[k][col], &Y_int[row][k]);
                    biv_sub(&acc, &acc, &prod_iv);
                }
                BigInt amax;
                bi_init(&amax);
                biv_abs_max(&amax, &acc);
                bi_add(&row_sum, &row_sum, &amax);
                bi_free(&amax);
                biv_free(&acc);
                biv_free(&prod_iv);
            }
            if (bi_cmp(&row_sum, &q_num) > 0) {
                bi_copy(&q_num, &row_sum);
            }
            bi_free(&row_sum);
        }

        bool q_ok = (bi_cmp(&q_num, &D_M) < 0);

        /* 7. Exact Krawczyk self-map: res_num * D_M * r_den + q_num * D_res * r_num < r_num * D_M * D_res */
        bool self_map_ok = false;
        if (q_ok) {
            BigInt lhs1, lhs2, lhs, rhs, t;
            bi_init(&lhs1); bi_init(&lhs2); bi_init(&lhs); bi_init(&rhs); bi_init(&t);
            bi_mul(&t, &res_num, &D_M);
            bi_mul(&lhs1, &t, &rc->radius.den);
            bi_mul(&t, &q_num, &D_res);
            bi_mul(&lhs2, &t, &rc->radius.num);
            bi_add(&lhs, &lhs1, &lhs2);
            bi_mul(&t, &rc->radius.num, &D_M);
            bi_mul(&rhs, &t, &D_res);
            self_map_ok = (bi_cmp(&lhs, &rhs) < 0);
            bi_free(&lhs1); bi_free(&lhs2); bi_free(&lhs); bi_free(&rhs); bi_free(&t);
        }

        /* 8. Exact interval determinant sign enclosure -> certified Morse index 1 or 2 */
        BInterval det_iv;
        biv_init(&det_iv);
        bool det_ok = false;
        if (q_ok && self_map_ok) {
            det3_sym_binterval(&det_iv, &H_iv[0], &H_iv[1], &H_iv[2], &H_iv[3], &H_iv[4], &H_iv[5]);
            if (rc->morse_index == 1) {
                det_ok = (det_iv.hi.sign < 0);
            } else {
                det_ok = (det_iv.lo.sign > 0);
            }
        }
        biv_free(&det_iv);

        /* Free per-root resources */
        bi_free(&D_H); bi_free(&D_M); bi_free(&q_num);
        bi_free(&res_num); bi_free(&D_res); bi_free(&D_Y); bi_free(&D_box);
        for (int k = 0; k < 6; k++) {
            biv_free(&H_iv[k]);
        }
        for (int k = 0; k < 3; k++) {
            biv_free(&box[k]);
        }
        for (int k = 0; k <= deg; k++) {
            biv_free(&ixp[k]); biv_free(&iyp[k]); biv_free(&izp[k]);
            bi_free(&dbp[k]);
        }
        for (int r = 0; r < 3; r++) {
            for (int c = 0; c < 3; c++) {
                bi_free(&Y_int[r][c]);
            }
        }

        if (!q_ok) {
            snprintf(err, err_sz, "roots[%zu]: Krawczyk contraction failed (q >= 1)", idx);
            return false;
        }
        if (!self_map_ok) {
            snprintf(err, err_sz, "roots[%zu]: Krawczyk box self-map failed", idx);
            return false;
        }
        if (!det_ok) {
            snprintf(err, err_sz, "roots[%zu]: Hessian determinant sign enclosure failed for index %lld",
                     idx, (long long)rc->morse_index);
            return false;
        }
        if (rc->morse_index == 1) {
            m1_cert++;
        } else {
            m2_cert++;
        }
    }

    /* 9. Pairwise strict box disjointness: exists coord c s.t. |x_i[c] - x_j[c]| > r_i + r_j */
    for (size_t i = 0; i < cert->n_roots; i++) {
        const RootCert *ri = &cert->roots[i];
        for (size_t j = i + 1; j < cert->n_roots; j++) {
            const RootCert *rj = &cert->roots[j];
            BigInt r_sum_num, r_prod_den, t1, t2;
            bi_init(&r_sum_num); bi_init(&r_prod_den); bi_init(&t1); bi_init(&t2);
            bi_mul(&t1, &ri->radius.num, &rj->radius.den);
            bi_mul(&t2, &rj->radius.num, &ri->radius.den);
            bi_add(&r_sum_num, &t1, &t2);
            bi_mul(&r_prod_den, &ri->radius.den, &rj->radius.den);

            bool separated = false;
            for (int c = 0; c < 3; c++) {
                BigInt d_num, d_abs, d_den, lhs, rhs;
                bi_init(&d_num); bi_init(&d_abs); bi_init(&d_den); bi_init(&lhs); bi_init(&rhs);
                bi_mul(&t1, &ri->x0[c].num, &rj->x0[c].den);
                bi_mul(&t2, &rj->x0[c].num, &ri->x0[c].den);
                bi_sub(&d_num, &t1, &t2);
                bi_abs_copy(&d_abs, &d_num);
                bi_mul(&d_den, &ri->x0[c].den, &rj->x0[c].den);
                bi_mul(&lhs, &d_abs, &r_prod_den);
                bi_mul(&rhs, &r_sum_num, &d_den);
                if (bi_cmp(&lhs, &rhs) > 0) {
                    separated = true;
                }
                bi_free(&d_num); bi_free(&d_abs); bi_free(&d_den); bi_free(&lhs); bi_free(&rhs);
                if (separated) {
                    break;
                }
            }
            bi_free(&r_sum_num); bi_free(&r_prod_den); bi_free(&t1); bi_free(&t2);
            if (!separated) {
                snprintf(err, err_sz, "boxes %zu and %zu are not strictly disjoint", i, j);
                return false;
            }
        }
    }

    /* 10. Exact Poincare-Hopf ledger */
    if (m1_cert != cert->m1_claimed || m2_cert != cert->m2_claimed) {
        snprintf(err, err_sz, "Morse count mismatch");
        return false;
    }
    if (m1_cert + m2_cert != cert->n_real_claimed) {
        snprintf(err, err_sz, "m1 + m2 != n_real_claimed");
        return false;
    }
    if (m2_cert - m1_cert != cert->d_top) {
        snprintf(err, err_sz, "Poincare-Hopf index mismatch: m2 - m1 != d_top");
        return false;
    }
    return true;
}

static char *read_entire_file(const char *path, size_t *len_out) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        return NULL;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return NULL;
    }
    long sz = ftell(fp);
    if (sz < 0) {
        fclose(fp);
        return NULL;
    }
    rewind(fp);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) {
        fclose(fp);
        die_oom();
    }
    size_t nr = fread(buf, 1, (size_t)sz, fp);
    fclose(fp);
    if (nr != (size_t)sz) {
        free(buf);
        return NULL;
    }
    buf[sz] = '\0';
    *len_out = (size_t)sz;
    return buf;
}

int main(int argc, char **argv) {
    int bench_iters = 1;
    int arg_start = 1;
    if (argc >= 2 && strcmp(argv[1], "--bench") == 0) {
        if (argc < 4) {
            fprintf(stderr, "Usage: %s [--bench N] <cert1.json> [cert2.json ...]\n", argv[0]);
            return 2;
        }
        bench_iters = atoi(argv[2]);
        if (bench_iters < 1 || bench_iters > 10000) {
            fprintf(stderr, "Invalid --bench count: %s\n", argv[2]);
            return 2;
        }
        arg_start = 3;
    }
    if (arg_start >= argc) {
        fprintf(stderr, "Usage: %s [--bench N] <cert1.json> [cert2.json ...]\n", argv[0]);
        return 2;
    }

    int n_files = argc - arg_start;
    struct timespec t_all_start, t_all_end;
    timespec_get(&t_all_start, TIME_UTC);

    for (int f = arg_start; f < argc; f++) {
        size_t flen = 0;
        char *buf = read_entire_file(argv[f], &flen);
        if (!buf) {
            fprintf(stderr, "FAIL %s: unable to read file\n", argv[f]);
            return 1;
        }
        CertData cert;
        cert_init(&cert);
        char err[256] = {0};
        if (!parse_cert_json(buf, flen, &cert, err, sizeof(err))) {
            fprintf(stderr, "FAIL %s: parse error: %s\n", argv[f], err);
            cert_free(&cert);
            free(buf);
            return 1;
        }
        free(buf);

        struct timespec ts0, ts1;
        timespec_get(&ts0, TIME_UTC);
        for (int rep = 0; rep < bench_iters; rep++) {
            err[0] = '\0';
            if (!verify_cert_exact(&cert, err, sizeof(err))) {
                fprintf(stderr, "FAIL %s: %s\n", argv[f], err);
                cert_free(&cert);
                return 1;
            }
        }
        timespec_get(&ts1, TIME_UTC);
        double elapsed_ms = ((double)(ts1.tv_sec - ts0.tv_sec) * 1e3) +
                            ((double)(ts1.tv_nsec - ts0.tv_nsec) * 1e-6);
        double per_run_ms = elapsed_ms / (double)bench_iters;
        printf("PASS %s: deg=%lld N_real=%lld/%lld m1=%lld m2=%lld d_top=%+lld (%.3f ms/pass, %d pass%s)\n",
               argv[f],
               (long long)cert.degree,
               (long long)cert.n_real_claimed,
               (long long)cert.bezout_bound,
               (long long)cert.m1_claimed,
               (long long)cert.m2_claimed,
               (long long)cert.d_top,
               per_run_ms,
               bench_iters,
               bench_iters == 1 ? "" : "es");
        cert_free(&cert);
    }

    timespec_get(&t_all_end, TIME_UTC);
    double total_ms = ((double)(t_all_end.tv_sec - t_all_start.tv_sec) * 1e3) +
                      ((double)(t_all_end.tv_nsec - t_all_start.tv_nsec) * 1e-6);
    printf("ALL_VERIFIED_EXACT_C11 files=%d passes=%d total_ms=%.3f\n", n_files, bench_iters, total_ms);
    return 0;
}
