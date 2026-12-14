#ifndef WILKINSON_EXACT_BIGINT_H
#define WILKINSON_EXACT_BIGINT_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

/*
 * Stack-backed signed multi-word integer arithmetic (zero floats, zero heap).
 * Base 2^32 little-endian representation with explicit overflow checks.
 * 128 limbs = 4096 signed magnitude bits (>8x Hadamard headroom for 9x9
 * Bareiss determinants of 53-bit integer matrices).
 */
#define BIGINT_MAX_LIMBS 128

typedef struct {
    int sign; /* 0 for zero, +1 for positive, -1 for negative */
    int len;  /* active limbs in [0, BIGINT_MAX_LIMBS]; len == 0 iff sign == 0 */
    uint32_t d[BIGINT_MAX_LIMBS];
} bigint_t;

static inline void bi_zero(bigint_t *a) {
    a->sign = 0;
    a->len = 0;
}

static inline void bi_trim(bigint_t *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0U) {
        a->len--;
    }
    if (a->len == 0) {
        a->sign = 0;
    }
}

static inline void bi_from_i64(bigint_t *a, int64_t v) {
    uint64_t mag;
    if (v == 0) {
        bi_zero(a);
        return;
    }
    if (v > 0) {
        a->sign = 1;
        mag = (uint64_t)v;
    } else {
        a->sign = -1;
        mag = 0ULL - (uint64_t)v; /* safe for INT64_MIN */
    }
    a->d[0] = (uint32_t)(mag & 0xFFFFFFFFULL);
    a->d[1] = (uint32_t)(mag >> 32);
    a->len = (a->d[1] != 0U) ? 2 : 1;
}

static inline void bi_copy(bigint_t *dst, const bigint_t *src) {
    dst->sign = src->sign;
    dst->len = src->len;
    if (src->len > 0) {
        memcpy(dst->d, src->d, (size_t)src->len * sizeof(uint32_t));
    }
}

static inline int bi_is_zero(const bigint_t *a) {
    return a->sign == 0;
}

static inline int bi_is_one_abs(const bigint_t *a) {
    return a->len == 1 && a->d[0] == 1U;
}

static inline int bi_cmp_abs(const bigint_t *a, const bigint_t *b) {
    int i;
    if (a->len != b->len) {
        return (a->len > b->len) ? 1 : -1;
    }
    for (i = a->len - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) {
            return (a->d[i] > b->d[i]) ? 1 : -1;
        }
    }
    return 0;
}

static inline int bi_add_abs(bigint_t *out, const bigint_t *a, const bigint_t *b) {
    int max_len = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0ULL;
    int i;
    for (i = 0; i < max_len; ++i) {
        uint64_t av = (i < a->len) ? (uint64_t)a->d[i] : 0ULL;
        uint64_t bv = (i < b->len) ? (uint64_t)b->d[i] : 0ULL;
        uint64_t sum = av + bv + carry;
        out->d[i] = (uint32_t)(sum & 0xFFFFFFFFULL);
        carry = sum >> 32;
    }
    if (carry != 0ULL) {
        if (max_len >= BIGINT_MAX_LIMBS) {
            return -1;
        }
        out->d[max_len] = (uint32_t)carry;
        out->len = max_len + 1;
    } else {
        out->len = max_len;
    }
    out->sign = (out->len > 0) ? 1 : 0;
    bi_trim(out);
    return 0;
}

/* Assumes |a| >= |b| */
static inline void bi_sub_abs(bigint_t *out, const bigint_t *a, const bigint_t *b) {
    uint64_t borrow = 0ULL;
    int i;
    for (i = 0; i < a->len; ++i) {
        uint64_t av = (uint64_t)a->d[i];
        uint64_t bv = (i < b->len) ? (uint64_t)b->d[i] : 0ULL;
        uint64_t sub = bv + borrow;
        if (av >= sub) {
            out->d[i] = (uint32_t)(av - sub);
            borrow = 0ULL;
        } else {
            out->d[i] = (uint32_t)((1ULL << 32) + av - sub);
            borrow = 1ULL;
        }
    }
    out->len = a->len;
    out->sign = (out->len > 0) ? 1 : 0;
    bi_trim(out);
}

static inline int bi_add(bigint_t *out, const bigint_t *a, const bigint_t *b) {
    bigint_t tmp;
    int cmp;
    if (a->sign == 0) {
        bi_copy(out, b);
        return 0;
    }
    if (b->sign == 0) {
        bi_copy(out, a);
        return 0;
    }
    if (a->sign == b->sign) {
        if (bi_add_abs(&tmp, a, b) != 0) {
            return -1;
        }
        tmp.sign = (tmp.len > 0) ? a->sign : 0;
        bi_copy(out, &tmp);
        return 0;
    }
    cmp = bi_cmp_abs(a, b);
    if (cmp == 0) {
        bi_zero(out);
        return 0;
    }
    if (cmp > 0) {
        bi_sub_abs(&tmp, a, b);
        tmp.sign = a->sign;
    } else {
        bi_sub_abs(&tmp, b, a);
        tmp.sign = b->sign;
    }
    bi_copy(out, &tmp);
    return 0;
}

static inline int bi_sub(bigint_t *out, const bigint_t *a, const bigint_t *b) {
    bigint_t neg_b;
    bi_copy(&neg_b, b);
    neg_b.sign = -neg_b.sign;
    return bi_add(out, a, &neg_b);
}

static inline int bi_mul(bigint_t *out, const bigint_t *a, const bigint_t *b) {
    bigint_t tmp;
    int i, j;
    if (a->sign == 0 || b->sign == 0) {
        bi_zero(out);
        return 0;
    }
    if (a->len + b->len > BIGINT_MAX_LIMBS) {
        return -1;
    }
    memset(tmp.d, 0, (size_t)(a->len + b->len) * sizeof(uint32_t));
    for (i = 0; i < a->len; ++i) {
        uint64_t av = (uint64_t)a->d[i];
        uint64_t carry = 0ULL;
        for (j = 0; j < b->len; ++j) {
            uint64_t prod = av * (uint64_t)b->d[j] + (uint64_t)tmp.d[i + j] + carry;
            tmp.d[i + j] = (uint32_t)(prod & 0xFFFFFFFFULL);
            carry = prod >> 32;
        }
        tmp.d[i + b->len] = (uint32_t)carry;
    }
    tmp.len = a->len + b->len;
    tmp.sign = (a->sign == b->sign) ? 1 : -1;
    bi_trim(&tmp);
    bi_copy(out, &tmp);
    return 0;
}

static inline int bi_bit_len(const bigint_t *a) {
    uint32_t top;
    int bits;
    if (a->len == 0) {
        return 0;
    }
    top = a->d[a->len - 1];
    bits = (a->len - 1) * 32;
    while (top != 0U) {
        bits++;
        top >>= 1;
    }
    return bits;
}

static inline uint32_t bi_get_bit(const bigint_t *a, int idx) {
    int limb = idx / 32;
    int off = idx % 32;
    if (limb >= a->len) {
        return 0U;
    }
    return (a->d[limb] >> off) & 1U;
}

static inline int bi_shl1_add_bit(bigint_t *a, uint32_t bit) {
    uint32_t carry = bit & 1U;
    int i;
    for (i = 0; i < a->len; ++i) {
        uint32_t next_carry = a->d[i] >> 31;
        a->d[i] = (a->d[i] << 1) | carry;
        carry = next_carry;
    }
    if (carry != 0U) {
        if (a->len >= BIGINT_MAX_LIMBS) {
            return -1;
        }
        a->d[a->len] = carry;
        a->len++;
    }
    if (a->len > 0) {
        a->sign = 1;
    }
    bi_trim(a);
    return 0;
}

static inline void bi_shr1(bigint_t *a) {
    uint32_t carry = 0U;
    int i;
    for (i = a->len - 1; i >= 0; --i) {
        uint32_t next_carry = a->d[i] & 1U;
        a->d[i] = (a->d[i] >> 1) | (carry << 31);
        carry = next_carry;
    }
    bi_trim(a);
}

static inline int bi_shl_bits(bigint_t *a, int shift) {
    int limb_shift, bit_shift, i;
    uint32_t carry;
    if (a->sign == 0 || shift <= 0) {
        return 0;
    }
    limb_shift = shift / 32;
    bit_shift = shift % 32;
    if (a->len + limb_shift + (bit_shift > 0 ? 1 : 0) > BIGINT_MAX_LIMBS) {
        return -1;
    }
    if (limb_shift > 0) {
        for (i = a->len - 1; i >= 0; --i) {
            a->d[i + limb_shift] = a->d[i];
        }
        for (i = 0; i < limb_shift; ++i) {
            a->d[i] = 0U;
        }
        a->len += limb_shift;
    }
    if (bit_shift > 0) {
        carry = 0U;
        for (i = limb_shift; i < a->len; ++i) {
            uint32_t next_carry = a->d[i] >> (32 - bit_shift);
            a->d[i] = (a->d[i] << bit_shift) | carry;
            carry = next_carry;
        }
        if (carry != 0U) {
            if (a->len >= BIGINT_MAX_LIMBS) {
                return -1;
            }
            a->d[a->len] = carry;
            a->len++;
        }
    }
    bi_trim(a);
    return 0;
}

static inline int bi_ctz(const bigint_t *a) {
    int i, tz = 0;
    if (a->sign == 0) {
        return 0;
    }
    for (i = 0; i < a->len; ++i) {
        if (a->d[i] == 0U) {
            tz += 32;
        } else {
            uint32_t w = a->d[i];
            while ((w & 1U) == 0U) {
                tz++;
                w >>= 1;
            }
            break;
        }
    }
    return tz;
}

static inline void bi_shr_bits(bigint_t *a, int shift) {
    int limb_shift, bit_shift, i;
    if (a->sign == 0 || shift <= 0) {
        return;
    }
    limb_shift = shift / 32;
    bit_shift = shift % 32;
    if (limb_shift >= a->len) {
        bi_zero(a);
        return;
    }
    if (limb_shift > 0) {
        for (i = 0; i < a->len - limb_shift; ++i) {
            a->d[i] = a->d[i + limb_shift];
        }
        a->len -= limb_shift;
    }
    if (bit_shift > 0) {
        uint32_t carry = 0U;
        for (i = a->len - 1; i >= 0; --i) {
            uint32_t next_carry = a->d[i] << (32 - bit_shift);
            a->d[i] = (a->d[i] >> bit_shift) | carry;
            carry = next_carry;
        }
    }
    bi_trim(a);
}

/* Exact division: computes q = a / b, fails (-1) if b == 0 or remainder != 0. */
static inline int bi_div_exact(bigint_t *q, const bigint_t *a, const bigint_t *b) {
    bigint_t quo, rem, abs_b;
    int bits, i;
    if (b->sign == 0) {
        return -1;
    }
    if (a->sign == 0) {
        bi_zero(q);
        return 0;
    }
    if (bi_is_one_abs(b)) {
        bi_copy(q, a);
        if (b->sign < 0) {
            q->sign = -q->sign;
        }
        return 0;
    }
    if (bi_cmp_abs(a, b) < 0) {
        return -1; /* non-zero remainder */
    }
    bi_copy(&abs_b, b);
    abs_b.sign = 1;
    bi_zero(&rem);
    memset(quo.d, 0, (size_t)a->len * sizeof(uint32_t));
    quo.len = a->len;
    quo.sign = (a->sign == b->sign) ? 1 : -1;

    bits = bi_bit_len(a);
    for (i = bits - 1; i >= 0; --i) {
        if (bi_shl1_add_bit(&rem, bi_get_bit(a, i)) != 0) {
            return -1;
        }
        if (bi_cmp_abs(&rem, &abs_b) >= 0) {
            bi_sub_abs(&rem, &rem, &abs_b);
            quo.d[i / 32] |= (1U << (i % 32));
        }
    }
    if (!bi_is_zero(&rem)) {
        return -1; /* exactness check failed */
    }
    bi_trim(&quo);
    bi_copy(q, &quo);
    return 0;
}

/* Positive binary Stein GCD of |a| and |b|. */
static inline int bi_gcd_abs(bigint_t *out, const bigint_t *a, const bigint_t *b) {
    bigint_t u, v;
    int shift_u, shift_v, common;
    if (a->sign == 0) {
        bi_copy(out, b);
        if (out->sign < 0) out->sign = 1;
        return 0;
    }
    if (b->sign == 0) {
        bi_copy(out, a);
        if (out->sign < 0) out->sign = 1;
        return 0;
    }
    bi_copy(&u, a);
    u.sign = 1;
    bi_copy(&v, b);
    v.sign = 1;
    shift_u = bi_ctz(&u);
    shift_v = bi_ctz(&v);
    common = (shift_u < shift_v) ? shift_u : shift_v;
    bi_shr_bits(&u, shift_u);
    bi_shr_bits(&v, shift_v);

    for (;;) {
        int cmp = bi_cmp_abs(&u, &v);
        if (cmp == 0) {
            break;
        }
        if (cmp > 0) {
            bi_sub_abs(&u, &u, &v);
            bi_shr_bits(&u, bi_ctz(&u));
        } else {
            bi_sub_abs(&v, &v, &u);
            bi_shr_bits(&v, bi_ctz(&v));
        }
    }
    if (bi_shl_bits(&u, common) != 0) {
        return -1;
    }
    bi_copy(out, &u);
    return 0;
}

#endif /* WILKINSON_EXACT_BIGINT_H */
