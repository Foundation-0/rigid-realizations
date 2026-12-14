#include "exact_rigidity_oracle.h"
#include "exact_bigint.h"

static void sym_swap(bigint_t M[EXACT_MAX_DIM][EXACT_MAX_DIM], int n, int a, int b) {
    int i;
    bigint_t tmp;
    if (a == b) {
        return;
    }
    for (i = 0; i < n; ++i) {
        bi_copy(&tmp, &M[a][i]);
        bi_copy(&M[a][i], &M[b][i]);
        bi_copy(&M[b][i], &tmp);
    }
    for (i = 0; i < n; ++i) {
        bi_copy(&tmp, &M[i][a]);
        bi_copy(&M[i][a], &M[i][b]);
        bi_copy(&M[i][b], &tmp);
    }
}

static int gcd_reduce_submatrix(bigint_t M[EXACT_MAX_DIM][EXACT_MAX_DIM], int n, int start) {
    bigint_t g;
    int r, c;
    bi_zero(&g);
    for (r = start; r < n; ++r) {
        for (c = r; c < n; ++c) {
            if (!bi_is_zero(&M[r][c])) {
                if (bi_is_zero(&g)) {
                    bi_copy(&g, &M[r][c]);
                    g.sign = 1;
                } else {
                    bigint_t next_g;
                    if (bi_gcd_abs(&next_g, &g, &M[r][c]) != 0) {
                        return -1;
                    }
                    bi_copy(&g, &next_g);
                }
                if (bi_is_one_abs(&g)) {
                    return 0;
                }
            }
        }
    }
    if (bi_is_zero(&g) || bi_is_one_abs(&g)) {
        return 0;
    }
    for (r = start; r < n; ++r) {
        for (c = r; c < n; ++c) {
            if (!bi_is_zero(&M[r][c])) {
                bigint_t q;
                if (bi_div_exact(&q, &M[r][c], &g) != 0) {
                    return -1;
                }
                bi_copy(&M[r][c], &q);
                if (r != c) {
                    bi_copy(&M[c][r], &q);
                }
            }
        }
    }
    return 0;
}

int exact_bareiss_det_sign(int n, const int64_t *A, int *out_sign) {
    bigint_t M[EXACT_MAX_DIM][EXACT_MAX_DIM];
    bigint_t prev_piv;
    int row_sign = 1;
    int i, j, k;

    if (n < 1 || n > EXACT_MAX_DIM || A == NULL || out_sign == NULL) {
        return -1;
    }
    for (i = 0; i < n; ++i) {
        for (j = 0; j < n; ++j) {
            bi_from_i64(&M[i][j], A[i * n + j]);
        }
    }
    bi_from_i64(&prev_piv, 1);

    for (k = 0; k < n; ++k) {
        int piv = -1;
        for (i = k; i < n; ++i) {
            if (!bi_is_zero(&M[i][k])) {
                piv = i;
                break;
            }
        }
        if (piv < 0) {
            *out_sign = 0;
            return 0;
        }
        if (piv != k) {
            for (j = k; j < n; ++j) {
                bigint_t tmp;
                bi_copy(&tmp, &M[k][j]);
                bi_copy(&M[k][j], &M[piv][j]);
                bi_copy(&M[piv][j], &tmp);
            }
            row_sign = -row_sign;
        }
        for (i = k + 1; i < n; ++i) {
            for (j = k + 1; j < n; ++j) {
                bigint_t p1, p2, num, q;
                if (bi_mul(&p1, &M[i][j], &M[k][k]) != 0) {
                    return -1;
                }
                if (bi_mul(&p2, &M[i][k], &M[k][j]) != 0) {
                    return -1;
                }
                if (bi_sub(&num, &p1, &p2) != 0) {
                    return -1;
                }
                if (bi_div_exact(&q, &num, &prev_piv) != 0) {
                    return -1;
                }
                bi_copy(&M[i][j], &q);
            }
        }
        bi_copy(&prev_piv, &M[k][k]);
    }

    if (bi_is_zero(&M[n - 1][n - 1])) {
        *out_sign = 0;
    } else {
        *out_sign = row_sign * M[n - 1][n - 1].sign;
    }
    return 0;
}

int exact_sylvester_inertia(
    int n,
    const int64_t *A,
    int *out_pos,
    int *out_neg,
    int *out_zero
) {
    bigint_t M[EXACT_MAX_DIM][EXACT_MAX_DIM];
    int pos = 0, neg = 0, zero = 0;
    int i, j, k;

    if (n < 1 || n > EXACT_MAX_DIM || A == NULL ||
        out_pos == NULL || out_neg == NULL || out_zero == NULL) {
        return -1;
    }
    for (i = 0; i < n; ++i) {
        for (j = 0; j < n; ++j) {
            if (A[i * n + j] != A[j * n + i]) {
                return -1; /* matrix must be exact symmetric */
            }
            bi_from_i64(&M[i][j], A[i * n + j]);
        }
    }

    k = 0;
    while (k < n) {
        int best_i = -1;
        int best_bits = 0;
        for (i = k; i < n; ++i) {
            if (!bi_is_zero(&M[i][i])) {
                int bits = bi_bit_len(&M[i][i]);
                if (best_i < 0 || bits < best_bits) {
                    best_i = i;
                    best_bits = bits;
                }
            }
        }

        if (best_i >= 0) {
            bigint_t abs_a;
            int sgn_a, r, c;
            if (best_i != k) {
                sym_swap(M, n, k, best_i);
            }
            sgn_a = M[k][k].sign;
            bi_copy(&abs_a, &M[k][k]);
            abs_a.sign = 1;
            if (sgn_a > 0) {
                pos++;
            } else {
                neg++;
            }
            for (r = k + 1; r < n; ++r) {
                for (c = r; c < n; ++c) {
                    bigint_t t1, t2, val;
                    if (bi_mul(&t1, &abs_a, &M[r][c]) != 0) {
                        return -1;
                    }
                    if (bi_mul(&t2, &M[r][k], &M[k][c]) != 0) {
                        return -1;
                    }
                    if (sgn_a > 0) {
                        if (bi_sub(&val, &t1, &t2) != 0) {
                            return -1;
                        }
                    } else {
                        if (bi_add(&val, &t1, &t2) != 0) {
                            return -1;
                        }
                    }
                    bi_copy(&M[r][c], &val);
                    if (r != c) {
                        bi_copy(&M[c][r], &val);
                    }
                }
            }
            if (gcd_reduce_submatrix(M, n, k + 1) != 0) {
                return -1;
            }
            k += 1;
        } else {
            int best_r = -1, best_c = -1;
            int best_pair_bits = 0;
            for (i = k; i < n; ++i) {
                for (j = i + 1; j < n; ++j) {
                    if (!bi_is_zero(&M[i][j])) {
                        int bits = bi_bit_len(&M[i][j]);
                        if (best_r < 0 || bits < best_pair_bits) {
                            best_r = i;
                            best_c = j;
                            best_pair_bits = bits;
                        }
                    }
                }
            }
            if (best_r < 0) {
                zero += (n - k);
                break;
            }
            if (best_r != k) {
                sym_swap(M, n, k, best_r);
            }
            if (best_c != k + 1) {
                sym_swap(M, n, k + 1, best_c);
            }
            if (!bi_is_zero(&M[k][k]) || !bi_is_zero(&M[k + 1][k + 1]) ||
                bi_is_zero(&M[k][k + 1])) {
                return -1;
            }
            {
                bigint_t abs_b;
                int sgn_b = M[k][k + 1].sign;
                int r, c;
                bi_copy(&abs_b, &M[k][k + 1]);
                abs_b.sign = 1;
                pos += 1;
                neg += 1;
                for (r = k + 2; r < n; ++r) {
                    for (c = r; c < n; ++c) {
                        bigint_t t1, u, v, uv, val;
                        if (bi_mul(&t1, &abs_b, &M[r][c]) != 0) {
                            return -1;
                        }
                        if (bi_mul(&u, &M[r][k], &M[c][k + 1]) != 0) {
                            return -1;
                        }
                        if (bi_mul(&v, &M[r][k + 1], &M[c][k]) != 0) {
                            return -1;
                        }
                        if (bi_add(&uv, &u, &v) != 0) {
                            return -1;
                        }
                        if (sgn_b > 0) {
                            if (bi_sub(&val, &t1, &uv) != 0) {
                                return -1;
                            }
                        } else {
                            if (bi_add(&val, &t1, &uv) != 0) {
                                return -1;
                            }
                        }
                        bi_copy(&M[r][c], &val);
                        if (r != c) {
                            bi_copy(&M[c][r], &val);
                        }
                    }
                }
                if (gcd_reduce_submatrix(M, n, k + 2) != 0) {
                    return -1;
                }
            }
            k += 2;
        }
    }

    if (pos + neg + zero != n) {
        return -1;
    }
    *out_pos = pos;
    *out_neg = neg;
    *out_zero = zero;
    return 0;
}

int exact_verify_connelly_equilibrium(
    int n,
    int d,
    const int64_t *P,
    const int64_t *Omega
) {
    int i, j, c;
    int fast_ok = 1;
    if (n < d + 2 || n > EXACT_MAX_DIM || (d != 2 && d != 3) ||
        P == NULL || Omega == NULL) {
        return -1;
    }
    for (i = 0; i < n; ++i) {
        for (j = i + 1; j < n; ++j) {
            if (Omega[i * n + j] != Omega[j * n + i]) {
                return -1;
            }
        }
    }
    for (i = 0; i < n * n; ++i) {
        if (Omega[i] < -1000000000LL || Omega[i] > 1000000000LL) {
            fast_ok = 0;
            break;
        }
    }
    if (fast_ok) {
        for (i = 0; i < n * d; ++i) {
            if (P[i] < -100000000LL || P[i] > 100000000LL) {
                fast_ok = 0;
                break;
            }
        }
    }
    /* Fast overflow-free exact int64 path: n <= 12 => |sum| <= 1.2e18 < INT64_MAX. */
    if (fast_ok) {
        for (i = 0; i < n; ++i) {
            int64_t row_sum = 0;
            for (j = 0; j < n; ++j) {
                row_sum += Omega[i * n + j];
            }
            if (row_sum != 0) {
                return -1;
            }
            for (c = 0; c < d; ++c) {
                int64_t acc = 0;
                for (j = 0; j < n; ++j) {
                    acc += Omega[i * n + j] * P[j * d + c];
                }
                if (acc != 0) {
                    return -1;
                }
            }
        }
        return 0;
    }

    /* Full multi-word exact bigint path for large entries. */
    for (i = 0; i < n; ++i) {
        bigint_t row_sum;
        bi_zero(&row_sum);
        for (j = 0; j < n; ++j) {
            bigint_t entry, next_sum;
            bi_from_i64(&entry, Omega[i * n + j]);
            if (bi_add(&next_sum, &row_sum, &entry) != 0) {
                return -1;
            }
            bi_copy(&row_sum, &next_sum);
        }
        if (!bi_is_zero(&row_sum)) {
            return -1;
        }
        for (c = 0; c < d; ++c) {
            bigint_t acc;
            bi_zero(&acc);
            for (j = 0; j < n; ++j) {
                bigint_t o_ij, p_jc, prod, next_acc;
                bi_from_i64(&o_ij, Omega[i * n + j]);
                bi_from_i64(&p_jc, P[j * d + c]);
                if (bi_mul(&prod, &o_ij, &p_jc) != 0) {
                    return -1;
                }
                if (bi_add(&next_acc, &acc, &prod) != 0) {
                    return -1;
                }
                bi_copy(&acc, &next_acc);
            }
            if (!bi_is_zero(&acc)) {
                return -1;
            }
        }
    }
    return 0;
}

int exact_classify_connelly_stress(
    int n,
    int d,
    const int64_t *P,
    const int64_t *Omega,
    int *out_class,
    int *out_pos,
    int *out_neg,
    int *out_zero
) {
    int pos = 0, neg = 0, zero = 0;
    if (out_class == NULL) {
        return -1;
    }
    if (exact_verify_connelly_equilibrium(n, d, P, Omega) != 0) {
        return -1;
    }
    if (exact_sylvester_inertia(n, Omega, &pos, &neg, &zero) != 0) {
        return -1;
    }
    if (out_pos != NULL) *out_pos = pos;
    if (out_neg != NULL) *out_neg = neg;
    if (out_zero != NULL) *out_zero = zero;
    if (neg > 0) {
        *out_class = -1;
    } else if (zero == d + 1 && pos == n - d - 1) {
        *out_class = 1;
    } else {
        *out_class = 0;
    }
    return 0;
}
