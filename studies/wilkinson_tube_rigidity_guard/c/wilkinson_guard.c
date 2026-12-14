#include "wilkinson_guard.h"
#include "exact_rigidity_oracle.h"

#include <math.h>
#include <stddef.h>

#define BINARY64_EXACT_INT_LIMIT 9007199254740992LL /* 2^53 */
#define UNIT_ROUNDOFF 1.1102230246251565e-16        /* 2^-53 */

static int i64_is_exact_binary64(int64_t v) {
    return (v >= -BINARY64_EXACT_INT_LIMIT && v <= BINARY64_EXACT_INT_LIMIT);
}

static int simplex_is_affinely_independent(int d, const int64_t *P) {
    int64_t B[16];
    int i, j;
    int sgn = 0;

    /* Fast overflow-free exact integer check when coordinates are bounded */
    if (d == 2) {
        int ok_fast = 1;
        for (i = 0; i < 3; ++i) {
            for (j = 0; j < 2; ++j) {
                int64_t v = P[i * 2 + j];
                if (v < -100000000LL || v > 100000000LL) {
                    ok_fast = 0;
                }
            }
        }
        if (ok_fast) {
            int64_t dx1 = P[2] - P[0];
            int64_t dy1 = P[3] - P[1];
            int64_t dx2 = P[4] - P[0];
            int64_t dy2 = P[5] - P[1];
            return (dx1 * dy2 - dy1 * dx2) != 0;
        }
    } else if (d == 3) {
        int ok_fast = 1;
        for (i = 0; i < 4; ++i) {
            for (j = 0; j < 3; ++j) {
                int64_t v = P[i * 3 + j];
                if (v < -50000LL || v > 50000LL) {
                    ok_fast = 0;
                }
            }
        }
        if (ok_fast) {
            int64_t x1 = P[3] - P[0], y1 = P[4] - P[1], z1 = P[5] - P[2];
            int64_t x2 = P[6] - P[0], y2 = P[7] - P[1], z2 = P[8] - P[2];
            int64_t x3 = P[9] - P[0], y3 = P[10] - P[1], z3 = P[11] - P[2];
            int64_t det3 = x1 * (y2 * z3 - z2 * y3)
                         - y1 * (x2 * z3 - z2 * x3)
                         + z1 * (x2 * y3 - y2 * x3);
            return det3 != 0;
        }
    }

    for (i = 0; i < d + 1; ++i) {
        B[i * (d + 1) + 0] = 1;
        for (j = 0; j < d; ++j) {
            B[i * (d + 1) + (j + 1)] = P[i * d + j];
        }
    }
    if (exact_bareiss_det_sign(d + 1, B, &sgn) != 0) {
        return 0;
    }
    return sgn != 0;
}

int guard_det_sign(int n, const int64_t *A, int *out_sign, int *out_escalated) {
    double LU[EXACT_MAX_DIM][EXACT_MAX_DIM];
    double row_pa[EXACT_MAX_DIM];
    double s[EXACT_MAX_DIM];
    double u_row[EXACT_MAX_DIM];
    double p[EXACT_MAX_DIM];
    double q[EXACT_MAX_DIM];
    int swaps = 0;
    int i, j, k, m;
    double gamma_np1, q_max, rho;

    if (n < 1 || n > EXACT_MAX_DIM || A == NULL ||
        out_sign == NULL || out_escalated == NULL) {
        return -1;
    }

    /* Bit-exact input gate + single-pass copy & row L1 norm of A. */
    for (i = 0; i < n; ++i) {
        double rsum = 0.0;
        for (j = 0; j < n; ++j) {
            int64_t v = A[i * n + j];
            double dv;
            if (!i64_is_exact_binary64(v)) {
                *out_escalated = 1;
                return exact_bareiss_det_sign(n, A, out_sign);
            }
            dv = (double)v;
            LU[i][j] = dv;
            rsum += fabs(dv);
        }
        row_pa[i] = rsum;
    }

    /* Tier 0: Packed in-place Doolittle dot-product LU with partial pivoting. */
    for (k = 0; k < n; ++k) {
        int piv = k;
        double max_abs = -1.0;

        for (i = k; i < n; ++i) {
            double acc = LU[i][k];
            for (m = 0; m < k; ++m) {
                acc -= LU[i][m] * LU[m][k];
            }
            s[i] = acc;
            if (fabs(acc) > max_abs) {
                max_abs = fabs(acc);
                piv = i;
            }
        }

        /* Subnormal / overflow / zero-pivot protection. */
        if (!(max_abs >= 1e-150 && max_abs <= 1e150)) {
            *out_escalated = 1;
            return exact_bareiss_det_sign(n, A, out_sign);
        }

        if (piv != k) {
            double tmp;
            for (j = 0; j < n; ++j) {
                tmp = LU[k][j];
                LU[k][j] = LU[piv][j];
                LU[piv][j] = tmp;
            }
            tmp = row_pa[k];
            row_pa[k] = row_pa[piv];
            row_pa[piv] = tmp;
            tmp = s[k];
            s[k] = s[piv];
            s[piv] = tmp;
            swaps++;
        }

        LU[k][k] = s[k];
        for (i = k + 1; i < n; ++i) {
            LU[i][k] = s[i] / s[k];
        }

        for (j = k + 1; j < n; ++j) {
            double acc = LU[k][j];
            for (m = 0; m < k; ++m) {
                acc -= LU[k][m] * LU[m][j];
            }
            LU[k][j] = acc;
        }
    }

    /*
     * Tier 0 O(n^2) Higham-Neumann backward-error certificate:
     *   |PA - L*U| <= gamma_{n+1} * (|PA| + |L|*|U|)
     *   ||U^{-1} L^{-1} (PA - L*U)||_inf <= gamma_{n+1} * max_i q[i].
     * Require 4 * gamma_{n+1} * max_i q[i] < 0.25 (16x safety margin).
     */
    gamma_np1 = ((double)(n + 1) * UNIT_ROUNDOFF) /
                (1.0 - (double)(n + 1) * UNIT_ROUNDOFF);

    for (m = 0; m < n; ++m) {
        double rs = 0.0;
        for (j = m; j < n; ++j) {
            rs += fabs(LU[m][j]);
        }
        u_row[m] = rs;
    }

    for (i = 0; i < n; ++i) {
        double acc = row_pa[i] + u_row[i]; /* L[i][i] = 1 */
        for (m = 0; m < i; ++m) {
            acc += fabs(LU[i][m]) * (u_row[m] + p[m]);
        }
        p[i] = acc;
    }

    q_max = 0.0;
    for (i = n - 1; i >= 0; --i) {
        double acc = p[i];
        double diag = fabs(LU[i][i]);
        for (j = i + 1; j < n; ++j) {
            acc += fabs(LU[i][j]) * q[j];
        }
        q[i] = acc / diag;
        if (!isfinite(q[i]) || q[i] > 1e150) {
            *out_escalated = 1;
            return exact_bareiss_det_sign(n, A, out_sign);
        }
        if (q[i] > q_max) {
            q_max = q[i];
        }
    }

    rho = 4.0 * gamma_np1 * q_max;
    if (isfinite(rho) && rho < 0.25) {
        int det_sgn = (swaps & 1) ? -1 : 1;
        for (i = 0; i < n; ++i) {
            if (LU[i][i] < 0.0) {
                det_sgn = -det_sgn;
            }
        }
        *out_sign = det_sgn;
        *out_escalated = 0;
        return 0;
    }

    *out_escalated = 1;
    return exact_bareiss_det_sign(n, A, out_sign);
}

int guard_connelly_psd(
    int n,
    int d,
    const int64_t *P,
    const int64_t *Omega,
    int verify_eq,
    int *out_class,
    int *out_escalated
) {
    int m, i, j, k;
    double S[EXACT_MAX_DIM][EXACT_MAX_DIM];
    double L[EXACT_MAX_DIM][EXACT_MAX_DIM];
    double trace = 0.0;
    double alpha;
    int fail_k = -1;

    if (n < d + 2 || n > EXACT_MAX_DIM || (d != 2 && d != 3) ||
        P == NULL || Omega == NULL || out_class == NULL || out_escalated == NULL) {
        return -1;
    }

    if (verify_eq) {
        if (exact_verify_connelly_equilibrium(n, d, P, Omega) != 0) {
            return -1;
        }
    }

    m = n - (d + 1);

    /* Fast exact negative diagonal witness on full Omega (always valid!). */
    for (i = 0; i < n; ++i) {
        if (Omega[i * n + i] < 0) {
            *out_class = -1;
            *out_escalated = 0;
            return 0;
        }
    }

    /* Check reference simplex affine independence and bit-exact S entries. */
    if (!simplex_is_affinely_independent(d, P)) {
        int pos = 0, neg = 0, zero = 0;
        *out_escalated = 1;
        if (exact_sylvester_inertia(n, Omega, &pos, &neg, &zero) != 0) {
            return -1;
        }
        *out_class = (neg > 0) ? -1 : ((zero == d + 1 && pos == m) ? 1 : 0);
        return 0;
    }

    for (i = 0; i < m; ++i) {
        for (j = 0; j < m; ++j) {
            int64_t v = Omega[(d + 1 + i) * n + (d + 1 + j)];
            if (v != Omega[(d + 1 + j) * n + (d + 1 + i)] || !i64_is_exact_binary64(v)) {
                int pos = 0, neg = 0, zero = 0;
                *out_escalated = 1;
                if (exact_sylvester_inertia(n, Omega, &pos, &neg, &zero) != 0) {
                    return -1;
                }
                *out_class = (neg > 0) ? -1 : ((zero == d + 1 && pos == m) ? 1 : 0);
                return 0;
            }
            S[i][j] = (double)v;
            L[i][j] = 0.0;
        }
        trace += S[i][i];
    }

    /* Tier 0A: Rump shifted Cholesky on S - alpha * I (Rump 2006). */
    if (isfinite(trace) && trace > 0.0 && trace <= 1e120) {
        int row_complete = 0;
        alpha = 8.0 * (double)(m + 2) * UNIT_ROUNDOFF * trace;
        for (i = 0; i < m; ++i) {
            double diag;
            for (j = 0; j < i; ++j) {
                double sum = S[i][j];
                for (k = 0; k < j; ++k) {
                    sum -= L[i][k] * L[j][k];
                }
                L[i][j] = sum / L[j][j];
                if (!isfinite(L[i][j]) || fabs(L[i][j]) > 1e150) {
                    fail_k = i;
                    row_complete = 0;
                    break;
                }
            }
            if (fail_k >= 0) {
                break;
            }
            diag = (S[i][i] - alpha);
            for (k = 0; k < i; ++k) {
                diag -= L[i][k] * L[i][k];
            }
            if (!(diag >= 1e-250 && diag <= 1e250) || !isfinite(diag)) {
                fail_k = i;
                row_complete = 1;
                break;
            }
            L[i][i] = sqrt(diag);
        }

        if (fail_k < 0) {
            /* Rigorously certified S > 0, hence Omega is maximal-rank PSD. */
            *out_class = 1;
            *out_escalated = 0;
            return 0;
        }

        /*
         * Tier 0B: Certified Rayleigh negative witness using the prefix L[0..fail_k-1].
         * Solve L_{0:k}^T y = -L_{k, 0:k}^T and set v = (y, 1, 0, ...).
         */
        if (fail_k > 0 && row_complete) {
            double v[EXACT_MAX_DIM];
            int ok_v = 1;
            for (i = 0; i < m; ++i) {
                v[i] = 0.0;
            }
            v[fail_k] = 1.0;
            for (i = fail_k - 1; i >= 0; --i) {
                double rhs = -L[fail_k][i];
                for (j = i + 1; j < fail_k; ++j) {
                    rhs -= L[j][i] * v[j];
                }
                if (!(fabs(L[i][i]) >= 1e-150)) {
                    ok_v = 0;
                    break;
                }
                v[i] = rhs / L[i][i];
                if (!isfinite(v[i]) || fabs(v[i]) > 1e60) {
                    ok_v = 0;
                    break;
                }
            }
            if (ok_v) {
                double q = 0.0, abs_q = 0.0;
                for (i = 0; i < m; ++i) {
                    for (j = 0; j < m; ++j) {
                        double term = v[i] * S[i][j] * v[j];
                        q += term;
                        abs_q += fabs(v[i]) * fabs(S[i][j]) * fabs(v[j]);
                    }
                }
                if (isfinite(q) && isfinite(abs_q) && abs_q <= 1e150 &&
                    q < -16.0 * (double)(m + 2) * UNIT_ROUNDOFF * abs_q) {
                    *out_class = -1;
                    *out_escalated = 0;
                    return 0;
                }
            }
        }
    }

    /* Tier 1 escalation: exact integer Sylvester inertia on full Omega. */
    {
        int pos = 0, neg = 0, zero = 0;
        *out_escalated = 1;
        if (exact_sylvester_inertia(n, Omega, &pos, &neg, &zero) != 0) {
            return -1;
        }
        *out_class = (neg > 0) ? -1 : ((zero == d + 1 && pos == m) ? 1 : 0);
        return 0;
    }
}
