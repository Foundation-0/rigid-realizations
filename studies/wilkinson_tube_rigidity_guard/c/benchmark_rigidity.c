#define _POSIX_C_SOURCE 200809L

#include "exact_bigint.h"
#include "exact_rigidity_oracle.h"
#include "wilkinson_guard.h"

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define B64_EPS 2.2204460492503131e-16 /* 2^-52 */

/* ---------------- Standard Raw binary64 Baselines ---------------- */

/* Standard partial-pivoting Gaussian elimination in binary64. */
static void raw_b64_lu(
    int n,
    const int64_t *A_in,
    int *out_det_sign,
    int *out_singular
) {
    double M[EXACT_MAX_DIM][EXACT_MAX_DIM];
    int i, j, k;
    int swaps = 0;
    double max_u = 0.0;
    double min_u = 1e300;
    int sgn = 1;

    for (i = 0; i < n; ++i) {
        for (j = 0; j < n; ++j) {
            M[i][j] = (double)A_in[i * n + j];
        }
    }

    for (k = 0; k < n; ++k) {
        int piv = k;
        double best = fabs(M[k][k]);
        for (i = k + 1; i < n; ++i) {
            double v = fabs(M[i][k]);
            if (v > best) {
                best = v;
                piv = i;
            }
        }
        if (best == 0.0 || !isfinite(best)) {
            *out_det_sign = 0;
            *out_singular = 1;
            return;
        }
        if (piv != k) {
            for (j = k; j < n; ++j) {
                double tmp = M[k][j];
                M[k][j] = M[piv][j];
                M[piv][j] = tmp;
            }
            swaps++;
        }
        for (i = k + 1; i < n; ++i) {
            double fac = M[i][k] / M[k][k];
            M[i][k] = 0.0;
            for (j = k + 1; j < n; ++j) {
                M[i][j] -= fac * M[k][j];
            }
        }
    }

    for (i = 0; i < n; ++i) {
        double d = M[i][i];
        double ad = fabs(d);
        if (!isfinite(d) || d == 0.0) {
            *out_det_sign = 0;
            *out_singular = 1;
            return;
        }
        if (ad > max_u) max_u = ad;
        if (ad < min_u) min_u = ad;
        if (d < 0.0) sgn = -sgn;
    }
    if (swaps & 1) {
        sgn = -sgn;
    }

    /* Standard relative rank threshold (LAPACK/NumPy convention: n * eps * max_u). */
    if (min_u <= (double)n * B64_EPS * max_u) {
        *out_singular = 1;
    } else {
        *out_singular = 0;
    }
    *out_det_sign = sgn;
}

/* One-sided Jacobi SVD in binary64 (matching numpy.linalg.matrix_rank tol). */
static void raw_b64_svd_singular(
    int n,
    const int64_t *A_in,
    int *out_singular
) {
    double C[EXACT_MAX_DIM][EXACT_MAX_DIM];
    double s_max = 0.0, s_min = 1e300;
    int i, j, k, sweep;

    for (i = 0; i < n; ++i) {
        for (j = 0; j < n; ++j) {
            C[i][j] = (double)A_in[i * n + j];
        }
    }

    for (sweep = 0; sweep < 60; ++sweep) {
        int rotated = 0;
        for (i = 0; i < n; ++i) {
            for (j = i + 1; j < n; ++j) {
                double a = 0.0, b = 0.0, c = 0.0;
                for (k = 0; k < n; ++k) {
                    a += C[k][i] * C[k][i];
                    b += C[k][j] * C[k][j];
                    c += C[k][i] * C[k][j];
                }
                if (fabs(c) > 1e-15 * sqrt(a * b)) {
                    double zeta = (b - a) / (2.0 * c);
                    double t = (zeta >= 0.0)
                        ? (1.0 / (zeta + sqrt(1.0 + zeta * zeta)))
                        : (-1.0 / (-zeta + sqrt(1.0 + zeta * zeta)));
                    double cs = 1.0 / sqrt(1.0 + t * t);
                    double sn = cs * t;
                    for (k = 0; k < n; ++k) {
                        double ci = C[k][i];
                        double cj = C[k][j];
                        C[k][i] = cs * ci - sn * cj;
                        C[k][j] = sn * ci + cs * cj;
                    }
                    rotated = 1;
                }
            }
        }
        if (!rotated) {
            break;
        }
    }

    for (j = 0; j < n; ++j) {
        double col_norm = 0.0;
        for (i = 0; i < n; ++i) {
            col_norm += C[i][j] * C[i][j];
        }
        col_norm = sqrt(col_norm);
        if (!isfinite(col_norm)) {
            *out_singular = 1;
            return;
        }
        if (col_norm > s_max) s_max = col_norm;
        if (col_norm < s_min) s_min = col_norm;
    }

    if (s_max == 0.0 || s_min <= (double)n * B64_EPS * s_max) {
        *out_singular = 1;
    } else {
        *out_singular = 0;
    }
}

/* Full n x n symmetric cyclic Jacobi eigensolver (binary64 eigvalsh). */
static void raw_b64_connelly_eigvalsh(
    int n,
    int d,
    const int64_t *Omega,
    int *out_class
) {
    double A[EXACT_MAX_DIM][EXACT_MAX_DIM];
    int i, j, k, sweep;
    double max_abs_eig = 0.0;
    double tol;
    int n_neg = 0, n_zero = 0, n_pos = 0;

    for (i = 0; i < n; ++i) {
        for (j = 0; j < n; ++j) {
            A[i][j] = (double)Omega[i * n + j];
        }
    }

    for (sweep = 0; sweep < 80; ++sweep) {
        double off = 0.0;
        for (i = 0; i < n; ++i) {
            for (j = i + 1; j < n; ++j) {
                off += A[i][j] * A[i][j];
            }
        }
        if (off == 0.0) {
            break;
        }
        for (i = 0; i < n; ++i) {
            for (j = i + 1; j < n; ++j) {
                double aij = A[i][j];
                if (fabs(aij) <= 1e-300) {
                    continue;
                }
                {
                    double diff = A[j][j] - A[i][i];
                    double t, cs, sn, tau;
                    if (fabs(aij) < 1e-16 * fabs(diff)) {
                        t = aij / diff;
                    } else {
                        double theta = 0.5 * diff / aij;
                        t = 1.0 / (fabs(theta) + sqrt(1.0 + theta * theta));
                        if (theta < 0.0) t = -t;
                    }
                    cs = 1.0 / sqrt(1.0 + t * t);
                    sn = t * cs;
                    tau = sn / (1.0 + cs);

                    A[i][i] -= t * aij;
                    A[j][j] += t * aij;
                    A[i][j] = 0.0;
                    A[j][i] = 0.0;

                    for (k = 0; k < n; ++k) {
                        if (k != i && k != j) {
                            double aki = A[k][i];
                            double akj = A[k][j];
                            double nki = aki - sn * (akj + tau * aki);
                            double nkj = akj + sn * (aki - tau * akj);
                            A[k][i] = nki;
                            A[i][k] = nki;
                            A[k][j] = nkj;
                            A[j][k] = nkj;
                        }
                    }
                }
            }
        }
    }

    for (i = 0; i < n; ++i) {
        double ae = fabs(A[i][i]);
        if (ae > max_abs_eig) max_abs_eig = ae;
    }
    tol = (double)n * B64_EPS * max_abs_eig;
    for (i = 0; i < n; ++i) {
        double ev = A[i][i];
        if (ev < -tol) {
            n_neg++;
        } else if (fabs(ev) <= tol) {
            n_zero++;
        } else {
            n_pos++;
        }
    }

    if (n_neg > 0) {
        *out_class = -1;
    } else if (n_zero == d + 1 && n_pos == n - d - 1) {
        *out_class = 1;
    } else {
        *out_class = 0;
    }
}

/* Raw unshifted binary64 Cholesky on reduced m x m submatrix Omega_{22}. */
static void raw_b64_connelly_cholesky(
    int n,
    int d,
    const int64_t *Omega,
    int *out_class
) {
    int m = n - (d + 1);
    double L[EXACT_MAX_DIM][EXACT_MAX_DIM];
    int i, j, k;

    for (i = 0; i < m; ++i) {
        for (j = 0; j < m; ++j) {
            L[i][j] = 0.0;
        }
    }
    for (i = 0; i < m; ++i) {
        double diag;
        for (j = 0; j < i; ++j) {
            double sum = (double)Omega[(d + 1 + i) * n + (d + 1 + j)];
            for (k = 0; k < j; ++k) {
                sum -= L[i][k] * L[j][k];
            }
            L[i][j] = sum / L[j][j];
        }
        diag = (double)Omega[(d + 1 + i) * n + (d + 1 + i)];
        for (k = 0; k < i; ++k) {
            diag -= L[i][k] * L[i][k];
        }
        if (!(diag > 0.0) || !isfinite(diag)) {
            *out_class = -1;
            return;
        }
        L[i][i] = sqrt(diag);
    }
    *out_class = 1;
}

/* ---------------- Matrix Builders (Exact Integer) ---------------- */

static void build_k33_pinned_matrix(const int64_t *pts, int64_t M[81]) {
    /* Pin v0x (0), v0y (1), v1y (3); keep cols [2, 4,5, 6,7, 8,9, 10,11]. */
    static const int keep[9] = {2, 4, 5, 6, 7, 8, 9, 10, 11};
    int i, j, r = 0, c;
    for (i = 0; i < 3; ++i) {
        for (j = 3; j < 6; ++j) {
            int64_t full[12] = {0};
            int64_t dx = pts[2 * i] - pts[2 * j];
            int64_t dy = pts[2 * i + 1] - pts[2 * j + 1];
            full[2 * i] = dx;
            full[2 * i + 1] = dy;
            full[2 * j] = -dx;
            full[2 * j + 1] = -dy;
            for (c = 0; c < 9; ++c) {
                M[r * 9 + c] = full[keep[c]];
            }
            r++;
        }
    }
}

static int bi_to_i64_exact(const bigint_t *a, int64_t *out) {
    uint64_t mag = 0ULL;
    if (a->sign == 0) {
        *out = 0;
        return 0;
    }
    if (a->len > 2) {
        return -1;
    }
    mag = (uint64_t)a->d[0];
    if (a->len == 2) {
        mag |= ((uint64_t)a->d[1]) << 32;
    }
    if (a->sign > 0) {
        if (mag > (uint64_t)INT64_MAX) {
            return -1;
        }
        *out = (int64_t)mag;
        return 0;
    }
    if (mag > ((uint64_t)INT64_MAX) + 1ULL) {
        return -1;
    }
    if (mag == ((uint64_t)INT64_MAX) + 1ULL) {
        *out = INT64_MIN;
        return 0;
    }
    *out = -(int64_t)mag;
    return 0;
}

/* Overflow-free exact 2D cross component u1*v2 - u2*v1 via bigint_t. */
static int cross2_exact_i64(int64_t u1, int64_t v2, int64_t u2, int64_t v1, int64_t *out) {
    bigint_t bu1, bv2, bu2, bv1, p1, p2, diff;
    bi_from_i64(&bu1, u1);
    bi_from_i64(&bv2, v2);
    bi_from_i64(&bu2, u2);
    bi_from_i64(&bv1, v1);
    if (bi_mul(&p1, &bu1, &bv2) != 0) return -1;
    if (bi_mul(&p2, &bu2, &bv1) != 0) return -1;
    if (bi_sub(&diff, &p1, &p2) != 0) return -1;
    return bi_to_i64_exact(&diff, out);
}

/*
 * Build 6x6 Stewart-Gough Plucker Jacobian J[i] = [B_i - A_i, A_i x B_i].
 * Uses the exact algebraic identity A x B = A x (B - A) evaluated via bigint_t
 * so large world-frame translations never trigger signed 64-bit UB.
 */
static int build_sg_plucker_matrix(
    const int64_t *A_pts,
    const int64_t *B_pts,
    int64_t J[36]
) {
    int i;
    for (i = 0; i < 6; ++i) {
        int64_t ax = A_pts[3 * i], ay = A_pts[3 * i + 1], az = A_pts[3 * i + 2];
        int64_t bx = B_pts[3 * i], by = B_pts[3 * i + 1], bz = B_pts[3 * i + 2];
        bigint_t bax, bay, baz, bbx, bby, bbz, bdx, bdy, bdz;
        int64_t dx, dy, dz;
        bi_from_i64(&bax, ax); bi_from_i64(&bay, ay); bi_from_i64(&baz, az);
        bi_from_i64(&bbx, bx); bi_from_i64(&bby, by); bi_from_i64(&bbz, bz);
        if (bi_sub(&bdx, &bbx, &bax) != 0 || bi_to_i64_exact(&bdx, &dx) != 0) return -1;
        if (bi_sub(&bdy, &bby, &bay) != 0 || bi_to_i64_exact(&bdy, &dy) != 0) return -1;
        if (bi_sub(&bdz, &bbz, &baz) != 0 || bi_to_i64_exact(&bdz, &dz) != 0) return -1;
        J[i * 6 + 0] = dx;
        J[i * 6 + 1] = dy;
        J[i * 6 + 2] = dz;
        if (cross2_exact_i64(ay, dz, az, dy, &J[i * 6 + 3]) != 0) return -1;
        if (cross2_exact_i64(az, dx, ax, dz, &J[i * 6 + 4]) != 0) return -1;
        if (cross2_exact_i64(ax, dy, ay, dx, &J[i * 6 + 5]) != 0) return -1;
    }
    return 0;
}

/* ---------------- Suite Verification Runner ---------------- */

static int run_suite(const char *in_path, const char *out_path) {
    FILE *fin = fopen(in_path, "r");
    FILE *fout = fopen(out_path, "w");
    char line[16384];
    int count = 0;

    if (fin == NULL || fout == NULL) {
        fprintf(stderr, "Failed to open suite input/output files.\n");
        if (fin) fclose(fin);
        if (fout) fclose(fout);
        return 1;
    }

    fprintf(fout, "family\tid\tis_cliff\tsubfamily\texact\tguard\tescalated\traw_a\traw_b\traw_sgn\n");

    while (fgets(line, (int)sizeof(line), fin) != NULL) {
        char fam[8];
        int id = 0, is_cliff = 0;
        char sub[64];
        char *p = line;
        int nread = 0;

        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') {
            continue;
        }
        if (sscanf(p, "%7s %d %d %63s%n", fam, &id, &is_cliff, sub, &nread) != 4) {
            fprintf(stderr, "Malformed suite line at count %d\n", count);
            fclose(fin);
            fclose(fout);
            return 1;
        }
        p += nread;

        if (strcmp(fam, "F1") == 0) {
            int64_t pts[6][2];
            int64_t M[81];
            int i, ex_sgn = 0, g_sgn = 0, g_esc = 0;
            int lu_sgn = 0, lu_sing = 0, svd_sing = 0;
            for (i = 0; i < 6; ++i) {
                if (sscanf(p, " %" SCNd64 " %" SCNd64 "%n", &pts[i][0], &pts[i][1], &nread) != 2) {
                    fprintf(stderr, "Malformed F1 coordinates at id %d\n", id);
                    fclose(fin);
                    fclose(fout);
                    return 1;
                }
                p += nread;
            }
            build_k33_pinned_matrix(&pts[0][0], M);
            if (exact_bareiss_det_sign(9, M, &ex_sgn) != 0) {
                fprintf(stderr, "Exact Bareiss failed on F1 id %d\n", id);
                fclose(fin);
                fclose(fout);
                return 1;
            }
            if (guard_det_sign(9, M, &g_sgn, &g_esc) != 0) {
                fprintf(stderr, "Guard failed on F1 id %d\n", id);
                fclose(fin);
                fclose(fout);
                return 1;
            }
            raw_b64_lu(9, M, &lu_sgn, &lu_sing);
            raw_b64_svd_singular(9, M, &svd_sing);
            /* raw_a: LU rigid(1)/flexible(0), raw_b: SVD rigid(1)/flexible(0), raw_sgn: LU det sign */
            fprintf(fout, "F1\t%d\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%d\n",
                    id, is_cliff, sub, ex_sgn, g_sgn, g_esc,
                    lu_sing ? 0 : 1, svd_sing ? 0 : 1, lu_sgn);
        } else if (strcmp(fam, "F2") == 0) {
            int64_t A_pts[6][3], B_pts[6][3];
            int64_t J[36];
            int i, ex_sgn = 0, g_sgn = 0, g_esc = 0;
            int lu_sgn = 0, lu_sing = 0, svd_sing = 0;
            for (i = 0; i < 6; ++i) {
                if (sscanf(p, " %" SCNd64 " %" SCNd64 " %" SCNd64 "%n",
                           &A_pts[i][0], &A_pts[i][1], &A_pts[i][2], &nread) != 3) {
                    fprintf(stderr, "Malformed F2 A_pts at id %d\n", id);
                    fclose(fin);
                    fclose(fout);
                    return 1;
                }
                p += nread;
            }
            for (i = 0; i < 6; ++i) {
                if (sscanf(p, " %" SCNd64 " %" SCNd64 " %" SCNd64 "%n",
                           &B_pts[i][0], &B_pts[i][1], &B_pts[i][2], &nread) != 3) {
                    fprintf(stderr, "Malformed F2 B_pts at id %d\n", id);
                    fclose(fin);
                    fclose(fout);
                    return 1;
                }
                p += nread;
            }
            if (build_sg_plucker_matrix(&A_pts[0][0], &B_pts[0][0], J) != 0) {
                fprintf(stderr, "Plucker matrix overflow on F2 id %d\n", id);
                fclose(fin);
                fclose(fout);
                return 1;
            }
            if (exact_bareiss_det_sign(6, J, &ex_sgn) != 0) {
                fprintf(stderr, "Exact Bareiss failed on F2 id %d\n", id);
                fclose(fin);
                fclose(fout);
                return 1;
            }
            if (guard_det_sign(6, J, &g_sgn, &g_esc) != 0) {
                fprintf(stderr, "Guard failed on F2 id %d\n", id);
                fclose(fin);
                fclose(fout);
                return 1;
            }
            raw_b64_lu(6, J, &lu_sgn, &lu_sing);
            raw_b64_svd_singular(6, J, &svd_sing);
            fprintf(fout, "F2\t%d\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%d\n",
                    id, is_cliff, sub, ex_sgn, g_sgn, g_esc,
                    lu_sing ? 0 : 1, svd_sing ? 0 : 1, lu_sgn);
        } else if (strcmp(fam, "F3") == 0) {
            int n = 0, d = 0, i;
            int64_t P[EXACT_MAX_DIM * 3];
            int64_t Omega[EXACT_MAX_DIM * EXACT_MAX_DIM];
            int ex_cls = 0, pos = 0, neg = 0, zero = 0;
            int g_cls = 0, g_esc = 0;
            int eig_cls = 0, chol_cls = 0;
            if (sscanf(p, " %d %d%n", &n, &d, &nread) != 2 || n > EXACT_MAX_DIM || (d != 2 && d != 3)) {
                fprintf(stderr, "Malformed F3 header at id %d\n", id);
                fclose(fin);
                fclose(fout);
                return 1;
            }
            p += nread;
            for (i = 0; i < n * d; ++i) {
                if (sscanf(p, " %" SCNd64 "%n", &P[i], &nread) != 1) {
                    fprintf(stderr, "Malformed F3 P at id %d\n", id);
                    fclose(fin);
                    fclose(fout);
                    return 1;
                }
                p += nread;
            }
            for (i = 0; i < n * n; ++i) {
                if (sscanf(p, " %" SCNd64 "%n", &Omega[i], &nread) != 1) {
                    fprintf(stderr, "Malformed F3 Omega at id %d\n", id);
                    fclose(fin);
                    fclose(fout);
                    return 1;
                }
                p += nread;
            }
            if (exact_classify_connelly_stress(n, d, P, Omega, &ex_cls, &pos, &neg, &zero) != 0) {
                fprintf(stderr, "Exact Connelly oracle failed on F3 id %d\n", id);
                fclose(fin);
                fclose(fout);
                return 1;
            }
            if (guard_connelly_psd(n, d, P, Omega, 1, &g_cls, &g_esc) != 0) {
                fprintf(stderr, "Guard failed on F3 id %d\n", id);
                fclose(fin);
                fclose(fout);
                return 1;
            }
            raw_b64_connelly_eigvalsh(n, d, Omega, &eig_cls);
            raw_b64_connelly_cholesky(n, d, Omega, &chol_cls);
            /* raw_a: eigvalsh class, raw_b: cholesky class, raw_sgn: pos*100+neg*10+zero */
            fprintf(fout, "F3\t%d\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%d\n",
                    id, is_cliff, sub, ex_cls, g_cls, g_esc,
                    eig_cls, chol_cls, pos * 100 + neg * 10 + zero);
        } else {
            fprintf(stderr, "Unknown family %s\n", fam);
            fclose(fin);
            fclose(fout);
            return 1;
        }
        count++;
    }

    fclose(fin);
    fclose(fout);
    return 0;
}

/* ---------------- 100,000-Framework Throughput Benchmark ---------------- */

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int64_t rand_range(uint64_t *st, int64_t lo, int64_t hi) {
    uint64_t span = (uint64_t)(hi - lo + 1);
    return lo + (int64_t)(splitmix64(st) % span);
}

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static int run_throughput(int total_n) {
    int n1 = total_n / 3 + (total_n % 3);
    int n2 = total_n / 3;
    int n3 = total_n / 3;
    int64_t *f1_mats = (int64_t *)malloc((size_t)n1 * 81U * sizeof(int64_t));
    int64_t *f2_mats = (int64_t *)malloc((size_t)n2 * 36U * sizeof(int64_t));
    int64_t *f3_pts = (int64_t *)malloc((size_t)n3 * 12U * sizeof(int64_t));
    int64_t *f3_oms = (int64_t *)malloc((size_t)n3 * 36U * sizeof(int64_t));
    uint64_t rng = 0x202612140001ULL;
    int i, r;
    const int ROUNDS = 7;
    double t_raw_lu1[7], t_raw_svd1[7], t_grd1[7];
    double t_raw_lu2[7], t_raw_svd2[7], t_grd2[7];
    double t_raw_chol3[7], t_raw_eig3[7], t_grd3[7], t_grd3_eq[7];
    double t_raw_all[7], t_raw_spec_all[7], t_grd_all[7];
    int64_t esc1 = 0, esc2 = 0, esc3 = 0;
    volatile int64_t sink = 0;

    if (!f1_mats || !f2_mats || !f3_pts || !f3_oms) {
        fprintf(stderr, "Allocation failed\n");
        free(f1_mats); free(f2_mats); free(f3_pts); free(f3_oms);
        return 1;
    }

    /* Generate n1 generic non-degenerate K33 frameworks (unconditioned on guard). */
    for (i = 0; i < n1; ++i) {
        int64_t pts[6][2];
        int64_t *M = &f1_mats[(size_t)i * 81U];
        for (;;) {
            int k, sgn = 0;
            pts[0][0] = 0; pts[0][1] = 0;
            pts[1][0] = rand_range(&rng, 10, 40); pts[1][1] = rand_range(&rng, -20, 20);
            for (k = 2; k < 6; ++k) {
                pts[k][0] = rand_range(&rng, -40, 40);
                pts[k][1] = rand_range(&rng, -40, 40);
            }
            build_k33_pinned_matrix(&pts[0][0], M);
            if (exact_bareiss_det_sign(9, M, &sgn) == 0 && sgn != 0) {
                break;
            }
        }
    }

    /* Generate n2 generic non-degenerate Stewart-Gough 6x6 platforms (unconditioned on guard). */
    for (i = 0; i < n2; ++i) {
        int64_t A[6][3], B[6][3];
        int64_t *J = &f2_mats[(size_t)i * 36U];
        for (;;) {
            int k, sgn = 0;
            for (k = 0; k < 6; ++k) {
                A[k][0] = rand_range(&rng, -25, 25);
                A[k][1] = rand_range(&rng, -25, 25);
                A[k][2] = rand_range(&rng, -5, 5);
                B[k][0] = rand_range(&rng, -25, 25);
                B[k][1] = rand_range(&rng, -25, 25);
                B[k][2] = rand_range(&rng, 10, 35);
            }
            if (build_sg_plucker_matrix(&A[0][0], &B[0][0], J) == 0
                && exact_bareiss_det_sign(6, J, &sgn) == 0 && sgn != 0) {
                break;
            }
        }
    }

    /* Generate n3 well-conditioned 2D (n=6, d=2, m=3) Connelly stress matrices. */
    for (i = 0; i < n3; ++i) {
        int64_t *P = &f3_pts[(size_t)i * 12U];
        int64_t *Om = &f3_oms[(size_t)i * 36U];
        int64_t C[3][3];
        int64_t S[3][3];
        int64_t d0 = rand_range(&rng, 15, 45);
        int64_t d1 = rand_range(&rng, 15, 45);
        int64_t d2 = (i & 1) ? rand_range(&rng, 15, 45) : -rand_range(&rng, 15, 45);
        int64_t l10 = rand_range(&rng, -2, 2);
        int64_t l20 = rand_range(&rng, -2, 2);
        int64_t l21 = rand_range(&rng, -2, 2);
        int a, b, k;

        /* Unimodular reference simplex (0,0), (1,0), (0,1). */
        P[0] = 0; P[1] = 0;
        P[2] = 1; P[3] = 0;
        P[4] = 0; P[5] = 1;
        for (k = 0; k < 3; ++k) {
            int64_t px = rand_range(&rng, -4, 4);
            int64_t py = rand_range(&rng, -4, 4);
            P[(3 + k) * 2 + 0] = px;
            P[(3 + k) * 2 + 1] = py;
            C[k][0] = 1 - px - py;
            C[k][1] = px;
            C[k][2] = py;
        }
        /* S = L * diag(d0, d1, d2) * L^T */
        {
            int64_t Lmat[3][3] = {
                {1, 0, 0},
                {l10, 1, 0},
                {l20, l21, 1}
            };
            int64_t Dvec[3] = {d0, d1, d2};
            for (a = 0; a < 3; ++a) {
                for (b = 0; b < 3; ++b) {
                    int64_t s = 0;
                    for (k = 0; k < 3; ++k) {
                        s += Lmat[a][k] * Dvec[k] * Lmat[b][k];
                    }
                    S[a][b] = s;
                }
            }
        }
        /* Omega = [-C^T; I] * S * [-C, I] */
        for (a = 0; a < 6; ++a) {
            for (b = 0; b < 6; ++b) {
                int64_t sum = 0;
                for (k = 0; k < 3; ++k) {
                    int64_t va = (a < 3) ? -C[k][a] : ((a - 3 == k) ? 1 : 0);
                    int j2;
                    for (j2 = 0; j2 < 3; ++j2) {
                        int64_t vb = (b < 3) ? -C[j2][b] : ((b - 3 == j2) ? 1 : 0);
                        sum += va * S[k][j2] * vb;
                    }
                }
                Om[a * 6 + b] = sum;
            }
        }
    }

    for (r = 0; r < ROUNDS; ++r) {
        double t0, t1;
        int64_t acc = 0;

        t0 = now_ns();
        for (i = 0; i < n1; ++i) {
            int sgn = 0, sing = 0;
            raw_b64_lu(9, &f1_mats[(size_t)i * 81U], &sgn, &sing);
            acc += sgn + sing;
        }
        t1 = now_ns();
        t_raw_lu1[r] = (t1 - t0) / (double)n1;

        t0 = now_ns();
        for (i = 0; i < n1; ++i) {
            int sing = 0;
            raw_b64_svd_singular(9, &f1_mats[(size_t)i * 81U], &sing);
            acc += sing;
        }
        t1 = now_ns();
        t_raw_svd1[r] = (t1 - t0) / (double)n1;

        t0 = now_ns();
        esc1 = 0;
        for (i = 0; i < n1; ++i) {
            int sgn = 0, esc = 0;
            guard_det_sign(9, &f1_mats[(size_t)i * 81U], &sgn, &esc);
            acc += sgn;
            esc1 += esc;
        }
        t1 = now_ns();
        t_grd1[r] = (t1 - t0) / (double)n1;

        t0 = now_ns();
        for (i = 0; i < n2; ++i) {
            int sgn = 0, sing = 0;
            raw_b64_lu(6, &f2_mats[(size_t)i * 36U], &sgn, &sing);
            acc += sgn + sing;
        }
        t1 = now_ns();
        t_raw_lu2[r] = (t1 - t0) / (double)n2;

        t0 = now_ns();
        for (i = 0; i < n2; ++i) {
            int sing = 0;
            raw_b64_svd_singular(6, &f2_mats[(size_t)i * 36U], &sing);
            acc += sing;
        }
        t1 = now_ns();
        t_raw_svd2[r] = (t1 - t0) / (double)n2;

        t0 = now_ns();
        esc2 = 0;
        for (i = 0; i < n2; ++i) {
            int sgn = 0, esc = 0;
            guard_det_sign(6, &f2_mats[(size_t)i * 36U], &sgn, &esc);
            acc += sgn;
            esc2 += esc;
        }
        t1 = now_ns();
        t_grd2[r] = (t1 - t0) / (double)n2;

        t0 = now_ns();
        for (i = 0; i < n3; ++i) {
            int cls = 0;
            raw_b64_connelly_cholesky(6, 2, &f3_oms[(size_t)i * 36U], &cls);
            acc += cls;
        }
        t1 = now_ns();
        t_raw_chol3[r] = (t1 - t0) / (double)n3;

        t0 = now_ns();
        for (i = 0; i < n3; ++i) {
            int cls = 0;
            raw_b64_connelly_eigvalsh(6, 2, &f3_oms[(size_t)i * 36U], &cls);
            acc += cls;
        }
        t1 = now_ns();
        t_raw_eig3[r] = (t1 - t0) / (double)n3;

        t0 = now_ns();
        esc3 = 0;
        for (i = 0; i < n3; ++i) {
            int cls = 0, esc = 0;
            guard_connelly_psd(6, 2, &f3_pts[(size_t)i * 12U], &f3_oms[(size_t)i * 36U], 0, &cls, &esc);
            acc += cls;
            esc3 += esc;
        }
        t1 = now_ns();
        t_grd3[r] = (t1 - t0) / (double)n3;

        t0 = now_ns();
        for (i = 0; i < n3; ++i) {
            int cls = 0, esc = 0;
            guard_connelly_psd(6, 2, &f3_pts[(size_t)i * 12U], &f3_oms[(size_t)i * 36U], 1, &cls, &esc);
            acc += cls;
        }
        t1 = now_ns();
        t_grd3_eq[r] = (t1 - t0) / (double)n3;

        t_raw_all[r] = (t_raw_lu1[r] * n1 + t_raw_lu2[r] * n2 + t_raw_chol3[r] * n3) / (double)total_n;
        t_raw_spec_all[r] = (t_raw_svd1[r] * n1 + t_raw_svd2[r] * n2 + t_raw_eig3[r] * n3) / (double)total_n;
        t_grd_all[r] = (t_grd1[r] * n1 + t_grd2[r] * n2 + t_grd3[r] * n3) / (double)total_n;
        sink ^= acc;
    }

    qsort(t_raw_lu1, ROUNDS, sizeof(double), cmp_double);
    qsort(t_raw_svd1, ROUNDS, sizeof(double), cmp_double);
    qsort(t_grd1, ROUNDS, sizeof(double), cmp_double);
    qsort(t_raw_lu2, ROUNDS, sizeof(double), cmp_double);
    qsort(t_raw_svd2, ROUNDS, sizeof(double), cmp_double);
    qsort(t_grd2, ROUNDS, sizeof(double), cmp_double);
    qsort(t_raw_chol3, ROUNDS, sizeof(double), cmp_double);
    qsort(t_raw_eig3, ROUNDS, sizeof(double), cmp_double);
    qsort(t_grd3, ROUNDS, sizeof(double), cmp_double);
    qsort(t_grd3_eq, ROUNDS, sizeof(double), cmp_double);
    qsort(t_raw_all, ROUNDS, sizeof(double), cmp_double);
    qsort(t_raw_spec_all, ROUNDS, sizeof(double), cmp_double);
    qsort(t_grd_all, ROUNDS, sizeof(double), cmp_double);

    {
        int mid = ROUNDS / 2;
        double ov1 = 100.0 * (t_grd1[mid] - t_raw_lu1[mid]) / t_raw_lu1[mid];
        double ov2 = 100.0 * (t_grd2[mid] - t_raw_lu2[mid]) / t_raw_lu2[mid];
        double ov3_chol = 100.0 * (t_grd3[mid] - t_raw_chol3[mid]) / t_raw_chol3[mid];
        double sp1_svd = t_raw_svd1[mid] / t_grd1[mid];
        double sp2_svd = t_raw_svd2[mid] / t_grd2[mid];
        double sp3_eig = t_raw_eig3[mid] / t_grd3[mid];
        double ov_all = 100.0 * (t_grd_all[mid] - t_raw_all[mid]) / t_raw_all[mid];
        double sp_spec_all = t_raw_spec_all[mid] / t_grd_all[mid];
        int64_t esc_tot = esc1 + esc2 + esc3;

        printf("{\n");
        printf("  \"total_frameworks\": %d,\n", total_n);
        printf("  \"counts\": {\"f1_k33\": %d, \"f2_stewart_gough\": %d, \"f3_connelly\": %d},\n", n1, n2, n3);
        printf("  \"escalations\": {\"f1\": %" PRId64 ", \"f2\": %" PRId64 ", \"f3\": %" PRId64 ", \"total\": %" PRId64 ", \"rate_pct\": %.4f},\n",
               esc1, esc2, esc3, esc_tot, 100.0 * (double)esc_tot / (double)total_n);
        printf("  \"median_ns\": {\n");
        printf("    \"f1_raw_lu_ns\": %.2f, \"f1_raw_svd_ns\": %.2f, \"f1_guard_ns\": %.2f, \"f1_overhead_vs_lu_pct\": %.2f, \"f1_speedup_vs_svd_x\": %.2f,\n",
               t_raw_lu1[mid], t_raw_svd1[mid], t_grd1[mid], ov1, sp1_svd);
        printf("    \"f2_raw_lu_ns\": %.2f, \"f2_raw_svd_ns\": %.2f, \"f2_guard_ns\": %.2f, \"f2_overhead_vs_lu_pct\": %.2f, \"f2_speedup_vs_svd_x\": %.2f,\n",
               t_raw_lu2[mid], t_raw_svd2[mid], t_grd2[mid], ov2, sp2_svd);
        printf("    \"f3_raw_cholesky_ns\": %.2f, \"f3_raw_eigvalsh_ns\": %.2f, \"f3_guard_ns\": %.2f, \"f3_guard_with_eq_ns\": %.2f, \"f3_overhead_vs_chol_pct\": %.2f, \"f3_speedup_vs_eigvalsh_x\": %.2f,\n",
               t_raw_chol3[mid], t_raw_eig3[mid], t_grd3[mid], t_grd3_eq[mid], ov3_chol, sp3_eig);
        printf("    \"combined_raw_lu_chol_ns\": %.2f, \"combined_raw_svd_eig_ns\": %.2f, \"combined_guard_ns\": %.2f, \"combined_overhead_vs_lu_chol_pct\": %.2f, \"combined_speedup_vs_svd_eig_x\": %.2f\n",
               t_raw_all[mid], t_raw_spec_all[mid], t_grd_all[mid], ov_all, sp_spec_all);
        printf("  },\n");
        printf("  \"checksum\": %" PRId64 "\n", (int64_t)sink);
        printf("}\n");
    }

    free(f1_mats);
    free(f2_mats);
    free(f3_pts);
    free(f3_oms);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 5 && strcmp(argv[1], "--suite") == 0 && strcmp(argv[3], "--out") == 0) {
        return run_suite(argv[2], argv[4]);
    }
    if (argc == 3 && strcmp(argv[1], "--bench-throughput") == 0) {
        int n = atoi(argv[2]);
        if (n < 300) {
            fprintf(stderr, "Benchmark N must be >= 300\n");
            return 1;
        }
        return run_throughput(n);
    }
    fprintf(stderr, "Usage:\n  %s --suite <in.tsv> --out <out.tsv>\n  %s --bench-throughput <N>\n",
            argv[0], argv[0]);
    return 2;
}
