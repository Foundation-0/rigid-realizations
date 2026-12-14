#ifndef WILKINSON_EXACT_RIGIDITY_ORACLE_H
#define WILKINSON_EXACT_RIGIDITY_ORACLE_H

#include <stdint.h>

/*
 * Zero-float, zero-heap ISO C11 exact rigidity and stress-matrix oracle.
 * Return code 0 indicates success; non-zero indicates invalid input,
 * symmetry/equilibrium failure, or exact arithmetic overflow (fail-closed).
 */

#define EXACT_MAX_DIM 12

/* Exact Bareiss determinant sign: *out_sign in {-1, 0, +1}. */
int exact_bareiss_det_sign(int n, const int64_t *A, int *out_sign);

/* Exact Sylvester inertia (pos, neg, zero) of any symmetric integer matrix. */
int exact_sylvester_inertia(
    int n,
    const int64_t *A,
    int *out_pos,
    int *out_neg,
    int *out_zero
);

/* Exact verification that Omega is symmetric and satisfies Omega*1 = 0, Omega*P = 0. */
int exact_verify_connelly_equilibrium(
    int n,
    int d,
    const int64_t *P,
    const int64_t *Omega
);

/*
 * Classify Connelly stress matrix spectral status after verifying equilibrium:
 *   *out_class = +1: maximal-rank PSD (neg == 0 && zero == d + 1 && pos == n - d - 1)
 *   *out_class =  0: rank-deficient PSD (neg == 0 && zero > d + 1)
 *   *out_class = -1: indefinite / not PSD (neg >= 1)
 */
int exact_classify_connelly_stress(
    int n,
    int d,
    const int64_t *P,
    const int64_t *Omega,
    int *out_class,
    int *out_pos,
    int *out_neg,
    int *out_zero
);

#endif /* WILKINSON_EXACT_RIGIDITY_ORACLE_H */
