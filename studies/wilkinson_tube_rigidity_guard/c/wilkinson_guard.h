#ifndef WILKINSON_GUARD_H
#define WILKINSON_GUARD_H

#include <stdint.h>

/*
 * Two-Tier Adaptive Wilkinson-Tube Guard for geometric rigidity determinants
 * and Connelly equilibrium stress matrices.
 *
 * Tier 0: Fast IEEE-754 binary64 rigorous filter:
 *   - Nonsingularity & det sign: Doolittle LU + O(n^2) Higham-Neumann bound.
 *   - Connelly stress PSD: exact negative-diagonal + Rump shifted Cholesky +
 *     certified Rayleigh negative witness on the reduced submatrix.
 * Tier 1: Zero-float, zero-heap multi-word exact Bareiss / Sylvester engine
 *   invoked ONLY when Tier 0 cannot prove the instance clear of the tube.
 */

/* Exact det sign in {-1, 0, +1}; *out_escalated is 1 iff Tier 1 ran. */
int guard_det_sign(int n, const int64_t *A, int *out_sign, int *out_escalated);

/*
 * Exact Connelly stress classification in {-1, 0, +1}:
 *   +1: maximal-rank PSD (neg == 0, zero == d + 1, pos == n - d - 1)
 *    0: rank-deficient PSD (neg == 0, zero > d + 1)
 *   -1: indefinite / not PSD (neg >= 1)
 * If verify_eq != 0, exact equilibrium Omega*1 = 0 and Omega*P = 0 is verified first.
 */
int guard_connelly_psd(
    int n,
    int d,
    const int64_t *P,
    const int64_t *Omega,
    int verify_eq,
    int *out_class,
    int *out_escalated
);

#endif /* WILKINSON_GUARD_H */
