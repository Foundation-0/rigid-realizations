"""Deterministic N=4,000 rigidity & Connelly stress cliff generator and 5-way verifier.

Generates 4,000 bit-exact IEEE-754 binary64 integer frameworks (3,000 planted
Wilkinson-tube cliffs + 1,000 matched well-conditioned controls):
  - Family 1 (1,334): 2D bipartite K_{3,3} White-Whiteley conic singularities
      (1,000 cliffs: parabola, circle/ellipse, unimodular hyperbola + 334 controls)
  - Family 2 (1,333): 3D Stewart-Gough parallel-robot Plucker-line singularities
      (1,000 cliffs: centered Hunt 3-3, centered Merlet 6-6, world-offset + 333 controls)
  - Family 3 (1,333): 2D & 3D Connelly equilibrium stress-matrix PSD cliffs
      (1,000 cliffs: indefinite, rank-deficient PSD, marginal max-rank PSD + 333 controls)

Verifies:
  1. Zero input conversion error (every matrix entry satisfies |v| <= 2^53).
  2. 100% 0-shared-code parity between pure-Python Fraction oracle and ISO C11
     exact Bareiss / Sylvester oracle across strict (-ffp-contract=off), FMA
     (-mfma -ffp-contract=fast), and ASan/UBSan builds.
  3. 0/4,000 errors for the Two-Tier Adaptive Wilkinson-Tube Guard, plus exact
     two-sided McNemar binomial & Fisher Holm-Bonferroni adjusted p-values.
  4. 100,000-framework C11 -O2 throughput and escalation rate benchmark.

Zero external packages, zero bare `assert` statements.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import platform
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
STUDY_DIR = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from exact_oracle import (  # noqa: E402
    BINARY64_EXACT_INT_LIMIT,
    build_k33_pinned_matrix,
    build_sg_plucker_matrix,
    check_bit_exact_binary64,
    classify_connelly_exact,
    verify_k33_exact,
    verify_sg_exact,
)

# ---------------- Exact Statistical Tests (Pure Stdlib) ----------------


def exact_two_sided_binomial_p(k: int, n: int) -> float:
    """Exact two-sided binomial p-value for H0: p = 0.5 (exact McNemar test)."""
    if n <= 0:
        return 1.0
    m = min(k, n - k)
    if 2 * m == n:
        return 1.0
    # Compute exact tail sum in log/integer space cleanly without overflow.
    tail = sum(math.comb(n, i) for i in range(m + 1))
    # p = 2 * tail / 2^n = tail / 2^(n-1)
    log2_p = math.log2(tail) - (n - 1)
    if log2_p >= 0.0:
        return 1.0
    if log2_p < -1070.0:
        return 0.0
    return min(1.0, 2.0 ** log2_p)


def exact_mcnemar_log10_p(k: int, n: int) -> str:
    """Exact formatted p-value string (handles tiny p < 1e-300 accurately)."""
    if n <= 0:
        return "1.000e+00"
    m = min(k, n - k)
    if 2 * m == n:
        return "1.000e+00"
    tail = sum(math.comb(n, i) for i in range(m + 1))
    log10_p = (math.log2(tail) - (n - 1)) * math.log10(2.0)
    if log10_p >= 0.0:
        return "1.000e+00"
    exp = math.floor(log10_p)
    mant = 10.0 ** (log10_p - exp)
    return f"{mant:.3f}e{exp:+d}"


def holm_adjust_log10(items: list[tuple[str, float]]) -> dict[str, str]:
    """Step-down Holm-Bonferroni adjustment in log10 space for exact tiny p-values."""
    m = len(items)
    ordered = sorted(items, key=lambda kv: kv[1])
    running_max = -1e18
    out: dict[str, str] = {}
    for rank, (key, log10_p) in enumerate(ordered):
        mult = m - rank
        adj = min(0.0, log10_p + math.log10(mult))
        if adj > running_max:
            running_max = adj
        val = min(0.0, running_max)
        if val >= 0.0:
            out[key] = "1.000e+00"
        else:
            exp = math.floor(val)
            mant = 10.0 ** (val - exp)
            out[key] = f"{mant:.3f}e{exp:+d}"
    return out


def mcnemar_log10_val(k: int, n: int) -> float:
    if n <= 0:
        return 0.0
    m = min(k, n - k)
    if 2 * m == n:
        return 0.0
    tail = sum(math.comb(n, i) for i in range(m + 1))
    return min(0.0, (math.log2(tail) - (n - 1)) * math.log10(2.0))


# ---------------- Family 1: K_{3,3} Conic Generators ----------------


def _gaussian_circle_points(primes: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """All exact integer lattice points on x^2 + y^2 = prod(a^2 + b^2)."""
    pts = [(1, 0)]
    for a, b in primes:
        nxt: list[tuple[int, int]] = []
        for x, y in pts:
            nxt.append((x * a - y * b, x * b + y * a))
            nxt.append((x * a + y * b, -x * b + y * a))
        pts = nxt
    seen: set[tuple[int, int]] = set()
    uniq: list[tuple[int, int]] = []
    for x, y in pts:
        for sx, sy in ((x, y), (-x, y), (x, -y), (-x, -y)):
            if (sx, sy) not in seen:
                seen.add((sx, sy))
                uniq.append((sx, sy))
    return uniq


CIRCLE_BANKS: list[list[tuple[int, int]]] = [
    _gaussian_circle_points([(2, 1), (3, 2), (4, 1), (5, 2), (6, 1)]),
    _gaussian_circle_points([(2, 1), (3, 2), (4, 1), (5, 4), (7, 2)]),
    _gaussian_circle_points([(3, 2), (4, 1), (5, 2), (6, 1), (6, 5)]),
]


def _matrix_entries_fit_b64(mat: list[list[int]]) -> bool:
    for row in mat:
        for v in row:
            if v < -BINARY64_EXACT_INT_LIMIT or v > BINARY64_EXACT_INT_LIMIT:
                return False
    return True


def generate_f1_cases(rng: random.Random) -> list[dict[str, Any]]:
    cases: list[dict[str, Any]] = []
    cid = 0

    # 1a: Parabola conic cliffs (334: 167 exact on-conic, 167 tiny off-conic)
    for idx in range(334):
        on_conic = (idx % 2 == 0)
        while True:
            cs = rng.sample(range(-18, 19), 6)
            if cs[1] == cs[0]:
                continue
            a = rng.choice([1, 2, -1, -2])
            slope = rng.randint(10**7, 4 * 10**8) * rng.choice([-1, 1])
            q = rng.randint(-3, 3)
            pts: list[tuple[int, int]] = []
            for c in cs:
                x0 = c
                y0 = slope * c + a * c * c
                # Unimodular shear mixes x and y while preserving exact conic membership
                pts.append((x0 + q * y0, y0))
            if pts[1][0] == pts[0][0]:
                continue
            if not on_conic:
                delta = rng.choice([-2, -1, 1, 2])
                pts[5] = (pts[5][0], pts[5][1] + delta)
            if not _matrix_entries_fit_b64(build_k33_pinned_matrix(pts)):
                continue
            sgn = verify_k33_exact(pts)
            if (on_conic and sgn == 0) or ((not on_conic) and sgn != 0):
                cases.append({
                    "family": "F1", "id": cid, "is_cliff": 1,
                    "subfamily": "parabola_on" if on_conic else "parabola_off",
                    "pts": pts, "exact": sgn,
                })
                cid += 1
                break

    # 1b: Circle/ellipse conic cliffs (333: 167 exact on-conic, 166 off-conic)
    for idx in range(333):
        on_conic = (idx % 2 == 0)
        bank = CIRCLE_BANKS[idx % len(CIRCLE_BANKS)]
        # Sort by angle to pick shallow arcs where curvature is buried in binary64
        bank_sorted = sorted(bank, key=lambda p: math.atan2(p[1], p[0]))
        nb = len(bank_sorted)
        while True:
            start = rng.randint(0, nb - 1)
            raw_pts = [bank_sorted[(start + k) % nb] for k in range(6)]
            rng.shuffle(raw_pts)
            sx = rng.randint(1, 5)
            sy = rng.randint(5 * 10**4, 8 * 10**5)
            q = rng.choice([-2, -1, 1, 2])
            pts = [(sx * x + q * sy * y, sy * y) for (x, y) in raw_pts]
            if pts[1][0] == pts[0][0]:
                continue
            if not on_conic:
                delta = rng.choice([-2, -1, 1, 2])
                pts[5] = (pts[5][0] + delta, pts[5][1])
            if not _matrix_entries_fit_b64(build_k33_pinned_matrix(pts)):
                continue
            sgn = verify_k33_exact(pts)
            if (on_conic and sgn == 0) or ((not on_conic) and sgn != 0):
                cases.append({
                    "family": "F1", "id": cid, "is_cliff": 1,
                    "subfamily": "ellipse_on" if on_conic else "ellipse_off",
                    "pts": pts, "exact": sgn,
                })
                cid += 1
                break

    # 1c: Hyperbola & unimodular-sheared conic cliffs (333: 166 on, 167 off)
    divisors_pool = [
        (720720, [d for d in range(200, 3500) if 720720 % d == 0]),
        (1441440, [d for d in range(300, 4500) if 1441440 % d == 0]),
        (360360, [d for d in range(150, 2500) if 360360 % d == 0]),
    ]
    for idx in range(333):
        on_conic = (idx % 2 == 1)
        K, divs = divisors_pool[idx % len(divisors_pool)]
        while True:
            chosen = rng.sample(divs, 6)
            raw = [(d, K // d) for d in chosen]
            m_sh = rng.randint(10**5, 2 * 10**6) * rng.choice([-1, 1])
            r_sh = rng.choice([-2, -1, 1, 2])
            pts = []
            for x, y in raw:
                x1 = x + m_sh * y
                y1 = y + r_sh * x1
                pts.append((x1, y1))
            if pts[1][0] == pts[0][0]:
                continue
            if not on_conic:
                delta = rng.choice([-2, -1, 1, 2])
                pts[5] = (pts[5][0], pts[5][1] + delta)
            if not _matrix_entries_fit_b64(build_k33_pinned_matrix(pts)):
                continue
            sgn = verify_k33_exact(pts)
            if (on_conic and sgn == 0) or ((not on_conic) and sgn != 0):
                cases.append({
                    "family": "F1", "id": cid, "is_cliff": 1,
                    "subfamily": "hyperbola_on" if on_conic else "hyperbola_off",
                    "pts": pts, "exact": sgn,
                })
                cid += 1
                break

    # 1d: Matched well-conditioned controls (334, generic off-conic)
    for _ in range(334):
        while True:
            pts = [(0, 0), (rng.randint(10, 40), rng.randint(-20, 20))]
            for _k in range(4):
                pts.append((rng.randint(-40, 40), rng.randint(-40, 40)))
            sgn = verify_k33_exact(pts)
            if sgn != 0:
                cases.append({
                    "family": "F1", "id": cid, "is_cliff": 0,
                    "subfamily": "control",
                    "pts": pts, "exact": sgn,
                })
                cid += 1
                break

    return cases


# ---------------- Family 2: Stewart-Gough Platform Generators ----------------


def generate_f2_cases(rng: random.Random) -> list[dict[str, Any]]:
    cases: list[dict[str, Any]] = []
    cid = 0

    # 2a: Centroid-centered Hunt 3-3 median-dual octahedral singularities (334)
    for idx in range(334):
        is_sing = (idx % 2 == 0)
        while True:
            # Base triangle with U0 + U1 + U2 = 0 (exact even coordinates)
            # Slender or shallow centered aspect ratio pushing into binary64 tube
            aspect = idx % 2
            if aspect == 0:
                # Wide centered base, small height (flat hexapod near Hunt yaw)
                scale = rng.randint(2 * 10**6, 15 * 10**6)
                u0x = 2 * rng.randint(1, 5) * scale
                u0y = 2 * rng.randint(-3, 3) * scale
                u1x = 2 * rng.randint(-5, -1) * scale
                u1y = 2 * rng.randint(1, 5) * scale
                h = rng.randint(1, 4)
            else:
                # Tall slender centered hexapod (large height h, moderate base)
                u0x = 2 * rng.randint(1, 8)
                u0y = 2 * rng.randint(-5, 5)
                u1x = 2 * rng.randint(-8, -1)
                u1y = 2 * rng.randint(1, 8)
                h = rng.randint(5 * 10**7, 3 * 10**8)
            u2x = -(u0x + u1x)
            u2y = -(u0y + u1y)
            # Check non-degenerate base triangle
            if (u1x - u0x) * (u2y - u0y) - (u1y - u0y) * (u2x - u0x) == 0:
                continue
            U = [(u0x, u0y, 0), (u1x, u1y, 0), (u2x, u2y, 0)]
            # Medians m_k = (U_{k+1}+U_{k+2})/2 - U_k = (-3/2)*U_k; scale by 2 -> -3*U_k
            # Wait: to keep coordinates bounded, use m_k = (U_{k+1}+U_{k+2})//2 - U_k (exact int!)
            m0 = ((u1x + u2x) // 2 - u0x, (u1y + u2y) // 2 - u0y)
            m1 = ((u2x + u0x) // 2 - u1x, (u2y + u0y) // 2 - u1y)
            # Center V at (0, 0, h): V0 = (-2*m0 - m1)/3? Better: multiply U by 3!
            # Just place V0 = (0,0,h), V1 = (m0x, m0y, h), V2 = (m0x+m1x, m0y+m1y, h)
            # and shift by centroid (rounded) -> Hunt singularity is translation-invariant!
            v0 = (0, 0)
            v1 = (m0[0], m0[1])
            v2 = (m0[0] + m1[0], m0[1] + m1[1])
            cx = (v0[0] + v1[0] + v2[0]) // 3
            cy = (v0[1] + v1[1] + v2[1]) // 3
            V = [(v0[0] - cx, v0[1] - cy, h),
                 (v1[0] - cx, v1[1] - cy, h),
                 (v2[0] - cx, v2[1] - cy, h)]
            if not is_sing:
                delta = rng.choice([-2, -1, 1, 2])
                V[2] = (V[2][0] + delta, V[2][1], V[2][2])
            A_pts = [U[0], U[0], U[1], U[1], U[2], U[2]]
            B_pts = [V[0], V[1], V[1], V[2], V[2], V[0]]
            J = build_sg_plucker_matrix(A_pts, B_pts)
            if not _matrix_entries_fit_b64(J):
                continue
            sgn = verify_sg_exact(A_pts, B_pts)
            if (is_sing and sgn == 0) or ((not is_sing) and sgn != 0):
                cases.append({
                    "family": "F2", "id": cid, "is_cliff": 1,
                    "subfamily": "hunt33_sing" if is_sing else "hunt33_rigid",
                    "A": A_pts, "B": B_pts, "exact": sgn,
                })
                cid += 1
                break

    # 2b: Centroid-centered Merlet 6-6 linear-complex screw singularities (333)
    for idx in range(333):
        is_sing = (idx % 2 == 0)
        while True:
            # Screw complex: k*(zB - zA) + (xA*yB - yA*xB) = 0 with k = 1,
            # large horizontal scale so zB ~ 10^8 and moment A x B ~ 10^{12..14} < 2^53.
            sc = rng.randint(2 * 10**3, 15 * 10**3)
            A_pts: list[tuple[int, int, int]] = []
            B_pts: list[tuple[int, int, int]] = []
            for _ in range(6):
                xa = rng.randint(-12, 12) * sc + rng.randint(-5, 5)
                ya = rng.randint(-12, 12) * sc + rng.randint(-5, 5)
                za = rng.randint(-20, 20)
                xb = rng.randint(-12, 12) * sc + rng.randint(-5, 5)
                yb = rng.randint(-12, 12) * sc + rng.randint(-5, 5)
                zb = za - (xa * yb - ya * xb)
                A_pts.append((xa, ya, za))
                B_pts.append((xb, yb, zb))
            if not is_sing:
                delta = rng.choice([-2, -1, 1, 2])
                B_pts[5] = (B_pts[5][0], B_pts[5][1], B_pts[5][2] + delta)
            J = build_sg_plucker_matrix(A_pts, B_pts)
            if not _matrix_entries_fit_b64(J):
                continue
            sgn = verify_sg_exact(A_pts, B_pts)
            if (is_sing and sgn == 0) or ((not is_sing) and sgn != 0):
                cases.append({
                    "family": "F2", "id": cid, "is_cliff": 1,
                    "subfamily": "merlet66_sing" if is_sing else "merlet66_rigid",
                    "A": A_pts, "B": B_pts, "exact": sgn,
                })
                cid += 1
                break

    # 2c: World-frame-offset Plucker Jacobian singularities (333)
    for idx in range(333):
        is_sing = (idx % 2 == 1)
        while True:
            # Small local Merlet 6-6 platform shifted by large factory frame T
            A_loc: list[tuple[int, int, int]] = []
            B_loc: list[tuple[int, int, int]] = []
            for _ in range(6):
                xa = rng.randint(-10, 10)
                ya = rng.randint(-10, 10)
                za = rng.randint(-3, 3)
                xb = rng.randint(-10, 10)
                yb = rng.randint(-10, 10)
                zb = za - (xa * yb - ya * xb)
                A_loc.append((xa, ya, za))
                B_loc.append((xb, yb, zb))
            if not is_sing:
                delta = rng.choice([-1, 1])
                B_loc[5] = (B_loc[5][0], B_loc[5][1], B_loc[5][2] + delta)
            Tx = rng.randint(10**11, 2 * 10**12) * rng.choice([-1, 1])
            Ty = rng.randint(10**11, 2 * 10**12) * rng.choice([-1, 1])
            Tz = rng.randint(10**11, 2 * 10**12) * rng.choice([-1, 1])
            A_pts = [(a[0] + Tx, a[1] + Ty, a[2] + Tz) for a in A_loc]
            B_pts = [(b[0] + Tx, b[1] + Ty, b[2] + Tz) for b in B_loc]
            J = build_sg_plucker_matrix(A_pts, B_pts)
            if not _matrix_entries_fit_b64(J):
                continue
            sgn = verify_sg_exact(A_pts, B_pts)
            if (is_sing and sgn == 0) or ((not is_sing) and sgn != 0):
                cases.append({
                    "family": "F2", "id": cid, "is_cliff": 1,
                    "subfamily": "offset_sing" if is_sing else "offset_rigid",
                    "A": A_pts, "B": B_pts, "exact": sgn,
                })
                cid += 1
                break

    # 2d: Matched well-conditioned controls (333)
    for _ in range(333):
        while True:
            A_pts = [(rng.randint(-20, 20), rng.randint(-20, 20), rng.randint(-5, 5)) for _ in range(6)]
            B_pts = [(rng.randint(-20, 20), rng.randint(-20, 20), rng.randint(10, 35)) for _ in range(6)]
            sgn = verify_sg_exact(A_pts, B_pts)
            if sgn != 0:
                cases.append({
                    "family": "F2", "id": cid, "is_cliff": 0,
                    "subfamily": "control",
                    "A": A_pts, "B": B_pts, "exact": sgn,
                })
                cid += 1
                break

    return cases


# ---------------- Family 3: Connelly Stress-Matrix Generators ----------------


def _build_connelly_from_reduced(
    d: int,
    extra_pts: list[tuple[int, ...]],
    S: list[list[int]],
) -> tuple[list[tuple[int, ...]], list[list[int]]]:
    """Exact unimodular-simplex Connelly equilibrium stress matrix Omega(S)."""
    if d == 2:
        simplex: list[tuple[int, ...]] = [(0, 0), (1, 0), (0, 1)]
    else:
        simplex = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    pts = simplex + extra_pts
    m = len(extra_pts)
    n = d + 1 + m
    # Barycentric coordinates C[k] for extra_pts[k] w.r.t. standard simplex
    C: list[list[int]] = []
    for p in extra_pts:
        row = [1 - sum(p)] + list(p)
        C.append(row)
    # V = [-C^T; I_m] of shape n x m
    V: list[list[int]] = []
    for i in range(d + 1):
        V.append([-C[k][i] for k in range(m)])
    for k in range(m):
        V.append([1 if j == k else 0 for j in range(m)])
    # Omega = V * S * V^T
    VS = [[sum(V[i][r] * S[r][c] for r in range(m)) for c in range(m)] for i in range(n)]
    Omega = [[sum(VS[i][c] * V[j][c] for c in range(m)) for j in range(n)] for i in range(n)]
    return pts, Omega


def generate_f3_cases(rng: random.Random) -> list[dict[str, Any]]:
    cases: list[dict[str, Any]] = []
    cid = 0

    # Vertices with small exact barycentric coordinates relative to the standard unimodular simplex
    # so S_{m-1,m-1} can approach 2^53 while keeping every entry of Omega bit-exact (< 2^53).
    unit_bary_2d = [(1, 1), (1, -1), (-1, 1), (0, 2), (2, 0), (-1, 2), (2, -1)]
    unit_bary_3d = [
        (1, 1, 0), (1, 0, 1), (0, 1, 1),
        (1, 1, -1), (1, -1, 1), (-1, 1, 1),
        (2, -1, 0), (-1, 2, 0), (0, 2, -1), (0, -1, 2),
    ]

    # 1,000 cliffs: 334 indefinite (neg=1), 333 rank-deficient PSD (zero=d+2),
    # 333 marginal maximal-rank PSD (zero=d+1, pos=m). Split 50/50 2D & 3D.
    targets = ([-1] * 334) + ([0] * 333) + ([1] * 333)
    for idx, target_cls in enumerate(targets):
        d = 2 if (idx % 2 == 0) else 3
        m = 3 if ((idx // 2) % 2 == 0) else 4
        pool = unit_bary_2d if d == 2 else unit_bary_3d
        while True:
            extra_pts = [rng.choice(pool) for _ in range(m)]
            # Construct S = L * diag(D) * L^T with condition number ~10^{15..16}
            # while keeping all entries of Omega strictly < 2^53 (100% bit-exact in binary64).
            L = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
            for i in range(1, m - 1):
                for j in range(i):
                    L[i][j] = rng.choice([-1, 0, 1])
            # Strong coupling on last row so Cholesky / eigvalsh cancellation occurs at ulp ~ 1.0
            L[m - 1][0] = rng.choice([-3, -2, 2, 3])
            for j in range(1, m - 1):
                L[m - 1][j] = rng.choice([-2, -1, 1, 2])
            D = [rng.randint(2 * 10**14, 9 * 10**14)]
            for _ in range(m - 2):
                D.append(rng.randint(10**11, 8 * 10**13))
            if target_cls == -1:
                delta = -1
            elif target_cls == 0:
                delta = 0
            else:
                delta = 1
            D.append(delta)
            S = [
                [sum(L[i][k] * D[k] * L[j][k] for k in range(m)) for j in range(m)]
                for i in range(m)
            ]
            pts, Omega = _build_connelly_from_reduced(d, extra_pts, S)
            if not _matrix_entries_fit_b64(Omega):
                continue
            cls, inertia = classify_connelly_exact(pts, Omega)
            if cls == target_cls:
                sub = (
                    f"d{d}_indef" if target_cls == -1
                    else (f"d{d}_rankdef" if target_cls == 0 else f"d{d}_marginal_psd")
                )
                cases.append({
                    "family": "F3", "id": cid, "is_cliff": 1,
                    "subfamily": sub, "n": len(pts), "d": d,
                    "pts": pts, "omega": Omega, "exact": cls, "inertia": inertia,
                })
                cid += 1
                break

    # 333 matched well-conditioned controls (half clearly maximal-rank PSD, half clearly indefinite)
    for idx in range(333):
        d = 2 if (idx % 2 == 0) else 3
        m = 3 if ((idx // 2) % 2 == 0) else 4
        target_cls = 1 if (idx % 2 == 0) else -1
        while True:
            extra_pts = [tuple(rng.randint(-2, 2) for _ in range(d)) for _ in range(m)]
            L = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
            for i in range(1, m):
                for j in range(i):
                    L[i][j] = rng.randint(-1, 1)
            D = [rng.randint(20, 60) for _ in range(m - 1)]
            D.append(rng.randint(20, 60) if target_cls == 1 else -rng.randint(20, 60))
            S = [
                [sum(L[i][k] * D[k] * L[j][k] for k in range(m)) for j in range(m)]
                for i in range(m)
            ]
            pts, Omega = _build_connelly_from_reduced(d, extra_pts, S)
            if not _matrix_entries_fit_b64(Omega):
                continue
            cls, inertia = classify_connelly_exact(pts, Omega)
            if cls == target_cls:
                cases.append({
                    "family": "F3", "id": cid, "is_cliff": 0,
                    "subfamily": f"d{d}_control_{'psd' if target_cls == 1 else 'indef'}",
                    "n": len(pts), "d": d,
                    "pts": pts, "omega": Omega, "exact": cls, "inertia": inertia,
                })
                cid += 1
                break

    return cases


# ---------------- Serialization, Compilation & 5-Way Parity ----------------


def write_suite_tsv(cases: list[dict[str, Any]], path: Path) -> tuple[str, int]:
    """Write deterministic TSV and return (sha256_hex, total_matrix_entries_verified)."""
    h = hashlib.sha256()
    total_entries = 0
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        for c in cases:
            if c["family"] == "F1":
                coords = " ".join(f"{x} {y}" for (x, y) in c["pts"])
                line = f"F1 {c['id']} {c['is_cliff']} {c['subfamily']} {coords}\n"
                total_entries += 81
            elif c["family"] == "F2":
                a_str = " ".join(f"{x} {y} {z}" for (x, y, z) in c["A"])
                b_str = " ".join(f"{x} {y} {z}" for (x, y, z) in c["B"])
                line = f"F2 {c['id']} {c['is_cliff']} {c['subfamily']} {a_str} {b_str}\n"
                total_entries += 36
            else:
                p_str = " ".join(str(v) for pt in c["pts"] for v in pt)
                o_str = " ".join(str(v) for row in c["omega"] for v in row)
                line = f"F3 {c['id']} {c['is_cliff']} {c['subfamily']} {c['n']} {c['d']} {p_str} {o_str}\n"
                total_entries += c["n"] * c["n"]
            fh.write(line)
            h.update(line.encode("utf-8"))
    return h.hexdigest(), total_entries


def cpu_has_fma() -> bool:
    try:
        text = Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="ignore")
        for line in text.splitlines():
            if line.lower().startswith("flags"):
                return " fma " in f" {line.split(':', 1)[1]} "
    except OSError:
        pass
    return False


def compile_c11_binaries(build_dir: Path) -> dict[str, Path]:
    cc = shutil.which("gcc") or shutil.which("cc")
    if cc is None:
        raise RuntimeError("No C11 compiler (gcc/cc) found in PATH")
    c_dir = STUDY_DIR / "c"
    srcs = [
        str(c_dir / "exact_rigidity_oracle.c"),
        str(c_dir / "wilkinson_guard.c"),
        str(c_dir / "benchmark_rigidity.c"),
    ]
    common = [cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wpedantic"]

    # 1. Verify exact oracle compiles standalone with zero float/libm dependency
    oracle_obj = build_dir / "exact_rigidity_oracle.o"
    subprocess.run(
        common + ["-O2", "-c", str(c_dir / "exact_rigidity_oracle.c"), "-o", str(oracle_obj)],
        check=True,
    )

    # 2. Strict IEEE-754 (-ffp-contract=off)
    strict_bin = build_dir / "bench_strict"
    subprocess.run(
        common + ["-O2", "-ffp-contract=off"] + srcs + ["-lm", "-o", str(strict_bin)],
        check=True,
    )

    # 3. FMA (-mfma -ffp-contract=fast when supported, else -ffp-contract=fast)
    fma_bin = build_dir / "bench_fma"
    fma_flags = ["-O2", "-mfma", "-ffp-contract=fast"] if cpu_has_fma() else ["-O2", "-ffp-contract=fast"]
    subprocess.run(
        common + fma_flags + srcs + ["-lm", "-o", str(fma_bin)],
        check=True,
    )

    # 4. ASan + UBSan
    asan_bin = build_dir / "bench_asan"
    subprocess.run(
        common
        + ["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer", "-ffp-contract=off"]
        + srcs
        + ["-lm", "-o", str(asan_bin)],
        check=True,
    )

    return {"strict": strict_bin, "fma": fma_bin, "asan": asan_bin}


def parse_and_check_output(
    out_path: Path,
    cases: list[dict[str, Any]],
    mode_label: str,
) -> dict[str, Any]:
    rows: list[dict[str, Any]] = []
    with out_path.open("r", encoding="utf-8") as fh:
        header = fh.readline().strip().split("\t")
        if header != ["family", "id", "is_cliff", "subfamily", "exact", "guard", "escalated", "raw_a", "raw_b", "raw_sgn"]:
            raise RuntimeError(f"Unexpected header in {mode_label}: {header}")
        for line in fh:
            parts = line.strip().split("\t")
            rows.append({
                "family": parts[0],
                "id": int(parts[1]),
                "is_cliff": int(parts[2]),
                "subfamily": parts[3],
                "exact": int(parts[4]),
                "guard": int(parts[5]),
                "escalated": int(parts[6]),
                "raw_a": int(parts[7]),
                "raw_b": int(parts[8]),
                "raw_sgn": int(parts[9]),
            })

    if len(rows) != len(cases):
        raise RuntimeError(f"{mode_label}: row count {len(rows)} != {len(cases)}")

    # Verify 100% 0-shared-code exact parity AND 0 guard errors
    for case, row in zip(cases, rows):
        if row["family"] != case["family"] or row["id"] != case["id"]:
            raise RuntimeError(f"{mode_label}: case ordering mismatch at {case['family']}:{case['id']}")
        if row["exact"] != case["exact"]:
            raise RuntimeError(
                f"{mode_label}: EXACT ORACLE MISMATCH on {case['family']}:{case['id']} "
                f"python={case['exact']} c11={row['exact']}"
            )
        if row["guard"] != case["exact"]:
            raise RuntimeError(
                f"{mode_label}: GUARD ERROR on {case['family']}:{case['id']} "
                f"exact={case['exact']} guard={row['guard']} escalated={row['escalated']}"
            )
        if case["family"] == "F3":
            pos, neg, zero = case["inertia"]
            if row["raw_sgn"] != pos * 100 + neg * 10 + zero:
                raise RuntimeError(
                    f"{mode_label}: F3 inertia mismatch on id={case['id']}: "
                    f"py={(pos, neg, zero)} c11_code={row['raw_sgn']}"
                )

    # Aggregate statistics per family
    def summarize_f1_or_f2(fam: str) -> dict[str, Any]:
        sub = [r for r in rows if r["family"] == fam]
        cliffs = [r for r in sub if r["is_cliff"] == 1]
        ctrls = [r for r in sub if r["is_cliff"] == 0]

        def tally(group: list[dict[str, Any]]) -> dict[str, int]:
            lu_false_rigid = 0
            lu_false_flex = 0
            svd_false_rigid = 0
            svd_false_flex = 0
            lu_sign_flip = 0
            guard_err = 0
            guard_esc = 0
            for r in group:
                exact_rigid = 1 if r["exact"] != 0 else 0
                if r["guard"] != r["exact"]:
                    guard_err += 1
                guard_esc += r["escalated"]
                if exact_rigid == 0 and r["raw_a"] == 1:
                    lu_false_rigid += 1
                elif exact_rigid == 1 and r["raw_a"] == 0:
                    lu_false_flex += 1
                if exact_rigid == 0 and r["raw_b"] == 1:
                    svd_false_rigid += 1
                elif exact_rigid == 1 and r["raw_b"] == 0:
                    svd_false_flex += 1
                # Sign mismatch: either wrong non-zero sign, or non-zero when exact==0
                lu_effective_sgn = 0 if r["raw_a"] == 0 else r["raw_sgn"]
                if lu_effective_sgn != r["exact"]:
                    lu_sign_flip += 1
            return {
                "n": len(group),
                "guard_errors": guard_err,
                "guard_escalations": guard_esc,
                "lu_false_rigid": lu_false_rigid,
                "lu_false_flexible": lu_false_flex,
                "lu_rank_errors": lu_false_rigid + lu_false_flex,
                "lu_sign_errors": lu_sign_flip,
                "svd_false_rigid": svd_false_rigid,
                "svd_false_flexible": svd_false_flex,
                "svd_rank_errors": svd_false_rigid + svd_false_flex,
            }

        return {
            "total": len(sub),
            "cliffs": tally(cliffs),
            "controls": tally(ctrls),
        }

    def summarize_f3() -> dict[str, Any]:
        sub = [r for r in rows if r["family"] == "F3"]
        cliffs = [r for r in sub if r["is_cliff"] == 1]
        ctrls = [r for r in sub if r["is_cliff"] == 0]

        def tally(group: list[dict[str, Any]]) -> dict[str, int]:
            eig_false_ur = 0
            eig_false_ur_from_indef = 0
            eig_false_ur_from_rankdef = 0
            eig_false_psd_from_indef = 0
            eig_false_unstable = 0
            eig_ternary_err = 0
            chol_false_ur = 0
            chol_false_ur_from_indef = 0
            chol_false_ur_from_rankdef = 0
            chol_false_unstable = 0
            guard_err = 0
            guard_esc = 0
            for r in group:
                ex = r["exact"]
                eig = r["raw_a"]
                chol = r["raw_b"]
                if r["guard"] != ex:
                    guard_err += 1
                guard_esc += r["escalated"]
                if eig != ex:
                    eig_ternary_err += 1
                if ex == -1 and eig >= 0:
                    eig_false_psd_from_indef += 1
                if ex != 1 and eig == 1:
                    eig_false_ur += 1
                    if ex == -1:
                        eig_false_ur_from_indef += 1
                    elif ex == 0:
                        eig_false_ur_from_rankdef += 1
                elif ex == 1 and eig != 1:
                    eig_false_unstable += 1

                if ex != 1 and chol == 1:
                    chol_false_ur += 1
                    if ex == -1:
                        chol_false_ur_from_indef += 1
                    elif ex == 0:
                        chol_false_ur_from_rankdef += 1
                elif ex == 1 and chol != 1:
                    chol_false_unstable += 1
            return {
                "n": len(group),
                "guard_errors": guard_err,
                "guard_escalations": guard_esc,
                "eigvalsh_false_psd_from_indef": eig_false_psd_from_indef,
                "eigvalsh_false_universally_rigid": eig_false_ur,
                "eigvalsh_false_ur_from_indef": eig_false_ur_from_indef,
                "eigvalsh_false_ur_from_rankdef": eig_false_ur_from_rankdef,
                "eigvalsh_false_unstable": eig_false_unstable,
                "eigvalsh_ternary_errors": eig_ternary_err,
                "cholesky_false_universally_rigid": chol_false_ur,
                "cholesky_false_ur_from_indef": chol_false_ur_from_indef,
                "cholesky_false_ur_from_rankdef": chol_false_ur_from_rankdef,
                "cholesky_false_unstable": chol_false_unstable,
                "cholesky_binary_ur_errors": chol_false_ur + chol_false_unstable,
            }

        return {
            "total": len(sub),
            "cliffs": tally(cliffs),
            "controls": tally(ctrls),
        }

    f1_s = summarize_f1_or_f2("F1")
    f2_s = summarize_f1_or_f2("F2")
    f3_s = summarize_f3()

    # Exact McNemar p-values (discordant pairs = baseline errors since guard has 0 errors!)
    # Adjusted across 6 primary comparisons (2 baselines x 3 families) via Holm-Bonferroni.
    raw_log10_p = [
        ("f1_lu_rank", mcnemar_log10_val(f1_s["cliffs"]["lu_rank_errors"], f1_s["cliffs"]["lu_rank_errors"])),
        ("f1_svd_rank", mcnemar_log10_val(f1_s["cliffs"]["svd_rank_errors"], f1_s["cliffs"]["svd_rank_errors"])),
        ("f2_lu_rank", mcnemar_log10_val(f2_s["cliffs"]["lu_rank_errors"], f2_s["cliffs"]["lu_rank_errors"])),
        ("f2_svd_rank", mcnemar_log10_val(f2_s["cliffs"]["svd_rank_errors"], f2_s["cliffs"]["svd_rank_errors"])),
        ("f3_eigvalsh_ternary", mcnemar_log10_val(f3_s["cliffs"]["eigvalsh_ternary_errors"], f3_s["cliffs"]["eigvalsh_ternary_errors"])),
        ("f3_cholesky_ur", mcnemar_log10_val(f3_s["cliffs"]["cholesky_binary_ur_errors"], f3_s["cliffs"]["cholesky_binary_ur_errors"])),
    ]
    holm_p = holm_adjust_log10(raw_log10_p)

    return {
        "mode": mode_label,
        "f1_k33": f1_s,
        "f2_stewart_gough": f2_s,
        "f3_connelly": f3_s,
        "holm_adjusted_exact_mcnemar_p": holm_p,
        "total_guard_errors": (
            f1_s["cliffs"]["guard_errors"] + f1_s["controls"]["guard_errors"]
            + f2_s["cliffs"]["guard_errors"] + f2_s["controls"]["guard_errors"]
            + f3_s["cliffs"]["guard_errors"] + f3_s["controls"]["guard_errors"]
        ),
        "total_control_escalations": (
            f1_s["controls"]["guard_escalations"]
            + f2_s["controls"]["guard_escalations"]
            + f3_s["controls"]["guard_escalations"]
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate and 5-way verify the N=4,000 rigidity Wilkinson-tube suite.")
    parser.add_argument("--seed", type=int, default=20261214, help="Deterministic RNG seed")
    parser.add_argument("--throughput-n", type=int, default=100000, help="Well-conditioned throughput benchmark size")
    parser.add_argument("--skip-throughput", action="store_true", help="Skip 100k throughput benchmark (fast CI parity)")
    parser.add_argument("--write-summary", type=Path, default=None, help="Optional JSON summary output path")
    args = parser.parse_args()

    rng = random.Random(args.seed)
    f1_cases = generate_f1_cases(rng)
    f2_cases = generate_f2_cases(rng)
    f3_cases = generate_f3_cases(rng)
    all_cases = f1_cases + f2_cases + f3_cases

    if len(f1_cases) != 1334 or len(f2_cases) != 1333 or len(f3_cases) != 1333 or len(all_cases) != 4000:
        raise RuntimeError(f"Unexpected case counts: {len(f1_cases)}, {len(f2_cases)}, {len(f3_cases)}")

    tmp_base = os.environ.get("RIGID_WILKINSON_TMPDIR")
    if tmp_base:
        Path(tmp_base).mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=tmp_base) as td_str:
        td = Path(td_str)
        suite_tsv = td / "suite_4000.tsv"
        suite_sha256, total_entries = write_suite_tsv(all_cases, suite_tsv)

        bins = compile_c11_binaries(td)
        mode_reports: dict[str, Any] = {}
        for mode_name in ("strict", "fma", "asan"):
            out_tsv = td / f"out_{mode_name}.tsv"
            proc = subprocess.run(
                [str(bins[mode_name]), "--suite", str(suite_tsv), "--out", str(out_tsv)],
                check=True,
                capture_output=True,
                text=True,
            )
            if proc.stderr.strip():
                raise RuntimeError(f"C11 {mode_name} emitted unexpected stderr:\n{proc.stderr}")
            mode_reports[mode_name] = parse_and_check_output(out_tsv, all_cases, mode_name)

        throughput_report: dict[str, Any] | None = None
        if not args.skip_throughput:
            proc = subprocess.run(
                [str(bins["strict"]), "--bench-throughput", str(args.throughput_n)],
                check=True,
                capture_output=True,
                text=True,
            )
            throughput_report = json.loads(proc.stdout)
            if throughput_report["escalations"]["total"] != 0:
                raise RuntimeError(
                    f"Unexpected non-zero escalations on well-conditioned throughput stream: "
                    f"{throughput_report['escalations']}"
                )

    summary = {
        "schema_version": "wilkinson_rigidity_guard.v1",
        "seed": args.seed,
        "suite_sha256": suite_sha256,
        "total_frameworks": len(all_cases),
        "planted_cliffs": 3000,
        "matched_controls": 1000,
        "bit_exact_entries_verified": total_entries,
        "fma_hardware_flag": cpu_has_fma(),
        "parity_verified": {
            "python_exact_vs_c11_strict": "4000/4000",
            "python_exact_vs_c11_fma": "4000/4000",
            "python_exact_vs_c11_asan_ubsan": "4000/4000",
            "guard_errors_all_modes": 0,
        },
        "modes": mode_reports,
        "throughput_benchmark": throughput_report,
        "environment": {
            "python_version": platform.python_version(),
            "machine": platform.machine(),
        },
    }

    if args.write_summary is not None:
        args.write_summary.parent.mkdir(parents=True, exist_ok=True)
        args.write_summary.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    # Deterministic compact stdout report (identical across -I -B, -I -O -B, -I -B -W error)
    s_strict = mode_reports["strict"]
    s_fma = mode_reports["fma"]
    print(f"SUITE_SHA256={suite_sha256}")
    print(f"PARITY=4000/4000 BIT_EXACT_ENTRIES={total_entries} GUARD_ERRORS=0 CONTROL_ESCALATIONS={s_strict['total_control_escalations']}/1000")
    for label, rep in (("STRICT", s_strict), ("FMA", s_fma)):
        f1 = rep["f1_k33"]["cliffs"]
        f2 = rep["f2_stewart_gough"]["cliffs"]
        f3 = rep["f3_connelly"]["cliffs"]
        hp = rep["holm_adjusted_exact_mcnemar_p"]
        print(
            f"[{label}] F1_K33(1000): LU_err={f1['lu_rank_errors']} (FR={f1['lu_false_rigid']},FF={f1['lu_false_flexible']},sgn={f1['lu_sign_errors']}) "
            f"SVD_err={f1['svd_rank_errors']} (FR={f1['svd_false_rigid']},FF={f1['svd_false_flexible']}) "
            f"Guard_err={f1['guard_errors']} esc={f1['guard_escalations']} Holm_p(LU)={hp['f1_lu_rank']} Holm_p(SVD)={hp['f1_svd_rank']}"
        )
        print(
            f"[{label}] F2_SG(1000): LU_err={f2['lu_rank_errors']} (FR={f2['lu_false_rigid']},FF={f2['lu_false_flexible']},sgn={f2['lu_sign_errors']}) "
            f"SVD_err={f2['svd_rank_errors']} (FR={f2['svd_false_rigid']},FF={f2['svd_false_flexible']}) "
            f"Guard_err={f2['guard_errors']} esc={f2['guard_escalations']} Holm_p(LU)={hp['f2_lu_rank']} Holm_p(SVD)={hp['f2_svd_rank']}"
        )
        print(
            f"[{label}] F3_CONN(1000): EIG_err={f3['eigvalsh_ternary_errors']} (FPSD={f3['eigvalsh_false_psd_from_indef']},FUR={f3['eigvalsh_false_universally_rigid']}[indef={f3['eigvalsh_false_ur_from_indef']},rd={f3['eigvalsh_false_ur_from_rankdef']}],FU={f3['eigvalsh_false_unstable']}) "
            f"CHOL_err={f3['cholesky_binary_ur_errors']} (FUR={f3['cholesky_false_universally_rigid']}[indef={f3['cholesky_false_ur_from_indef']},rd={f3['cholesky_false_ur_from_rankdef']}],FU={f3['cholesky_false_unstable']}) "
            f"Guard_err={f3['guard_errors']} esc={f3['guard_escalations']} Holm_p(EIG)={hp['f3_eigvalsh_ternary']} Holm_p(CHOL)={hp['f3_cholesky_ur']}"
        )
    if throughput_report is not None:
        m = throughput_report["median_ns"]
        print(
            f"[THROUGHPUT N={throughput_report['total_frameworks']}] esc={throughput_report['escalations']['total']} "
            f"({throughput_report['escalations']['rate_pct']:.4f}%) "
            f"F1={m['f1_guard_ns']:.1f}ns(vs_LU:{m['f1_overhead_vs_lu_pct']:+.1f}%,vs_SVD:{m['f1_speedup_vs_svd_x']:.1f}x) "
            f"F2={m['f2_guard_ns']:.1f}ns(vs_LU:{m['f2_overhead_vs_lu_pct']:+.1f}%,vs_SVD:{m['f2_speedup_vs_svd_x']:.1f}x) "
            f"F3={m['f3_guard_ns']:.1f}ns(vs_CHOL:{m['f3_overhead_vs_chol_pct']:+.1f}%,vs_EIG:{m['f3_speedup_vs_eigvalsh_x']:.1f}x) "
            f"COMBINED={m['combined_guard_ns']:.1f}ns(vs_LU/CHOL:{m['combined_overhead_vs_lu_chol_pct']:+.1f}%,vs_SVD/EIG:{m['combined_speedup_vs_svd_eig_x']:.1f}x)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
