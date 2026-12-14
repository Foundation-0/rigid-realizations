"""Independent zero-float pure-Python exact rigidity and Connelly stress oracle.

Uses exact arbitrary-precision `int` and `fractions.Fraction` arithmetic with
algorithms structurally independent from the C11 integer Bareiss / GCD engine:
  - Determinants: exact `Fraction` Gaussian elimination with partial pivoting.
  - K_{3,3} pure condition: independent check of Bolker-Roth / White-Whiteley
    det(R_pinned(p)) == -(x1 - x0) * det(M_conic(p)).
  - Connelly stress inertia: exact `Fraction` symmetric Lagrange/Bunch-Kaufman
    congruence reduction (1x1 and 2x2 hyperbolic blocks).

Zero bare `assert` statements so `-I -B`, `-I -O -B`, and `-I -B -W error`
execute identical verification paths.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

BINARY64_EXACT_INT_LIMIT = 1 << 53


def sign_int(val: int) -> int:
    if val > 0:
        return 1
    if val < 0:
        return -1
    return 0


def check_bit_exact_binary64(val: int) -> None:
    if not isinstance(val, int):
        raise TypeError(f"Expected int, got {type(val).__name__}")
    if val < -BINARY64_EXACT_INT_LIMIT or val > BINARY64_EXACT_INT_LIMIT:
        raise ValueError(f"Integer {val} exceeds exact binary64 range [-2^53, 2^53]")
    if int(float(val)) != val:
        raise ValueError(f"Integer {val} failed binary64 round-trip bit-exactness")


def exact_det_fraction(matrix: Sequence[Sequence[int]]) -> Fraction:
    """Exact determinant via pure-Python Fraction Gaussian elimination."""
    n = len(matrix)
    if n == 0 or any(len(row) != n for row in matrix):
        raise ValueError("Matrix must be non-empty and square")
    A = [[Fraction(int(x)) for x in row] for row in matrix]
    det_sign = 1
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det_sign = -det_sign
        pv = A[k][k]
        for i in range(k + 1, n):
            if A[i][k] != 0:
                fac = A[i][k] / pv
                for j in range(k + 1, n):
                    A[i][j] -= fac * A[k][j]
                A[i][k] = Fraction(0)
    out = Fraction(det_sign)
    for k in range(n):
        out *= A[k][k]
    return out


def build_k33_pinned_matrix(pts: Sequence[tuple[int, int]]) -> list[list[int]]:
    """Build 9x9 pinned rigidity matrix of K_{3,3} pinning v0x, v0y, v1y."""
    if len(pts) != 6:
        raise ValueError("K_{3,3} requires exactly 6 vertices")
    keep = (2, 4, 5, 6, 7, 8, 9, 10, 11)
    rows: list[list[int]] = []
    for i in range(3):
        xi, yi = int(pts[i][0]), int(pts[i][1])
        for j in range(3, 6):
            xj, yj = int(pts[j][0]), int(pts[j][1])
            dx = xi - xj
            dy = yi - yj
            full = [0] * 12
            full[2 * i] = dx
            full[2 * i + 1] = dy
            full[2 * j] = -dx
            full[2 * j + 1] = -dy
            rows.append([full[c] for c in keep])
    return rows


def build_k33_conic_matrix(pts: Sequence[tuple[int, int]]) -> list[list[int]]:
    """Build 6x6 White-Whiteley conic determinant matrix."""
    if len(pts) != 6:
        raise ValueError("Conic matrix requires exactly 6 vertices")
    return [[x * x, x * y, y * y, x, y, 1] for (x, y) in pts]


def verify_k33_exact(pts: Sequence[tuple[int, int]]) -> int:
    """Exact det sign for K_{3,3}, cross-checked against White-Whiteley pure condition."""
    R = build_k33_pinned_matrix(pts)
    for row in R:
        for v in row:
            check_bit_exact_binary64(v)
    det_r = exact_det_fraction(R)
    if det_r.denominator != 1:
        raise RuntimeError("Integer matrix produced non-integer determinant")
    det_c = exact_det_fraction(build_k33_conic_matrix(pts))
    expected_r = -(pts[1][0] - pts[0][0]) * det_c
    if det_r != expected_r:
        raise RuntimeError(
            f"White-Whiteley pure-condition identity mismatch: det_R={det_r} != {expected_r}"
        )
    return sign_int(det_r.numerator)


def build_sg_plucker_matrix(
    A_pts: Sequence[tuple[int, int, int]],
    B_pts: Sequence[tuple[int, int, int]],
) -> list[list[int]]:
    """Build 6x6 unnormalized Plucker-line Jacobian for a Stewart-Gough platform."""
    if len(A_pts) != 6 or len(B_pts) != 6:
        raise ValueError("Stewart-Gough platform requires 6 base and 6 platform points")
    rows: list[list[int]] = []
    for a, b in zip(A_pts, B_pts):
        ax, ay, az = int(a[0]), int(a[1]), int(a[2])
        bx, by, bz = int(b[0]), int(b[1]), int(b[2])
        rows.append([
            bx - ax,
            by - ay,
            bz - az,
            ay * bz - az * by,
            az * bx - ax * bz,
            ax * by - ay * bx,
        ])
    return rows


def verify_sg_exact(
    A_pts: Sequence[tuple[int, int, int]],
    B_pts: Sequence[tuple[int, int, int]],
) -> int:
    """Exact det sign for Stewart-Gough 6x6 Plucker Jacobian."""
    J = build_sg_plucker_matrix(A_pts, B_pts)
    for row in J:
        for v in row:
            check_bit_exact_binary64(v)
    det_j = exact_det_fraction(J)
    if det_j.denominator != 1:
        raise RuntimeError("Integer Plucker matrix produced non-integer determinant")
    return sign_int(det_j.numerator)


def verify_connelly_equilibrium_exact(
    pts: Sequence[Sequence[int]],
    omega: Sequence[Sequence[int]],
) -> None:
    """Verify exact symmetry, Omega * 1 = 0, and Omega * P = 0."""
    n = len(pts)
    if n == 0 or len(omega) != n or any(len(r) != n for r in omega):
        raise ValueError("Invalid Connelly stress matrix dimensions")
    d = len(pts[0])
    if d not in (2, 3) or any(len(p) != d for p in pts):
        raise ValueError("Points must lie in R^2 or R^3")
    for i in range(n):
        for j in range(n):
            if omega[i][j] != omega[j][i]:
                raise ValueError(f"Stress matrix asymmetric at ({i},{j})")
            check_bit_exact_binary64(omega[i][j])
        if sum(omega[i]) != 0:
            raise ValueError(f"Row {i} sum != 0: {sum(omega[i])}")
        for c in range(d):
            acc = sum(omega[i][j] * pts[j][c] for j in range(n))
            if acc != 0:
                raise ValueError(f"Equilibrium failed at vertex {i}, coord {c}: {acc}")


def exact_sylvester_inertia_fraction(
    matrix: Sequence[Sequence[int]],
) -> tuple[int, int, int]:
    """Exact Sylvester inertia (pos, neg, zero) via Fraction congruence reduction."""
    n = len(matrix)
    if n == 0 or any(len(row) != n for row in matrix):
        raise ValueError("Matrix must be non-empty and square")
    A = [[Fraction(int(x)) for x in row] for row in matrix]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                raise ValueError("Matrix must be symmetric for Sylvester inertia")

    def sym_swap(u: int, v: int) -> None:
        if u == v:
            return
        A[u], A[v] = A[v], A[u]
        for r in range(n):
            A[r][u], A[r][v] = A[r][v], A[r][u]

    pos = 0
    neg = 0
    zero = 0
    k = 0
    while k < n:
        diag_piv = None
        for i in range(k, n):
            if A[i][i] != 0:
                diag_piv = i
                break
        if diag_piv is not None:
            sym_swap(k, diag_piv)
            piv = A[k][k]
            if piv > 0:
                pos += 1
            else:
                neg += 1
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    fac = A[r][k] / piv
                    for c in range(r, n):
                        A[r][c] -= fac * A[k][c]
                        A[c][r] = A[r][c]
            k += 1
        else:
            pair = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        pair = (i, j)
                        break
                if pair is not None:
                    break
            if pair is None:
                zero += n - k
                break
            r0, c0 = pair
            sym_swap(k, r0)
            sym_swap(k + 1, c0)
            b = A[k][k + 1]
            if A[k][k] != 0 or A[k + 1][k + 1] != 0 or b == 0:
                raise RuntimeError("Invalid 2x2 hyperbolic pivot block")
            pos += 1
            neg += 1
            for r in range(k + 2, n):
                uk = A[r][k]
                vk = A[r][k + 1]
                for c in range(r, n):
                    delta = (uk * A[c][k + 1] + vk * A[c][k]) / b
                    A[r][c] -= delta
                    A[c][r] = A[r][c]
            k += 2

    if pos + neg + zero != n:
        raise RuntimeError("Sylvester inertia count mismatch")
    return (pos, neg, zero)


def classify_connelly_exact(
    pts: Sequence[Sequence[int]],
    omega: Sequence[Sequence[int]],
) -> tuple[int, tuple[int, int, int]]:
    """Exact Connelly classification: +1 max-rank PSD, 0 rank-def PSD, -1 indefinite."""
    verify_connelly_equilibrium_exact(pts, omega)
    n = len(pts)
    d = len(pts[0])
    pos, neg, zero = exact_sylvester_inertia_fraction(omega)
    if neg > 0:
        cls = -1
    elif zero == d + 1 and pos == n - d - 1:
        cls = 1
    else:
        cls = 0
    return cls, (pos, neg, zero)
