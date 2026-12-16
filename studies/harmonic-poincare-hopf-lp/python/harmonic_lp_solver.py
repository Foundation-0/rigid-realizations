"""4-adaptation symmetry-broken C1 harmonic sensitivity-LP solver and exact
rational Krawczyk certificate generator for 3D harmonic polynomial gradient
equilibria (grad h = 0, Delta h = 0).

Implements the four structural adaptations from the isotropic-surface solver:
  1. Direct 3D gradient system on C^3 (no isotropic map), with exact analytical
     dF/dp and dZ/dp = -J^{-1}(dF/dp).
  2. Explicit index-sum tracking (d_top is m2 - m1 of the found roots), comparing
     low-degree sectors (d_top = +1, -1) against the icosahedral d_top = +11
     sector.
  3. Full symmetry-broken C1 lower-degree solid spherical harmonic perturbation
     basis (dimension d^2 - 1: 24 for d=5, 35 for d=6).
  4. Fixed non-degenerate leading harmonic h_d, scale-anchored adaptive trust
     region with complex detour arcs, and exact integer-basis rationalization
     into Krawczyk-certified rational certificates (schema
     `harmonic_krawczyk_cert_v1`).

Zero bare `assert`s.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import pathlib
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog


# ============================================================================
# 1. Exact integer solid spherical harmonic basis & evaluation tables
# ============================================================================


def build_harmonic_basis(
    max_deg: int,
) -> Tuple[
    List[Tuple[int, int, int]],
    Dict[Tuple[int, int, int], int],
    Dict[int, List[Tuple[str, np.ndarray]]],
]:
    """Build exact integer monomial vectors for all real solid spherical
    harmonics of degrees k = 1 .. max_deg (dimension 2k + 1 at each degree k).
    """
    monoms: List[Tuple[int, int, int]] = []
    for deg in range(max_deg + 1):
        for a in range(deg, -1, -1):
            for b in range(deg - a, -1, -1):
                c = deg - a - b
                monoms.append((a, b, c))
    monom_idx = {m: i for i, m in enumerate(monoms)}
    n_m = len(monoms)

    def poly_add(
        p: Dict[Tuple[int, int, int], Fraction],
        q: Dict[Tuple[int, int, int], Fraction],
        scale: Fraction = Fraction(1),
    ) -> Dict[Tuple[int, int, int], Fraction]:
        out = dict(p)
        for k, v in q.items():
            nv = out.get(k, Fraction(0)) + v * scale
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    def poly_mul(
        p: Dict[Tuple[int, int, int], Fraction],
        q: Dict[Tuple[int, int, int], Fraction],
    ) -> Dict[Tuple[int, int, int], Fraction]:
        out: Dict[Tuple[int, int, int], Fraction] = {}
        for (a1, b1, c1), v1 in p.items():
            for (a2, b2, c2), v2 in q.items():
                key = (a1 + a2, b1 + b2, c1 + c2)
                out[key] = out.get(key, Fraction(0)) + v1 * v2
        return {k: v for k, v in out.items() if v != 0}

    def check_harmonic(p: Dict[Tuple[int, int, int], Fraction]) -> bool:
        lap: Dict[Tuple[int, int, int], Fraction] = {}
        for (a, b, c), v in p.items():
            if a >= 2:
                k = (a - 2, b, c)
                lap[k] = lap.get(k, Fraction(0)) + v * a * (a - 1)
            if b >= 2:
                k = (a, b - 2, c)
                lap[k] = lap.get(k, Fraction(0)) + v * b * (b - 1)
            if c >= 2:
                k = (a, b, c - 2)
                lap[k] = lap.get(k, Fraction(0)) + v * c * (c - 1)
        return all(v == 0 for v in lap.values())

    px = {(1, 0, 0): Fraction(1)}
    py = {(0, 1, 0): Fraction(1)}
    pz = {(0, 0, 1): Fraction(1)}
    r2 = {(2, 0, 0): Fraction(1), (0, 2, 0): Fraction(1), (0, 0, 2): Fraction(1)}

    re_xy: List[Dict[Tuple[int, int, int], Fraction]] = [{(0, 0, 0): Fraction(1)}]
    im_xy: List[Dict[Tuple[int, int, int], Fraction]] = [{}]
    for _m in range(1, max_deg + 1):
        nr = poly_add(poly_mul(re_xy[-1], px), poly_mul(im_xy[-1], py), Fraction(-1))
        ni = poly_add(poly_mul(re_xy[-1], py), poly_mul(im_xy[-1], px), Fraction(1))
        re_xy.append(nr)
        im_xy.append(ni)

    P: Dict[Tuple[int, int], Dict[Tuple[int, int, int], Fraction]] = {}
    for m in range(max_deg + 1):
        P[(m, m)] = {(0, 0, 0): Fraction(1)}
        if m + 1 <= max_deg:
            P[(m + 1, m)] = {(0, 0, 1): Fraction(2 * m + 1)}
        for l in range(m + 2, max_deg + 1):
            t1 = poly_mul(pz, P[(l - 1, m)])
            t2 = poly_mul(r2, P[(l - 2, m)])
            num = poly_add(
                poly_add({}, t1, Fraction(2 * l - 1)),
                t2,
                Fraction(-(l + m - 1)),
            )
            P[(l, m)] = {k: v / (l - m) for k, v in num.items()}

    def to_primitive_int_vec(
        poly: Dict[Tuple[int, int, int], Fraction], label: str
    ) -> np.ndarray:
        if not check_harmonic(poly):
            raise RuntimeError(f"Constructed basis element {label} is not harmonic")
        den = 1
        for v in poly.values():
            den = math.lcm(den, v.denominator)
        ints = {k: int(v * den) for k, v in poly.items()}
        g = 0
        for v in ints.values():
            g = math.gcd(g, abs(v))
        if g == 0:
            raise RuntimeError(f"Constructed basis element {label} is identically zero")
        vec = np.zeros(n_m, dtype=np.int64)
        for k, v in ints.items():
            vec[monom_idx[k]] = v // g
        return vec

    basis_by_deg: Dict[int, List[Tuple[str, np.ndarray]]] = {}
    for l in range(1, max_deg + 1):
        bl: List[Tuple[str, np.ndarray]] = []
        for m in range(0, l + 1):
            pc = poly_mul(P[(l, m)], re_xy[m])
            bl.append((f"H_{l}_{m}c", to_primitive_int_vec(pc, f"H_{l}_{m}c")))
            if m > 0:
                ps = poly_mul(P[(l, m)], im_xy[m])
                bl.append((f"H_{l}_{m}s", to_primitive_int_vec(ps, f"H_{l}_{m}s")))
        if len(bl) != 2 * l + 1:
            raise RuntimeError(f"Expected {2 * l + 1} harmonics at deg {l}, got {len(bl)}")
        basis_by_deg[l] = bl
    return monoms, monom_idx, basis_by_deg


def build_eval_tables(
    monoms: Sequence[Tuple[int, int, int]],
) -> Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]]:
    """Precompute derivative/Hessian index, multiplier, and exponent tables."""
    derivs: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]] = {}
    for name, (da, db, dc) in [
        ("fx", (1, 0, 0)),
        ("fy", (0, 1, 0)),
        ("fz", (0, 0, 1)),
        ("hxx", (2, 0, 0)),
        ("hxy", (1, 1, 0)),
        ("hxz", (1, 0, 1)),
        ("hyy", (0, 2, 0)),
        ("hyz", (0, 1, 1)),
        ("hzz", (0, 0, 2)),
    ]:
        idxs: List[int] = []
        mults: List[int] = []
        new_e: List[Tuple[int, int, int]] = []
        for i, (a, b, c) in enumerate(monoms):
            if a >= da and b >= db and c >= dc:
                m = 1
                for k in range(da):
                    m *= a - k
                for k in range(db):
                    m *= b - k
                for k in range(dc):
                    m *= c - k
                idxs.append(i)
                mults.append(m)
                new_e.append((a - da, b - db, c - dc))
        derivs[name] = (
            np.array(idxs, dtype=np.int64),
            np.array(mults, dtype=np.float64),
            np.array(new_e, dtype=np.int64),
        )
    return derivs


def build_basis_matrices(deg: int):
    """Build monomial tables, exact integer basis, normalized lower-degree
    perturbation matrix B_low (n_m, d^2 - 1), and analytical dF/dp tables."""
    monoms, monom_idx, basis = build_harmonic_basis(deg)
    derivs = build_eval_tables(monoms)
    low_cols: List[np.ndarray] = []
    for k in range(1, deg):
        for _nm, vec in basis[k]:
            v = vec.astype(np.float64)
            v /= float(np.linalg.norm(v))
            low_cols.append(v)
    B_low = np.stack(low_cols, axis=1)
    top_cols = [vec.astype(np.float64) for _nm, vec in basis[deg]]
    B_top = np.stack(top_cols, axis=1)

    W_grad: List[np.ndarray] = []
    E_grad: List[np.ndarray] = []
    for name in ("fx", "fy", "fz"):
        idxs, mults, e = derivs[name]
        W_grad.append(B_low[idxs, :] * mults[:, None])
        E_grad.append(e)
    return monoms, monom_idx, basis, derivs, B_low, B_top, W_grad, E_grad


def eval_grad_hess_batch(
    coeffs: np.ndarray,
    pts: np.ndarray,
    max_deg: int,
    derivs: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]],
) -> Tuple[np.ndarray, np.ndarray]:
    """Evaluate F = grad h (N,3) and H = hess h (N,3,3) at real/complex pts."""
    N = pts.shape[0]
    dtype = np.result_type(coeffs.dtype, pts.dtype)
    xp = np.ones((N, max_deg + 1), dtype=dtype)
    yp = np.ones((N, max_deg + 1), dtype=dtype)
    zp = np.ones((N, max_deg + 1), dtype=dtype)
    for k in range(1, max_deg + 1):
        xp[:, k] = xp[:, k - 1] * pts[:, 0]
        yp[:, k] = yp[:, k - 1] * pts[:, 1]
        zp[:, k] = zp[:, k - 1] * pts[:, 2]

    def eval_d(name: str) -> np.ndarray:
        idxs, mults, e = derivs[name]
        w = coeffs[idxs] * mults
        M = xp[:, e[:, 0]] * yp[:, e[:, 1]] * zp[:, e[:, 2]]
        return M @ w

    F = np.empty((N, 3), dtype=dtype)
    F[:, 0] = eval_d("fx")
    F[:, 1] = eval_d("fy")
    F[:, 2] = eval_d("fz")

    H = np.empty((N, 3, 3), dtype=dtype)
    H[:, 0, 0] = eval_d("hxx")
    H[:, 0, 1] = H[:, 1, 0] = eval_d("hxy")
    H[:, 0, 2] = H[:, 2, 0] = eval_d("hxz")
    H[:, 1, 1] = eval_d("hyy")
    H[:, 1, 2] = H[:, 2, 1] = eval_d("hyz")
    H[:, 2, 2] = eval_d("hzz")
    return F, H


def eval_dF_dp(
    pts: np.ndarray,
    deg: int,
    W_grad: Sequence[np.ndarray],
    E_grad: Sequence[np.ndarray],
) -> np.ndarray:
    """Exact analytical parameter Jacobian dF/dp of shape (N, 3, n_p)."""
    N = pts.shape[0]
    n_p = W_grad[0].shape[1]
    xp = np.ones((N, deg + 1), dtype=np.complex128)
    yp = np.ones((N, deg + 1), dtype=np.complex128)
    zp = np.ones((N, deg + 1), dtype=np.complex128)
    for k in range(1, deg + 1):
        xp[:, k] = xp[:, k - 1] * pts[:, 0]
        yp[:, k] = yp[:, k - 1] * pts[:, 1]
        zp[:, k] = zp[:, k - 1] * pts[:, 2]
    dF = np.empty((N, 3, n_p), dtype=np.complex128)
    for j in range(3):
        e = E_grad[j]
        M = xp[:, e[:, 0]] * yp[:, e[:, 1]] * zp[:, e[:, 2]]
        dF[:, j, :] = M @ W_grad[j]
    return dF


# ============================================================================
# 2. Total-degree homotopy & Newton / complex-detour continuation
# ============================================================================


def total_degree_homotopy(
    target_coeffs: np.ndarray,
    deg: int,
    derivs: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]],
    seed: int = 42,
) -> np.ndarray:
    """Track all (deg-1)^3 complex critical points of grad h = 0 via adaptive
    RK2 + Newton total-degree homotopy from G_i(x) = x_i^{d-1} - 1."""
    rng = np.random.default_rng(seed)
    dm1 = deg - 1
    N = dm1 ** 3
    gamma = np.exp(1j * rng.uniform(0.3, 2.7))
    w = np.exp(2j * np.pi * np.arange(dm1) / dm1)
    gx, gy, gz = np.meshgrid(w, w, w, indexing="ij")
    pts = np.stack([gx.ravel(), gy.ravel(), gz.ravel()], axis=1).astype(np.complex128)

    def eval_H(x: np.ndarray, t: np.ndarray):
        F, J = eval_grad_hess_batch(target_coeffs, x, deg, derivs)
        G = x ** dm1 - 1.0
        dG = dm1 * (x ** (dm1 - 1))
        Hval = t * F + (1.0 - t) * gamma * G
        t3 = t[:, :, None]
        Hjac = t3 * J
        t1 = t[:, 0]
        Hjac[:, 0, 0] += (1.0 - t1) * gamma * dG[:, 0]
        Hjac[:, 1, 1] += (1.0 - t1) * gamma * dG[:, 1]
        Hjac[:, 2, 2] += (1.0 - t1) * gamma * dG[:, 2]
        dHdt = F - gamma * G
        return Hval, Hjac, dHdt

    t_arr = np.zeros(N, dtype=np.float64)
    dt_arr = np.full(N, 0.02, dtype=np.float64)
    active = np.ones(N, dtype=bool)
    step = 0
    while np.any(active) and step < 1200:
        step += 1
        idx = np.where(active)[0]
        x = pts[idx]
        t = t_arr[idx]
        dt = np.minimum(dt_arr[idx], 1.0 - t)

        _H0, J0, dH0 = eval_H(x, t[:, None])
        try:
            k1 = -np.linalg.solve(J0, dH0[:, :, None])[:, :, 0]
        except np.linalg.LinAlgError:
            k1 = np.zeros_like(x)
        tm = t + 0.5 * dt
        xm = x + 0.5 * dt[:, None] * k1
        _Hm, Jm, dHm = eval_H(xm, tm[:, None])
        try:
            k2 = -np.linalg.solve(Jm, dHm[:, :, None])[:, :, 0]
        except np.linalg.LinAlgError:
            k2 = k1
        xn = x + dt[:, None] * k2
        t_new = t + dt

        ok = np.ones(len(idx), dtype=bool)
        for _ in range(4):
            Hv, Jv, _ = eval_H(xn, t_new[:, None])
            res = np.max(np.abs(Hv), axis=1)
            need = res > 1e-11
            if not np.any(need):
                break
            try:
                dx = np.linalg.solve(Jv[need], Hv[need, :, None])[:, :, 0]
                xn[need] -= dx
            except np.linalg.LinAlgError:
                ok[need] = False
                break
        Hv, _, _ = eval_H(xn, t_new[:, None])
        res = np.max(np.abs(Hv), axis=1)
        ok = (
            ok
            & (res < 1e-6)
            & np.all(np.isfinite(xn), axis=1)
            & (np.max(np.abs(xn), axis=1) < 1e5)
        )

        good_i = idx[ok]
        bad_i = idx[~ok]
        pts[good_i] = xn[ok]
        t_arr[good_i] = t_new[ok]
        dt_arr[good_i] = np.minimum(dt[ok] * 1.4, 0.1)
        dt_arr[bad_i] = np.maximum(dt[~ok] * 0.4, 1e-6)
        done_i = good_i[t_arr[good_i] >= 1.0 - 1e-12]
        active[done_i] = False
        stuck = bad_i[dt_arr[bad_i] <= 1e-6]
        if len(stuck) > 0:
            active[stuck] = False

    for _ in range(8):
        F, J = eval_grad_hess_batch(target_coeffs, pts, deg, derivs)
        res = np.max(np.abs(F), axis=1)
        need = (
            (res > 1e-14)
            & np.all(np.isfinite(pts), axis=1)
            & (np.max(np.abs(pts), axis=1) < 1e5)
        )
        if not np.any(need):
            break
        try:
            dx = np.linalg.solve(J[need], F[need, :, None])[:, :, 0]
            pts[need] -= dx
        except np.linalg.LinAlgError:
            break

    F, _ = eval_grad_hess_batch(target_coeffs, pts, deg, derivs)
    res = np.max(np.abs(F), axis=1)
    valid = (
        (res < 1e-8)
        & np.all(np.isfinite(pts), axis=1)
        & (np.max(np.abs(pts), axis=1) < 1e4)
    )
    roots: List[np.ndarray] = []
    for p in pts[valid]:
        if all(np.linalg.norm(p - r) > 1e-4 for r in roots):
            roots.append(p)
    if not roots:
        return np.zeros((0, 3), dtype=np.complex128)
    return np.array(roots, dtype=np.complex128)


def classify_roots(
    coeffs: np.ndarray,
    roots: np.ndarray,
    deg: int,
    derivs: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]],
) -> Tuple[int, int, int, int]:
    """Return (N_total, N_real, m1, m2) with scale-relative determinant threshold."""
    if len(roots) == 0:
        return 0, 0, 0, 0
    is_real = np.max(np.abs(roots.imag), axis=1) < 1e-5
    rpts = roots[is_real].real
    if len(rpts) == 0:
        return len(roots), 0, 0, 0
    _, H = eval_grad_hess_batch(coeffs, rpts, deg, derivs)
    dets = np.linalg.det(H)
    scale = max(1e-30, float(np.max(np.abs(dets))))
    tol = 1e-14 * scale
    m1 = int(np.sum(dets < -tol))
    m2 = int(np.sum(dets > tol))
    return len(roots), len(rpts), m1, m2


def newton_polish(
    Z: np.ndarray,
    coeffs: np.ndarray,
    deg: int,
    derivs: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]],
    steps: int = 8,
    tol: float = 1e-13,
) -> Tuple[np.ndarray, np.ndarray]:
    Zp = Z.copy()
    for _ in range(steps):
        F, J = eval_grad_hess_batch(coeffs, Zp, deg, derivs)
        err = np.max(np.abs(F), axis=1)
        need = (
            (err > tol)
            & np.all(np.isfinite(Zp), axis=1)
            & (np.max(np.abs(Zp), axis=1) < 1e4)
        )
        if not np.any(need):
            break
        try:
            dx = np.linalg.solve(J[need], F[need, :, None])[:, :, 0]
            Zp[need] -= dx
        except np.linalg.LinAlgError:
            break
    F, _ = eval_grad_hess_batch(coeffs, Zp, deg, derivs)
    err = np.max(np.abs(F), axis=1)
    return Zp, err


def count_distinct_and_real(
    Z: np.ndarray,
    err: np.ndarray,
    tol_res: float = 1e-8,
    tol_sep: float = 1e-5,
    tol_im: float = 1e-6,
) -> Tuple[int, int, Optional[np.ndarray]]:
    N = Z.shape[0]
    if (
        np.any(~np.isfinite(Z))
        or np.any(err > tol_res)
        or np.any(np.max(np.abs(Z), axis=1) > 1e3)
    ):
        return -1, -1, None
    diff = Z[:, None, :] - Z[None, :, :]
    d2 = np.sum(diff.real ** 2 + diff.imag ** 2, axis=2)
    np.fill_diagonal(d2, np.inf)
    if float(np.min(d2)) < tol_sep ** 2:
        return -1, -1, None
    imm = np.max(np.abs(Z.imag), axis=1)
    nr = int(np.sum(imm < tol_im))
    return N, nr, imm


def fast_move_adaptive(
    Z_start: np.ndarray,
    c_top: np.ndarray,
    B_low: np.ndarray,
    p_start: np.ndarray,
    p_end: np.ndarray,
    deg: int,
    derivs: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]],
    N_expected: int,
    rng: np.random.Generator,
    arc_schedule: Sequence[Tuple[int, float]] = ((12, 0.28),),
) -> Tuple[np.ndarray, int, int, Optional[np.ndarray]]:
    """Predictor-corrector continuation with complex detour arc fallback for
    real-fold splitting."""
    c0 = c_top + B_low @ p_start
    c1 = c_top + B_low @ p_end
    F0, J0 = eval_grad_hess_batch(c0, Z_start, deg, derivs)
    F1, _ = eval_grad_hess_batch(c1, Z_start, deg, derivs)
    try:
        Zp = Z_start - np.linalg.solve(J0, (F1 - F0)[:, :, None])[:, :, 0]
        Zp, err = newton_polish(Zp, c1, deg, derivs, steps=6, tol=1e-13)
        tot, nr, imm = count_distinct_and_real(Zp, err)
        if tot == N_expected:
            return Zp, tot, nr, imm
    except np.linalg.LinAlgError:
        pass

    n_p = len(p_start)
    dnorm = float(np.linalg.norm(p_end - p_start))
    for n_steps, arc_scale in arc_schedule:
        gamma = (
            1j
            * arc_scale
            * max(dnorm, 1e-4)
            * rng.uniform(0.6, 1.4, size=n_p)
            * rng.choice([-1.0, 1.0], size=n_p)
        )
        Zc = Z_start.astype(np.complex128).copy()
        ok = True
        for s in range(n_steps):
            t0 = s / n_steps
            t1 = (s + 1) / n_steps
            ps0 = (1.0 - t0) * p_start + t0 * p_end + gamma * (4.0 * t0 * (1.0 - t0))
            ps1 = (1.0 - t1) * p_start + t1 * p_end + gamma * (4.0 * t1 * (1.0 - t1))
            cs0 = c_top + B_low @ ps0
            cs1 = c_top + B_low @ ps1
            F0, J0 = eval_grad_hess_batch(cs0, Zc, deg, derivs)
            F1, _ = eval_grad_hess_batch(cs1, Zc, deg, derivs)
            try:
                Zc = Zc - np.linalg.solve(J0, (F1 - F0)[:, :, None])[:, :, 0]
                for _ in range(2):
                    Fc, Jc = eval_grad_hess_batch(cs1, Zc, deg, derivs)
                    Zc = Zc - np.linalg.solve(Jc, Fc[:, :, None])[:, :, 0]
            except np.linalg.LinAlgError:
                ok = False
                break
        if ok:
            Zc, err = newton_polish(Zc, c1, deg, derivs, steps=8, tol=1e-13)
            tot, nr, imm = count_distinct_and_real(Zc, err)
            if tot == N_expected:
                return Zc, tot, nr, imm
    return Z_start, -1, -1, None


# ============================================================================
# 3. 4-adaptation C1 harmonic sensitivity-LP optimizer
# ============================================================================


def run_harmonic_lp(
    c_top: np.ndarray,
    p_init: np.ndarray,
    deg: int,
    derivs: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]],
    B_low: np.ndarray,
    W_grad: Sequence[np.ndarray],
    E_grad: Sequence[np.ndarray],
    max_time: float = 20.0,
    max_iters: int = 800,
    seed: int = 1,
    label: str = "run",
    verbose: bool = True,
    Z_init: Optional[np.ndarray] = None,
) -> Optional[dict]:
    """Run symmetry-broken C1 harmonic sensitivity-LP continuation."""
    t0 = time.perf_counter()
    rng = np.random.default_rng(seed)
    N = (deg - 1) ** 3
    n_p = B_low.shape[1]

    p_cur = p_init.copy()
    c_cur = c_top + B_low @ p_cur
    if Z_init is not None and len(Z_init) == N:
        Z_cur = Z_init.copy()
    else:
        Z_cur = np.zeros((0, 3), dtype=np.complex128)
        for attempt in range(5):
            if attempt >= 2:
                p_cur = p_init + 1e-3 * rng.normal(size=n_p)
                c_cur = c_top + B_low @ p_cur
            Z_cur = total_degree_homotopy(c_cur, deg, derivs, seed=seed + 137 * attempt)
            if len(Z_cur) == N:
                break
    if len(Z_cur) != N:
        if verbose:
            print(f"[{label}] Init homotopy got {len(Z_cur)}/{N}, aborting start.")
        return None

    Z_cur, err = newton_polish(Z_cur, c_cur, deg, derivs, steps=8, tol=1e-14)
    tot, nr_cur, _ = count_distinct_and_real(Z_cur, err)
    if tot != N:
        return None
    _, _, m1_0, m2_0 = classify_roots(c_cur, Z_cur, deg, derivs)
    d_top = m2_0 - m1_0
    if verbose:
        print(
            f"[{label}] Start: N={tot}/{N}, real={nr_cur}, m1={m1_0}, m2={m2_0}, d_top={d_top:+d}",
            flush=True,
        )

    best_nr = nr_cur
    best_p = p_cur.copy()
    best_Z = Z_cur.copy()
    R2_0 = float(np.mean(np.sum(Z_cur.real ** 2 + Z_cur.imag ** 2, axis=1)))
    last_tr_rel = 0.05
    no_jump_streak = 0
    no_accept_streak = 0
    iters_done = 0

    for it in range(max_iters):
        if time.perf_counter() - t0 > max_time:
            break
        iters_done = it + 1
        im2 = np.sum(Z_cur.imag ** 2, axis=1)
        imm = np.max(np.abs(Z_cur.imag), axis=1)
        real_mask = imm < 1e-6
        nr = int(np.sum(real_mask))
        if nr == N:
            break

        c_cur = c_top + B_low @ p_cur
        _, J0 = eval_grad_hess_batch(c_cur, Z_cur, deg, derivs)
        dF = eval_dF_dp(Z_cur, deg, W_grad, E_grad)
        try:
            dZ = -np.linalg.solve(J0, dF)
        except np.linalg.LinAlgError:
            break

        # Non-real conjugate pair representatives sorted by ascending im2
        nr_idxs = np.where(~real_mask)[0]
        reps: List[int] = []
        used = set()
        for i in nr_idxs:
            ii = int(i)
            if ii in used:
                continue
            reps.append(ii)
            used.add(ii)
            for j in nr_idxs:
                jj = int(j)
                if jj not in used and float(np.max(np.abs(Z_cur[ii] - np.conj(Z_cur[jj])))) < 1e-3:
                    used.add(jj)
                    break
        if not reps:
            break
        reps.sort(key=lambda idx_r: float(im2[idx_r]))

        G_nr = np.empty((len(reps), n_p), dtype=np.float64)
        for k, r_i in enumerate(reps):
            G_nr[k] = 2.0 * np.sum(Z_cur[r_i, :, None].imag * dZ[r_i].imag, axis=0)

        R2_cur = float(np.mean(np.sum(Z_cur.real ** 2 + Z_cur.imag ** 2, axis=1)))
        g_R2 = (2.0 / N) * np.sum(
            Z_cur.real[:, :, None] * dZ.real + Z_cur.imag[:, :, None] * dZ.imag,
            axis=(0, 1),
        )

        # Build separation constraints (strict + relaxed fallback for high-nr regimes)
        real_idxs = np.where(real_mask)[0]
        sep_rows_strict: List[np.ndarray] = []
        sep_rhs_strict: List[float] = []
        sep_rows_relax: List[np.ndarray] = []
        sep_rhs_relax: List[float] = []
        if len(real_idxs) >= 2:
            Zr = Z_cur[real_idxs].real
            diff_r = Zr[:, None, :] - Zr[None, :, :]
            d2_r = np.sum(diff_r ** 2, axis=2)
            tri_u, tri_v = np.triu_indices(len(real_idxs), k=1)
            pair_d2 = d2_r[tri_u, tri_v]
            k_close = min(35, len(pair_d2))
            close_order = np.argsort(pair_d2)[:k_close]
            for rank_c, idx_c in enumerate(close_order):
                D0 = float(pair_d2[idx_c])
                if rank_c >= 12 and D0 > 0.25 * R2_cur:
                    break
                ia = int(real_idxs[tri_u[idx_c]])
                ib = int(real_idxs[tri_v[idx_c]])
                dvec = Z_cur[ia].real - Z_cur[ib].real
                ddvec = dZ[ia].real - dZ[ib].real
                h_ab = 2.0 * np.sum(dvec[:, None] * ddvec, axis=0)
                rhs_s = 0.25 * D0 if D0 > 1e-3 else -0.05 * D0
                sep_rows_strict.append(-h_ab)
                sep_rhs_strict.append(rhs_s)
                if rank_c < 15 and D0 < 0.08 * R2_cur:
                    sep_rows_relax.append(-h_ab)
                    sep_rhs_relax.append(0.45 * D0 if D0 > 1e-4 else 0.0)

        scale_rows = [-g_R2, g_R2]
        scale_rhs = [R2_cur - 0.55 * R2_0, 1.85 * R2_0 - R2_cur]

        A_strict = np.array(sep_rows_strict + scale_rows, dtype=np.float64)
        b_strict = np.array(sep_rhs_strict + scale_rhs, dtype=np.float64)
        A_relax = np.array(sep_rows_relax + scale_rows, dtype=np.float64)
        b_relax = np.array(sep_rhs_relax + scale_rhs, dtype=np.float64)

        # Cycle objective modes across smallest-im2 pairs and weighted aggregates
        n_focus = min(6, len(reps))
        mode = it % (n_focus + 2)
        if mode < n_focus:
            g_t = G_nr[mode]
            c_obj = g_t / (float(np.linalg.norm(g_t)) + 1e-30)
            target_idx = mode
        elif mode == n_focus:
            k_top = min(6, len(reps))
            norms = np.linalg.norm(G_nr[:k_top], axis=1, keepdims=True) + 1e-30
            wts = 1.0 / (np.sqrt(np.array([im2[reps[j]] for j in range(k_top)])) + 1e-4)
            c_obj = np.sum((G_nr[:k_top] / norms) * wts[:, None], axis=0)
            target_idx = -1
        else:
            norms = np.linalg.norm(G_nr, axis=1, keepdims=True) + 1e-30
            c_obj = np.sum(G_nr / norms, axis=0)
            target_idx = -2

        p_scale = max(1.0, float(np.max(np.abs(p_cur))))
        tr_rel_list = [
            min(last_tr_rel * 2.4, 0.25),
            last_tr_rel,
            max(last_tr_rel * 0.40, 1e-4),
            max(last_tr_rel * 0.14, 1e-4),
            max(last_tr_rel * 0.04, 1e-4),
        ]
        seen_tr: List[float] = []
        for xtr in tr_rel_list:
            if not any(abs(xtr - ytr) < 1e-7 for ytr in seen_tr):
                seen_tr.append(xtr)

        cur_sum_si = float(np.sum(im2[~real_mask])) / R2_cur
        cur_min_si = float(im2[reps[0]]) / R2_cur
        cur_top3_si = float(np.sum([im2[reps[j]] for j in range(min(3, len(reps)))])) / R2_cur
        near_fold = cur_min_si < 0.05

        step_accepted = False
        for pass_idx, (A_use, b_use) in enumerate([(A_strict, b_strict), (A_relax, b_relax)]):
            if pass_idx == 1 and step_accepted:
                break
            for tr_idx, tr_rel in enumerate(seen_tr):
                if time.perf_counter() - t0 > max_time:
                    break
                tr = p_scale * tr_rel
                lo = np.maximum(-tr, -500.0 - p_cur)
                hi = np.minimum(tr, 500.0 - p_cur)
                bounds = list(zip(lo, hi))
                res = linprog(c_obj, A_ub=A_use, b_ub=b_use, bounds=bounds, method="highs")
                if not res.success:
                    continue
                dp = res.x
                if float(np.linalg.norm(dp)) < 1e-12:
                    continue

                use_arc = near_fold or (tr_idx >= 1) or (pass_idx == 1)
                arc_sched = ((12, 0.26),) if use_arc else ()
                if near_fold and tr_idx >= 2:
                    arc_sched = ((12, 0.26), (20, 0.14))

                for mult in (1.0, 1.8):
                    p_try = p_cur + mult * dp
                    Zt, tot_t, nr_t, imm_t = fast_move_adaptive(
                        Z_cur, c_top, B_low, p_cur, p_try, deg, derivs, N, rng, arc_schedule=arc_sched
                    )
                    if tot_t != N or imm_t is None:
                        continue
                    R2_t = float(np.mean(np.sum(Zt.real ** 2 + Zt.imag ** 2, axis=1)))
                    im2_t = np.sum(Zt.imag ** 2, axis=1)
                    nr_mask_t = imm_t >= 1e-6
                    if nr_t > nr:
                        accept = True
                    elif nr_t == nr and np.any(nr_mask_t):
                        new_sum_si = float(np.sum(im2_t[nr_mask_t])) / R2_t
                        sorted_im2_t = np.sort(im2_t[nr_mask_t])[::2]
                        new_min_si = float(sorted_im2_t[0]) / R2_t
                        new_top3_si = float(np.sum(sorted_im2_t[: min(3, len(sorted_im2_t))])) / R2_t
                        if target_idx == 0:
                            accept = (new_min_si < cur_min_si * 0.995) or (
                                new_top3_si < cur_top3_si * 0.995
                            )
                        elif target_idx >= 1 or target_idx == -1:
                            accept = (new_top3_si < cur_top3_si * 0.998) or (
                                new_sum_si < cur_sum_si * 0.998
                            )
                        else:
                            accept = new_sum_si < cur_sum_si * 0.998
                    else:
                        accept = False

                    if accept:
                        Z_cur, p_cur = Zt, p_try
                        last_tr_rel = float(np.clip(tr_rel * mult, 1e-3, 0.18))
                        no_accept_streak = 0
                        if nr_t > best_nr:
                            best_nr, best_p, best_Z = nr_t, p_try.copy(), Zt.copy()
                            _, _, bm1, bm2 = classify_roots(c_top + B_low @ p_try, Zt, deg, derivs)
                            if verbose:
                                print(
                                    f"[{label} it={it:3d} {time.perf_counter()-t0:5.2f}s] "
                                    f"REAL {nr} -> {nr_t}/{N} (m1={bm1}, m2={bm2}, d_top={bm2-bm1:+d})",
                                    flush=True,
                                )
                            no_jump_streak = 0
                        else:
                            no_jump_streak += 1
                        step_accepted = True
                        break
                if step_accepted:
                    break

        if not step_accepted:
            last_tr_rel = max(last_tr_rel * 0.5, 5e-4)
            no_accept_streak += 1
            no_jump_streak += 1

        # Controlled real-preserving plateau escape
        if (no_jump_streak >= 16 or no_accept_streak >= 3) and (time.perf_counter() - t0 < max_time):
            kick_ok = False
            for _attempt in range(3):
                kick_dir = rng.normal(size=n_p)
                kick_dir /= float(np.linalg.norm(kick_dir)) + 1e-30
                for ks in (0.04, 0.015, 0.005):
                    p_kick = p_cur + ks * p_scale * kick_dir
                    Zk, tot_k, nr_k, _ = fast_move_adaptive(
                        Z_cur, c_top, B_low, p_cur, p_kick, deg, derivs, N, rng, arc_schedule=((12, 0.22),)
                    )
                    if tot_k == N and nr_k >= nr:
                        Z_cur, p_cur = Zk, p_kick
                        last_tr_rel = 0.04
                        no_jump_streak = 0
                        no_accept_streak = 0
                        kick_ok = True
                        if nr_k > best_nr:
                            best_nr, best_p, best_Z = nr_k, p_kick.copy(), Zk.copy()
                            _, _, bm1, bm2 = classify_roots(c_top + B_low @ p_kick, Zk, deg, derivs)
                            if verbose:
                                print(
                                    f"[{label} it={it:3d} {time.perf_counter()-t0:5.2f}s] "
                                    f"REAL {nr} -> {nr_k}/{N} (kick, m1={bm1}, m2={bm2}, d_top={bm2-bm1:+d})",
                                    flush=True,
                                )
                        break
                if kick_ok:
                    break
            if not kick_ok and no_accept_streak >= 10:
                break

    c_best = c_top + B_low @ best_p
    _, _, bm1, bm2 = classify_roots(c_best, best_Z, deg, derivs)
    elapsed = time.perf_counter() - t0
    if verbose:
        print(
            f"[{label}] DONE ({elapsed:.2f}s, {iters_done} iters): "
            f"BEST real={best_nr}/{N}, m1={bm1}, m2={bm2}, d_top={bm2-bm1:+d}",
            flush=True,
        )
    return {
        "label": label,
        "degree": deg,
        "bezout_bound": N,
        "n_real_init": nr_cur,
        "n_real": best_nr,
        "m1": bm1,
        "m2": bm2,
        "d_top": bm2 - bm1,
        "elapsed_s": elapsed,
        "iters": iters_done,
        "c_best": c_best,
        "p_best": best_p,
        "Z_best": best_Z,
    }


# ============================================================================
# 4. Exact integer-harmonic-basis rationalization & Krawczyk cert builder
# ============================================================================


def rationalize_in_harmonic_basis(
    c_vec: np.ndarray,
    deg: int,
    monoms: Sequence[Tuple[int, int, int]],
    basis: Dict[int, List[Tuple[str, np.ndarray]]],
    coeff_den: int = 100000,
) -> Tuple[int, List[Tuple[int, int, int, int]], np.ndarray]:
    """Project c_vec onto the exact integer solid spherical harmonic basis at
    each degree k = 1..deg and round coordinates to denominator `coeff_den`.
    Because every basis vector satisfies Delta b = 0 over Z, the resulting
    rational polynomial is GUARANTEED to satisfy Delta h == 0 identically.
    """
    n_m = len(monoms)
    int_nums = [0] * n_m
    for k in range(1, deg + 1):
        cols = [vec for _nm, vec in basis[k]]
        B_k = np.stack(cols, axis=1).astype(np.float64)
        # Monomial indices of total degree k
        deg_k_idx = [i for i, (a, b, c) in enumerate(monoms) if a + b + c == k]
        w_k, *_ = np.linalg.lstsq(B_k[deg_k_idx, :], c_vec[deg_k_idx], rcond=None)
        for j, vec in enumerate(cols):
            wj_int = int(round(float(w_k[j]) * coeff_den))
            if wj_int != 0:
                for i in deg_k_idx:
                    v_ij = int(vec[i])
                    if v_ij != 0:
                        int_nums[i] += wj_int * v_ij

    g = coeff_den
    for val in int_nums:
        if val != 0:
            g = math.gcd(g, abs(val))
    den_reduced = coeff_den // g
    monom_entries: List[Tuple[int, int, int, int]] = []
    c_rat = np.zeros(n_m, dtype=np.float64)
    for i, (a, b, c) in enumerate(monoms):
        if int_nums[i] != 0:
            nv = int_nums[i] // g
            monom_entries.append((a, b, c, nv))
            c_rat[i] = nv / den_reduced
    return den_reduced, monom_entries, c_rat


def _eval_grad_hess_exact(
    monom_fracs: Sequence[Tuple[int, int, int, Fraction]],
    x: Fraction,
    y: Fraction,
    z: Fraction,
    deg: int,
) -> Tuple[Tuple[Fraction, Fraction, Fraction], List[List[Fraction]]]:
    xp = [Fraction(1)] * (deg + 1)
    yp = [Fraction(1)] * (deg + 1)
    zp = [Fraction(1)] * (deg + 1)
    for k in range(1, deg + 1):
        xp[k] = xp[k - 1] * x
        yp[k] = yp[k - 1] * y
        zp[k] = zp[k - 1] * z
    fx = fy = fz = Fraction(0)
    hxx = hxy = hxz = hyy = hyz = hzz = Fraction(0)
    for a, b, c, coeff in monom_fracs:
        if a >= 1:
            fx += coeff * a * xp[a - 1] * yp[b] * zp[c]
        if b >= 1:
            fy += coeff * b * xp[a] * yp[b - 1] * zp[c]
        if c >= 1:
            fz += coeff * c * xp[a] * yp[b] * zp[c - 1]
        if a >= 2:
            hxx += coeff * (a * (a - 1)) * xp[a - 2] * yp[b] * zp[c]
        if a >= 1 and b >= 1:
            hxy += coeff * (a * b) * xp[a - 1] * yp[b - 1] * zp[c]
        if a >= 1 and c >= 1:
            hxz += coeff * (a * c) * xp[a - 1] * yp[b] * zp[c - 1]
        if b >= 2:
            hyy += coeff * (b * (b - 1)) * xp[a] * yp[b - 2] * zp[c]
        if b >= 1 and c >= 1:
            hyz += coeff * (b * c) * xp[a] * yp[b - 1] * zp[c - 1]
        if c >= 2:
            hzz += coeff * (c * (c - 1)) * xp[a] * yp[b] * zp[c - 2]
    H = [[hxx, hxy, hxz], [hxy, hyy, hyz], [hxz, hyz, hzz]]
    return (fx, fy, fz), H


def _solve3_exact(A: List[List[Fraction]], b: Tuple[Fraction, Fraction, Fraction]) -> Optional[Tuple[Fraction, Fraction, Fraction]]:
    a00, a01, a02 = A[0]
    a10, a11, a12 = A[1]
    a20, a21, a22 = A[2]
    det = (
        a00 * (a11 * a22 - a12 * a21)
        - a01 * (a10 * a22 - a12 * a20)
        + a02 * (a10 * a21 - a11 * a20)
    )
    if det == 0:
        return None
    b0, b1, b2 = b
    c00 = a11 * a22 - a12 * a21
    c01 = -(a10 * a22 - a12 * a20)
    c02 = a10 * a21 - a11 * a20
    c10 = -(a01 * a22 - a02 * a21)
    c11 = a00 * a22 - a02 * a20
    c12 = -(a00 * a21 - a01 * a20)
    c20 = a01 * a12 - a02 * a11
    c21 = -(a00 * a12 - a02 * a10)
    c22 = a00 * a11 - a01 * a10
    # A^{-1} = adj(A)/det = C^T / det
    x0 = (c00 * b0 + c10 * b1 + c20 * b2) / det
    x1 = (c01 * b0 + c11 * b1 + c21 * b2) / det
    x2 = (c02 * b0 + c12 * b1 + c22 * b2) / det
    return (x0, x1, x2)


def _round_frac(val: Fraction, den: int) -> Fraction:
    num = (val.numerator * den + (val.denominator // 2 if val.numerator >= 0 else -(val.denominator // 2))) // val.denominator
    return Fraction(num, den)


def build_krawczyk_certificate(
    case_id: str,
    deg: int,
    c_best: np.ndarray,
    Z_best: np.ndarray,
    monoms: Sequence[Tuple[int, int, int]],
    basis: Dict[int, List[Tuple[str, np.ndarray]]],
    derivs: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]],
    coeff_den: int = 100000,
) -> dict:
    """Rationalize c_best in the exact integer harmonic basis, re-polish all
    real roots, construct exact rational Krawczyk boxes & preconditioners, and
    return a certificate dictionary ready for exact verification."""
    # Import verifier lazily from the same directory to self-check each root radius
    here = pathlib.Path(__file__).resolve().parent
    if str(here) not in sys.path:
        sys.path.insert(0, str(here))
    import verify_harmonic_krawczyk as vhk

    den_red, monom_entries, c_rat = rationalize_in_harmonic_basis(
        c_best, deg, monoms, basis, coeff_den=coeff_den
    )
    monom_fracs = [(a, b, c, Fraction(num, den_red)) for a, b, c, num in monom_entries]

    # Re-polish all roots on the exact rationalized polynomial!
    Z_pol, err_pol = newton_polish(Z_best, c_rat, deg, derivs, steps=15, tol=1e-15)
    tot, nr, imm = count_distinct_and_real(Z_pol, err_pol)
    N = (deg - 1) ** 3
    if tot != N or imm is None:
        # Retry with finer denominator 1_000_000 if 100_000 perturbed a near-fold root
        den_red, monom_entries, c_rat = rationalize_in_harmonic_basis(
            c_best, deg, monoms, basis, coeff_den=coeff_den * 10
        )
        monom_fracs = [(a, b, c, Fraction(num, den_red)) for a, b, c, num in monom_entries]
        Z_pol, err_pol = newton_polish(Z_best, c_rat, deg, derivs, steps=15, tol=1e-15)
        tot, nr, imm = count_distinct_and_real(Z_pol, err_pol)
        if tot != N or imm is None:
            raise RuntimeError(f"Rationalization lost roots on {case_id}: tot={tot}/{N}")

    real_mask = imm < 1e-6
    rpts = Z_pol[real_mask].real
    # Sort real roots deterministically by (x, y, z)
    order = np.lexsort((rpts[:, 2], rpts[:, 1], rpts[:, 0]))
    rpts = rpts[order]

    # Compute minimum pairwise l_inf separation for safe radius caps
    n_r = len(rpts)
    min_seps = np.full(n_r, 1.0, dtype=np.float64)
    if n_r >= 2:
        diff = np.abs(rpts[:, None, :] - rpts[None, :, :])
        d_inf = np.max(diff, axis=2)
        np.fill_diagonal(d_inf, np.inf)
        min_seps = np.min(d_inf, axis=1)

    roots_json: List[dict] = []
    m1_cnt = 0
    m2_cnt = 0

    for idx in range(n_r):
        pt = rpts[idx]
        _, H_f = eval_grad_hess_batch(c_rat, pt[None, :], deg, derivs)
        H0 = H_f[0]
        det0 = float(np.linalg.det(H0))
        if det0 == 0.0:
            raise RuntimeError(f"{case_id} root {idx} has zero Hessian determinant")
        morse_idx = 1 if det0 < 0.0 else 2
        if morse_idx == 1:
            m1_cnt += 1
        else:
            m2_cnt += 1

        Y_f = np.linalg.inv(H0)
        # Choose compact exact rational representation for x0, Y, radius
        x0_den = 10 ** 12
        x0_q = [Fraction(int(round(float(pt[k]) * x0_den)), x0_den) for k in range(3)]
        Y_den = 10 ** 6
        Y_q = [
            [Fraction(int(round(float(Y_f[r, c]) * Y_den)), Y_den) for c in range(3)]
            for r in range(3)
        ]

        # Ensure det(Y_q) != 0 and sharpen x0 with 1 exact Fraction Newton step if needed
        certified_box = False
        chosen_rad = Fraction(1, 10 ** 7)
        for refine_round in range(2):
            if refine_round == 1:
                F_ex, H_ex = _eval_grad_hess_exact(monom_fracs, x0_q[0], x0_q[1], x0_q[2], deg)
                dx_ex = _solve3_exact(H_ex, F_ex)
                if dx_ex is not None:
                    x0_den_hi = 10 ** 15
                    x0_q = [_round_frac(x0_q[k] - dx_ex[k], x0_den_hi) for k in range(3)]
                    Y_den_hi = 10 ** 8
                    Y_q = [
                        [Fraction(int(round(float(Y_f[r, c]) * Y_den_hi)), Y_den_hi) for c in range(3)]
                        for r in range(3)
                    ]

            if vhk.det3_exact(Y_q) == 0:
                continue
            fx0, fy0, fz0 = vhk.eval_grad_point(monom_fracs, x0_q[0], x0_q[1], x0_q[2], deg)
            res_inf = max(
                abs(Y_q[r][0] * fx0 + Y_q[r][1] * fy0 + Y_q[r][2] * fz0) for r in range(3)
            )
            max_allowed_r = 0.2 * float(min_seps[idx])
            for exp_r in (6, 7, 8, 9, 10, 11):
                rad_try = Fraction(1, 10 ** exp_r)
                if float(rad_try) >= max_allowed_r:
                    continue
                ix = vhk.QInterval(x0_q[0] - rad_try, x0_q[0] + rad_try)
                iy = vhk.QInterval(x0_q[1] - rad_try, x0_q[1] + rad_try)
                iz = vhk.QInterval(x0_q[2] - rad_try, x0_q[2] + rad_try)
                ihxx, ihxy, ihxz, ihyy, ihyz, ihzz = vhk.eval_hess_interval(
                    monom_fracs, ix, iy, iz, deg
                )
                H_int = [
                    [ihxx, ihxy, ihxz],
                    [ihxy, ihyy, ihyz],
                    [ihxz, ihyz, ihzz],
                ]
                q_i = Fraction(0)
                for row in range(3):
                    row_sum = Fraction(0)
                    for col in range(3):
                        acc = vhk.QInterval.point(Fraction(1) if row == col else Fraction(0))
                        for k in range(3):
                            acc = acc.sub(H_int[k][col].scale(Y_q[row][k]))
                        row_sum += acc.abs_max()
                    if row_sum > q_i:
                        q_i = row_sum
                if q_i >= 1 or res_inf + q_i * rad_try >= rad_try:
                    continue
                det_iv = vhk.det3_sym_interval(ihxx, ihxy, ihxz, ihyy, ihyz, ihzz)
                if (morse_idx == 1 and det_iv.hi < 0) or (morse_idx == 2 and det_iv.lo > 0):
                    chosen_rad = rad_try
                    certified_box = True
                    break
            if certified_box:
                break

        if not certified_box:
            raise RuntimeError(f"Failed to construct exact Krawczyk box for {case_id} root {idx}")

        roots_json.append(
            {
                "index": idx,
                "morse_index": morse_idx,
                "x0": [
                    str(x0_q[0].numerator),
                    str(x0_q[0].denominator),
                    str(x0_q[1].numerator),
                    str(x0_q[1].denominator),
                    str(x0_q[2].numerator),
                    str(x0_q[2].denominator),
                ],
                "radius": [str(chosen_rad.numerator), str(chosen_rad.denominator)],
                "Y": [
                    [str(Y_q[r][c].numerator), str(Y_q[r][c].denominator)]
                    for r in range(3)
                    for c in range(3)
                ],
            }
        )

    d_top = m2_cnt - m1_cnt
    cert = {
        "schema": "harmonic_krawczyk_cert_v1",
        "case_id": case_id,
        "degree": deg,
        "bezout_bound": N,
        "d_top": d_top,
        "n_real_claimed": n_r,
        "m1_claimed": m1_cnt,
        "m2_claimed": m2_cnt,
        "common_coeff_den": str(den_red),
        "monomials": [[a, b, c, str(num)] for a, b, c, num in monom_entries],
        "roots": roots_json,
    }
    # Immediate exact self-check via independent verifier module
    vhk.verify_certificate_dict(cert)
    return cert


# ============================================================================
# 5. Reproducible canonical initializers & full benchmark driver
# ============================================================================


def _poly_from_1d_roots(roots: Sequence[float]) -> Dict[int, float]:
    c = np.poly(roots)
    n = len(c)
    out: Dict[int, float] = {}
    for idx, val in enumerate(c):
        pow_t = n - idx
        out[pow_t] = float(val) / pow_t
    return out


def _cauchy_kowalewski_harmonic(
    f_xy: Dict[Tuple[int, int], float],
    g_xy: Dict[Tuple[int, int], float],
    max_deg: int,
) -> Dict[Tuple[int, int, int], float]:
    def lap2d(p: Dict[Tuple[int, int], float]) -> Dict[Tuple[int, int], float]:
        out: Dict[Tuple[int, int], float] = {}
        for (a, b), v in p.items():
            if a >= 2:
                out[(a - 2, b)] = out.get((a - 2, b), 0.0) + v * a * (a - 1)
            if b >= 2:
                out[(a, b - 2)] = out.get((a, b - 2), 0.0) + v * b * (b - 1)
        return {k: v for k, v in out.items() if abs(v) > 0.0}

    h: Dict[Tuple[int, int, int], float] = {}
    cur = dict(f_xy)
    m = 0
    while cur and 2 * m <= max_deg:
        fac = ((-1) ** m) / math.factorial(2 * m)
        for (a, b), v in cur.items():
            if a + b + 2 * m <= max_deg:
                h[(a, b, 2 * m)] = h.get((a, b, 2 * m), 0.0) + fac * v
        cur = lap2d(cur)
        m += 1
    cur = dict(g_xy)
    m = 0
    while cur and 2 * m + 1 <= max_deg:
        fac = ((-1) ** m) / math.factorial(2 * m + 1)
        for (a, b), v in cur.items():
            if a + b + 2 * m + 1 <= max_deg:
                h[(a, b, 2 * m + 1)] = h.get((a, b, 2 * m + 1), 0.0) + fac * v
        cur = lap2d(cur)
        m += 1
    return h


def _split_top_and_low(
    c_vec: np.ndarray,
    deg: int,
    monoms: Sequence[Tuple[int, int, int]],
    B_low: np.ndarray,
) -> Tuple[np.ndarray, np.ndarray]:
    c_top = np.zeros_like(c_vec)
    c_low = np.zeros_like(c_vec)
    for i, (a, b, c) in enumerate(monoms):
        tot = a + b + c
        if tot == deg:
            c_top[i] = c_vec[i]
        elif tot >= 1:
            c_low[i] = c_vec[i]
    norm_t = float(np.linalg.norm(c_top))
    if norm_t == 0.0:
        raise RuntimeError("Leading harmonic component is identically zero")
    c_top = c_top / norm_t
    c_low = c_low / norm_t
    p_low, *_ = np.linalg.lstsq(B_low, c_low, rcond=None)
    return c_top, p_low


def _make_ck_d6_start(
    sign_global: float,
    monoms: Sequence[Tuple[int, int, int]],
    monom_idx: Dict[Tuple[int, int, int], int],
    B_low: np.ndarray,
    rx: Sequence[float],
    ry: Sequence[float],
    g_xy: Dict[Tuple[int, int], float],
) -> Tuple[np.ndarray, np.ndarray]:
    px = _poly_from_1d_roots(rx)
    py = _poly_from_1d_roots(ry)
    f_xy: Dict[Tuple[int, int], float] = {(a, 0): v for a, v in px.items()}
    for b, v in py.items():
        f_xy[(0, b)] = f_xy.get((0, b), 0.0) + v
    h_ck = _cauchy_kowalewski_harmonic(f_xy, g_xy, 6)
    c_vec = np.zeros(len(monoms), dtype=np.float64)
    for k, v in h_ck.items():
        if k in monom_idx:
            c_vec[monom_idx[k]] = sign_global * v
    return _split_top_and_low(c_vec, 6, monoms, B_low)


def _make_icosahedral_d6_top(
    monoms: Sequence[Tuple[int, int, int]],
    monom_idx: Dict[Tuple[int, int, int], int],
) -> np.ndarray:
    """Exact icosahedral sextic spherical harmonic (d_top = +11):
    16 z^6 - 120 z^4(x^2+y^2) + 90 z^2(x^2+y^2)^2 - 5(x^2+y^2)^3
      + 42 z(x^5 - 10 x^3 y^2 + 5 x y^4).
    """
    ico_terms = {
        (0, 0, 6): 16,
        (2, 0, 4): -120,
        (0, 2, 4): -120,
        (4, 0, 2): 90,
        (2, 2, 2): 180,
        (0, 4, 2): 90,
        (6, 0, 0): -5,
        (4, 2, 0): -15,
        (2, 4, 0): -15,
        (0, 6, 0): -5,
        (5, 0, 1): 42,
        (3, 2, 1): -420,
        (1, 4, 1): 210,
    }
    c_ico = np.zeros(len(monoms), dtype=np.float64)
    for k, v in ico_terms.items():
        c_ico[monom_idx[k]] = float(v)
    c_ico /= float(np.linalg.norm(c_ico))
    return c_ico


def _find_generic_d6_starts(
    target_d_top: int,
    deg: int,
    B_top: np.ndarray,
    B_low: np.ndarray,
    derivs: Dict[str, Tuple[np.ndarray, np.ndarray, np.ndarray]],
    rng_seed: int,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    rng = np.random.default_rng(rng_seed)
    N = (deg - 1) ** 3
    for trial in range(80):
        w = rng.normal(size=B_top.shape[1])
        c_top = B_top @ w
        c_top /= float(np.linalg.norm(c_top))
        p_probe = 0.5 * rng.normal(size=B_low.shape[1])
        rt = total_degree_homotopy(c_top + B_low @ p_probe, deg, derivs, seed=rng_seed + trial)
        if len(rt) == N:
            _, _, m1, m2 = classify_roots(c_top + B_low @ p_probe, rt, deg, derivs)
            if m2 - m1 == target_d_top:
                return c_top, p_probe, rt
    raise RuntimeError(f"Failed to find generic deg={deg} leading harmonic with d_top={target_d_top}")


def run_benchmark_suite(
    out_dir: pathlib.Path,
    cases: Sequence[str],
    budget_d5: float,
    budget_d6: float,
) -> dict:
    out_dir.mkdir(parents=True, exist_ok=True)
    t_suite = time.perf_counter()
    summary_records: List[dict] = []

    if "d5_deg0_c1" in cases:
        deg5 = 5
        m5, mi5, bas5, d5, Bl5, Bt5, Wg5, Eg5 = build_basis_matrices(deg5)
        rng5 = np.random.default_rng(101)
        best_res5: Optional[dict] = None
        for s_idx, seed_s in enumerate((1, 2)):
            c_top5 = Bt5 @ rng5.normal(size=Bt5.shape[1])
            c_top5 /= float(np.linalg.norm(c_top5))
            p0_5 = 0.5 * rng5.normal(size=Bl5.shape[1])
            res = run_harmonic_lp(
                c_top5,
                p0_5,
                deg5,
                d5,
                Bl5,
                Wg5,
                Eg5,
                max_time=budget_d5 / 2.0,
                seed=seed_s,
                label=f"d5_deg0_s{s_idx}",
            )
            if res is not None and (best_res5 is None or res["n_real"] > best_res5["n_real"]):
                best_res5 = res
        if best_res5 is None:
            raise RuntimeError("d5_deg0_c1 failed on all starts")
        cert5 = build_krawczyk_certificate(
            "d5_deg0_c1", deg5, best_res5["c_best"], best_res5["Z_best"], m5, bas5, d5
        )
        cert_path = out_dir / "d5_deg0_c1.json"
        cert_path.write_text(json.dumps(cert5, indent=2) + "\n", encoding="utf-8")
        summary_records.append(
            {
                "case_id": "d5_deg0_c1",
                "degree": 5,
                "bezout_bound": 64,
                "d_top": cert5["d_top"],
                "n_real_certified": cert5["n_real_claimed"],
                "m1_certified": cert5["m1_claimed"],
                "m2_certified": cert5["m2_claimed"],
                "best_start_label": best_res5["label"],
                "elapsed_s": round(best_res5["elapsed_s"], 3),
                "certificate_file": cert_path.name,
            }
        )

    d6_cases = [c for c in cases if c.startswith("d6_")]
    if d6_cases:
        deg6 = 6
        m6, mi6, bas6, d6, Bl6, Bt6, Wg6, Eg6 = build_basis_matrices(deg6)

        if "d6_deg_plus1_c1" in d6_cases:
            # Start 0: generic random d_top = +1; Start 1: negated CK grid (d_top = +1) with shifted roots
            c_top_g, p0_g, Z0_g = _find_generic_d6_starts(+1, deg6, Bt6, Bl6, d6, rng_seed=2026)
            c_top_ck, p0_ck = _make_ck_d6_start(
                -1.0,
                m6,
                mi6,
                Bl6,
                rx=[-2.05, -0.95, 0.05, 1.05, 1.95],
                ry=[-1.90, -1.05, -0.05, 0.95, 2.05],
                g_xy={(1, 0): 0.06, (0, 1): -0.05, (2, 1): 0.03, (0, 2): -0.02},
            )
            starts_p1 = [
                ("d6_plus1_gen", c_top_g, p0_g, 11, Z0_g),
                ("d6_plus1_ck", c_top_ck, p0_ck, 12, None),
            ]
            best_p1: Optional[dict] = None
            for lbl, ct, p0, sd, zi in starts_p1:
                res = run_harmonic_lp(
                    ct, p0, deg6, d6, Bl6, Wg6, Eg6, max_time=budget_d6 / 2.0, seed=sd, label=lbl, Z_init=zi
                )
                if res is not None and res["d_top"] == 1:
                    if best_p1 is None or res["n_real"] > best_p1["n_real"]:
                        best_p1 = res
            if best_p1 is None:
                raise RuntimeError("d6_deg_plus1_c1 failed on all starts")
            cert_p1 = build_krawczyk_certificate(
                "d6_deg_plus1_c1", deg6, best_p1["c_best"], best_p1["Z_best"], m6, bas6, d6
            )
            cert_path = out_dir / "d6_deg_plus1_c1.json"
            cert_path.write_text(json.dumps(cert_p1, indent=2) + "\n", encoding="utf-8")
            summary_records.append(
                {
                    "case_id": "d6_deg_plus1_c1",
                    "degree": 6,
                    "bezout_bound": 125,
                    "d_top": cert_p1["d_top"],
                    "n_real_certified": cert_p1["n_real_claimed"],
                    "m1_certified": cert_p1["m1_claimed"],
                    "m2_certified": cert_p1["m2_claimed"],
                    "best_start_label": best_p1["label"],
                    "elapsed_s": round(best_p1["elapsed_s"], 3),
                    "certificate_file": cert_path.name,
                }
            )

        if "d6_deg_minus1_c1" in d6_cases:
            # Start 0: generic random d_top = -1; Start 1: CK grid (d_top = -1, starts at 25/125 real!)
            c_top_gm, p0_gm, Z0_gm = _find_generic_d6_starts(-1, deg6, Bt6, Bl6, d6, rng_seed=3037)
            c_top_ckm, p0_ckm = _make_ck_d6_start(
                +1.0,
                m6,
                mi6,
                Bl6,
                rx=[-2.0, -1.0, 0.0, 1.0, 2.0],
                ry=[-2.1, -0.9, 0.1, 1.1, 1.9],
                g_xy={(1, 0): 0.05, (0, 1): -0.04, (2, 1): 0.02, (0, 2): -0.03},
            )
            starts_m1 = [
                ("d6_minus1_gen", c_top_gm, p0_gm, 21, Z0_gm),
                ("d6_minus1_ck", c_top_ckm, p0_ckm, 22, None),
            ]
            best_m1: Optional[dict] = None
            for lbl, ct, p0, sd, zi in starts_m1:
                res = run_harmonic_lp(
                    ct, p0, deg6, d6, Bl6, Wg6, Eg6, max_time=budget_d6 / 2.0, seed=sd, label=lbl, Z_init=zi
                )
                if res is not None and res["d_top"] == -1:
                    if best_m1 is None or res["n_real"] > best_m1["n_real"]:
                        best_m1 = res
            if best_m1 is None:
                raise RuntimeError("d6_deg_minus1_c1 failed on all starts")
            cert_m1 = build_krawczyk_certificate(
                "d6_deg_minus1_c1", deg6, best_m1["c_best"], best_m1["Z_best"], m6, bas6, d6
            )
            cert_path = out_dir / "d6_deg_minus1_c1.json"
            cert_path.write_text(json.dumps(cert_m1, indent=2) + "\n", encoding="utf-8")
            summary_records.append(
                {
                    "case_id": "d6_deg_minus1_c1",
                    "degree": 6,
                    "bezout_bound": 125,
                    "d_top": cert_m1["d_top"],
                    "n_real_certified": cert_m1["n_real_claimed"],
                    "m1_certified": cert_m1["m1_claimed"],
                    "m2_certified": cert_m1["m2_claimed"],
                    "best_start_label": best_m1["label"],
                    "elapsed_s": round(best_m1["elapsed_s"], 3),
                    "certificate_file": cert_path.name,
                }
            )

        if "d6_ico_plus11_c1" in d6_cases:
            c_ico = _make_icosahedral_d6_top(m6, mi6)
            rng_ico = np.random.default_rng(4049)
            best_ico: Optional[dict] = None
            for s_idx, sd in enumerate((31, 32)):
                p0_ico = 0.5 * rng_ico.normal(size=Bl6.shape[1])
                res = run_harmonic_lp(
                    c_ico,
                    p0_ico,
                    deg6,
                    d6,
                    Bl6,
                    Wg6,
                    Eg6,
                    max_time=budget_d6 / 2.0,
                    seed=sd,
                    label=f"d6_ico_plus11_s{s_idx}",
                )
                if res is not None and res["d_top"] == 11:
                    if best_ico is None or res["n_real"] > best_ico["n_real"]:
                        best_ico = res
            if best_ico is None:
                raise RuntimeError("d6_ico_plus11_c1 failed on all starts")
            cert_ico = build_krawczyk_certificate(
                "d6_ico_plus11_c1", deg6, best_ico["c_best"], best_ico["Z_best"], m6, bas6, d6
            )
            cert_path = out_dir / "d6_ico_plus11_c1.json"
            cert_path.write_text(json.dumps(cert_ico, indent=2) + "\n", encoding="utf-8")
            summary_records.append(
                {
                    "case_id": "d6_ico_plus11_c1",
                    "degree": 6,
                    "bezout_bound": 125,
                    "d_top": cert_ico["d_top"],
                    "n_real_certified": cert_ico["n_real_claimed"],
                    "m1_certified": cert_ico["m1_claimed"],
                    "m2_certified": cert_ico["m2_claimed"],
                    "best_start_label": best_ico["label"],
                    "elapsed_s": round(best_ico["elapsed_s"], 3),
                    "certificate_file": cert_path.name,
                }
            )

    summary = {
        "schema": "harmonic_lp_experiment_summary_v1",
        "total_elapsed_s": round(time.perf_counter() - t_suite, 3),
        "cases": summary_records,
    }
    (out_dir / "experiment_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    return summary


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Run 4-adaptation C1 harmonic sensitivity-LP solver and export exact Krawczyk certificates."
    )
    parser.add_argument(
        "--out-dir",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent.parent / "certificates",
        help="Directory for exported exact certificates and experiment_summary.json",
    )
    parser.add_argument(
        "--cases",
        nargs="+",
        default=["d5_deg0_c1", "d6_deg_plus1_c1", "d6_deg_minus1_c1", "d6_ico_plus11_c1"],
        choices=["d5_deg0_c1", "d6_deg_plus1_c1", "d6_deg_minus1_c1", "d6_ico_plus11_c1"],
    )
    parser.add_argument("--budget-d5", type=float, default=16.0)
    parser.add_argument("--budget-d6", type=float, default=42.0)
    args = parser.parse_args(argv[1:])

    summary = run_benchmark_suite(args.out_dir, args.cases, args.budget_d5, args.budget_d6)
    print("\n=== CERTIFIED EXPERIMENT SUMMARY ===")
    for rec in summary["cases"]:
        print(
            f"  {rec['case_id']:18s}: deg={rec['degree']} N_real={rec['n_real_certified']:3d}/{rec['bezout_bound']:3d} "
            f"m1={rec['m1_certified']:2d} m2={rec['m2_certified']:2d} d_top={rec['d_top']:+3d} "
            f"({rec['best_start_label']}, {rec['elapsed_s']:.2f}s)"
        )
    print(f"Total elapsed: {summary['total_elapsed_s']:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
