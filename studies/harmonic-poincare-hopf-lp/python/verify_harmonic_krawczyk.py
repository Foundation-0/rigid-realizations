"""Independent pure-stdlib exact rational Krawczyk & Poincare-Hopf certifier
for 3D harmonic polynomial gradient equilibria (grad h = 0, Delta h = 0).

Zero floating-point arithmetic, zero third-party dependencies, zero bare `assert`s.
Passes under `-I -B`, `-I -O -B`, and `-I -B -W error` with exact parity.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
import pathlib
import sys
import time
from typing import Dict, List, Sequence, Tuple


class VerificationError(ValueError):
    """Raised whenever any exact algebraic, topological, or Krawczyk check fails."""


@dataclass(frozen=True)
class QInterval:
    """Closed exact rational interval [lo, hi] with lo <= hi."""

    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise VerificationError(f"Invalid interval: {self.lo} > {self.hi}")

    @staticmethod
    def point(val: Fraction) -> "QInterval":
        return QInterval(val, val)

    def add(self, other: "QInterval") -> "QInterval":
        return QInterval(self.lo + other.lo, self.hi + other.hi)

    def sub(self, other: "QInterval") -> "QInterval":
        return QInterval(self.lo - other.hi, self.hi - other.lo)

    def scale(self, c: Fraction) -> "QInterval":
        if c >= 0:
            return QInterval(self.lo * c, self.hi * c)
        return QInterval(self.hi * c, self.lo * c)

    def mul(self, other: "QInterval") -> "QInterval":
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        return QInterval(min(p1, p2, p3, p4), max(p1, p2, p3, p4))

    def pow_nat(self, exp: int) -> "QInterval":
        if exp < 0:
            raise VerificationError(f"Negative exponent: {exp}")
        if exp == 0:
            return QInterval(Fraction(1), Fraction(1))
        if exp == 1:
            return self
        if exp % 2 == 1:
            # Odd power is strictly monotone on Q
            return QInterval(self.lo ** exp, self.hi ** exp)
        # Even power >= 2
        if self.lo >= 0:
            return QInterval(self.lo ** exp, self.hi ** exp)
        if self.hi <= 0:
            return QInterval(self.hi ** exp, self.lo ** exp)
        return QInterval(Fraction(0), max(self.lo ** exp, self.hi ** exp))

    def abs_max(self) -> Fraction:
        return max(abs(self.lo), abs(self.hi))


def parse_exact_int(raw: object, label: str) -> int:
    if isinstance(raw, bool):
        raise VerificationError(f"{label}: boolean not allowed as integer")
    if isinstance(raw, int):
        return raw
    if isinstance(raw, str):
        s = raw.strip()
        if not s:
            raise VerificationError(f"{label}: empty integer string")
        try:
            return int(s, 10)
        except ValueError as exc:
            raise VerificationError(f"{label}: invalid integer '{raw}'") from exc
    raise VerificationError(f"{label}: expected int or base-10 string")


def parse_exact_fraction(num_raw: object, den_raw: object, label: str) -> Fraction:
    num = parse_exact_int(num_raw, f"{label}.num")
    den = parse_exact_int(den_raw, f"{label}.den")
    if den <= 0:
        raise VerificationError(f"{label}: denominator must be strictly positive, got {den}")
    return Fraction(num, den)


def verify_harmonic_exact(
    monomials: Dict[Tuple[int, int, int], Fraction], degree: int
) -> None:
    """Verify Delta h(x, y, z) == 0 identically across all monomials and degree-d leading part is nonzero."""
    has_top_degree = False
    lap: Dict[Tuple[int, int, int], Fraction] = {}
    for (a, b, c), coeff in monomials.items():
        tot = a + b + c
        if a < 0 or b < 0 or c < 0 or tot == 0 or tot > degree:
            raise VerificationError(f"Invalid monomial exponent {(a, b, c)} for degree {degree}")
        if tot == degree and coeff != 0:
            has_top_degree = True
        if a >= 2:
            k = (a - 2, b, c)
            lap[k] = lap.get(k, Fraction(0)) + coeff * (a * (a - 1))
        if b >= 2:
            k = (a, b - 2, c)
            lap[k] = lap.get(k, Fraction(0)) + coeff * (b * (b - 1))
        if c >= 2:
            k = (a, b, c - 2)
            lap[k] = lap.get(k, Fraction(0)) + coeff * (c * (c - 1))

    if not has_top_degree:
        raise VerificationError(f"Polynomial has vanishing leading degree-{degree} part")
    for key, val in lap.items():
        if val != 0:
            raise VerificationError(f"Polynomial is NOT harmonic: Laplacian coeff at {key} is {val}")


def eval_grad_point(
    monomials: Sequence[Tuple[int, int, int, Fraction]],
    x: Fraction,
    y: Fraction,
    z: Fraction,
    degree: int,
) -> Tuple[Fraction, Fraction, Fraction]:
    xp = [Fraction(1)]
    yp = [Fraction(1)]
    zp = [Fraction(1)]
    for _ in range(degree):
        xp.append(xp[-1] * x)
        yp.append(yp[-1] * y)
        zp.append(zp[-1] * z)
    fx = Fraction(0)
    fy = Fraction(0)
    fz = Fraction(0)
    for a, b, c, coeff in monomials:
        if a >= 1:
            fx += coeff * a * xp[a - 1] * yp[b] * zp[c]
        if b >= 1:
            fy += coeff * b * xp[a] * yp[b - 1] * zp[c]
        if c >= 1:
            fz += coeff * c * xp[a] * yp[b] * zp[c - 1]
    return fx, fy, fz


def eval_hess_point(
    monomials: Sequence[Tuple[int, int, int, Fraction]],
    x: Fraction,
    y: Fraction,
    z: Fraction,
    degree: int,
) -> Tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]:
    """Return exact (hxx, hxy, hxz, hyy, hyz, hzz) at (x, y, z)."""
    xp = [Fraction(1)]
    yp = [Fraction(1)]
    zp = [Fraction(1)]
    for _ in range(degree):
        xp.append(xp[-1] * x)
        yp.append(yp[-1] * y)
        zp.append(zp[-1] * z)
    hxx = hxy = hxz = hyy = hyz = hzz = Fraction(0)
    for a, b, c, coeff in monomials:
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
    return hxx, hxy, hxz, hyy, hyz, hzz


def eval_hess_interval(
    monomials: Sequence[Tuple[int, int, int, Fraction]],
    ix: QInterval,
    iy: QInterval,
    iz: QInterval,
    degree: int,
) -> Tuple[QInterval, QInterval, QInterval, QInterval, QInterval, QInterval]:
    """Sound exact rational interval enclosure of (hxx, hxy, hxz, hyy, hyz, hzz) on [ix] x [iy] x [iz]."""
    xp = [ix.pow_nat(k) for k in range(degree + 1)]
    yp = [iy.pow_nat(k) for k in range(degree + 1)]
    zp = [iz.pow_nat(k) for k in range(degree + 1)]
    zero = QInterval.point(Fraction(0))
    hxx = hxy = hxz = hyy = hyz = hzz = zero
    for a, b, c, coeff in monomials:
        if a >= 2:
            t = xp[a - 2].mul(yp[b]).mul(zp[c]).scale(coeff * (a * (a - 1)))
            hxx = hxx.add(t)
        if a >= 1 and b >= 1:
            t = xp[a - 1].mul(yp[b - 1]).mul(zp[c]).scale(coeff * (a * b))
            hxy = hxy.add(t)
        if a >= 1 and c >= 1:
            t = xp[a - 1].mul(yp[b]).mul(zp[c - 1]).scale(coeff * (a * c))
            hxz = hxz.add(t)
        if b >= 2:
            t = xp[a].mul(yp[b - 2]).mul(zp[c]).scale(coeff * (b * (b - 1)))
            hyy = hyy.add(t)
        if b >= 1 and c >= 1:
            t = xp[a].mul(yp[b - 1]).mul(zp[c - 1]).scale(coeff * (b * c))
            hyz = hyz.add(t)
        if c >= 2:
            t = xp[a].mul(yp[b]).mul(zp[c - 2]).scale(coeff * (c * (c - 1)))
            hzz = hzz.add(t)
    return hxx, hxy, hxz, hyy, hyz, hzz


def det3_exact(M: Sequence[Sequence[Fraction]]) -> Fraction:
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def det3_sym_interval(
    a: QInterval,
    d: QInterval,
    e: QInterval,
    b: QInterval,
    f: QInterval,
    c: QInterval,
) -> QInterval:
    """Exact interval enclosure of det([[a, d, e], [d, b, f], [e, f, c]]).
    Uses cofactor expansion along row 0: a*(b*c - f*f) - d*(d*c - f*e) + e*(d*f - b*e)."""
    t0 = a.mul(b.mul(c).sub(f.pow_nat(2)))
    t1 = d.mul(d.mul(c).sub(f.mul(e)))
    t2 = e.mul(d.mul(f).sub(b.mul(e)))
    return t0.sub(t1).add(t2)


def verify_certificate_dict(data: dict) -> dict:
    """Verify a parsed JSON certificate dictionary with zero floating point.
    Returns summary dict on pass; raises VerificationError on any failure."""
    if not isinstance(data, dict):
        raise VerificationError("Top-level JSON must be an object")
    if data.get("schema") != "harmonic_krawczyk_cert_v1":
        raise VerificationError(f"Unsupported schema: {data.get('schema')}")

    degree = parse_exact_int(data.get("degree"), "degree")
    if degree < 2 or degree > 12:
        raise VerificationError(f"Unsupported degree: {degree}")
    bezout_expected = (degree - 1) ** 3
    bezout_claimed = parse_exact_int(data.get("bezout_bound"), "bezout_bound")
    if bezout_claimed != bezout_expected:
        raise VerificationError(f"bezout_bound mismatch: {bezout_claimed} != {bezout_expected}")

    parse_exact_int(data.get("d_top"), "d_top")  # kept for schema compatibility; not a degree computation
    n_real_claimed = parse_exact_int(data.get("n_real_claimed"), "n_real_claimed")
    m1_claimed = parse_exact_int(data.get("m1_claimed"), "m1_claimed")
    m2_claimed = parse_exact_int(data.get("m2_claimed"), "m2_claimed")
    common_den = parse_exact_int(data.get("common_coeff_den"), "common_coeff_den")
    if common_den <= 0:
        raise VerificationError(f"common_coeff_den must be > 0, got {common_den}")

    raw_monoms = data.get("monomials")
    if not isinstance(raw_monoms, list) or not raw_monoms:
        raise VerificationError("monomials must be a non-empty list")

    monom_map: Dict[Tuple[int, int, int], Fraction] = {}
    monom_list: List[Tuple[int, int, int, Fraction]] = []
    for idx, entry in enumerate(raw_monoms):
        if not isinstance(entry, list) or len(entry) != 4:
            raise VerificationError(f"monomials[{idx}] must have 4 elements [a, b, c, num]")
        a = parse_exact_int(entry[0], f"monomials[{idx}].a")
        b = parse_exact_int(entry[1], f"monomials[{idx}].b")
        c = parse_exact_int(entry[2], f"monomials[{idx}].c")
        num = parse_exact_int(entry[3], f"monomials[{idx}].num")
        key = (a, b, c)
        if key in monom_map:
            raise VerificationError(f"Duplicate monomial {key}")
        frac = Fraction(num, common_den)
        monom_map[key] = frac
        if frac != 0:
            monom_list.append((a, b, c, frac))

    # 1. Exact harmonicity check: Delta h == 0 identically!
    verify_harmonic_exact(monom_map, degree)

    raw_roots = data.get("roots")
    if not isinstance(raw_roots, list):
        raise VerificationError("roots must be a list")
    if len(raw_roots) != n_real_claimed:
        raise VerificationError(f"roots count {len(raw_roots)} != n_real_claimed {n_real_claimed}")
    if n_real_claimed > bezout_expected:
        raise VerificationError(f"n_real_claimed {n_real_claimed} exceeds Bezout bound {bezout_expected}")

    centers: List[Tuple[Fraction, Fraction, Fraction]] = []
    radii: List[Fraction] = []
    m1_cert = 0
    m2_cert = 0
    max_q = Fraction(0)
    max_k_ratio = Fraction(0)

    for idx, rdata in enumerate(raw_roots):
        if not isinstance(rdata, dict):
            raise VerificationError(f"roots[{idx}] must be an object")
        m_idx = parse_exact_int(rdata.get("morse_index"), f"roots[{idx}].morse_index")
        if m_idx not in (1, 2):
            raise VerificationError(f"roots[{idx}]: harmonic saddle must have morse_index in {{1,2}}, got {m_idx}")

        x0_raw = rdata.get("x0")
        if not isinstance(x0_raw, list) or len(x0_raw) != 6:
            raise VerificationError(f"roots[{idx}].x0 must have 6 entries")
        x0 = parse_exact_fraction(x0_raw[0], x0_raw[1], f"roots[{idx}].x0.x")
        y0 = parse_exact_fraction(x0_raw[2], x0_raw[3], f"roots[{idx}].x0.y")
        z0 = parse_exact_fraction(x0_raw[4], x0_raw[5], f"roots[{idx}].x0.z")

        rad_raw = rdata.get("radius")
        if not isinstance(rad_raw, list) or len(rad_raw) != 2:
            raise VerificationError(f"roots[{idx}].radius must have 2 entries")
        rad = parse_exact_fraction(rad_raw[0], rad_raw[1], f"roots[{idx}].radius")
        if rad <= 0:
            raise VerificationError(f"roots[{idx}]: radius must be > 0, got {rad}")

        Y_raw = rdata.get("Y")
        if not isinstance(Y_raw, list) or len(Y_raw) != 9:
            raise VerificationError(f"roots[{idx}].Y must have 9 entries")
        Y_flat: List[Fraction] = []
        for k, pair in enumerate(Y_raw):
            if not isinstance(pair, list) or len(pair) != 2:
                raise VerificationError(f"roots[{idx}].Y[{k}] must be [num, den]")
            Y_flat.append(parse_exact_fraction(pair[0], pair[1], f"roots[{idx}].Y[{k}]"))
        Y = [Y_flat[0:3], Y_flat[3:6], Y_flat[6:9]]

        # 2. Exact nonsingularity of preconditioner Y (det Y != 0)
        if det3_exact(Y) == 0:
            raise VerificationError(f"roots[{idx}]: preconditioner Y is singular (det Y == 0)")

        # 3. Exact residual ||Y F(x0)||_inf
        fx0, fy0, fz0 = eval_grad_point(monom_list, x0, y0, z0, degree)
        yf0 = Y[0][0] * fx0 + Y[0][1] * fy0 + Y[0][2] * fz0
        yf1 = Y[1][0] * fx0 + Y[1][1] * fy0 + Y[1][2] * fz0
        yf2 = Y[2][0] * fx0 + Y[2][1] * fy0 + Y[2][2] * fz0
        res_inf = max(abs(yf0), abs(yf1), abs(yf2))

        # 4. Exact tracelessness at x0
        hxx0, _, _, hyy0, _, hzz0 = eval_hess_point(monom_list, x0, y0, z0, degree)
        if hxx0 + hyy0 + hzz0 != 0:
            raise VerificationError(f"roots[{idx}]: Hessian trace at x0 is nonzero: {hxx0 + hyy0 + hzz0}")

        # 5. Exact interval enclosure of Hessian H(B_inf(x0, rad))
        ix = QInterval(x0 - rad, x0 + rad)
        iy = QInterval(y0 - rad, y0 + rad)
        iz = QInterval(z0 - rad, z0 + rad)
        ihxx, ihxy, ihxz, ihyy, ihyz, ihzz = eval_hess_interval(monom_list, ix, iy, iz, degree)
        H_int = [
            [ihxx, ihxy, ihxz],
            [ihxy, ihyy, ihyz],
            [ihxz, ihyz, ihzz],
        ]

        # 6. Exact induced l_inf norm bound q = ||I - Y H(B)||_inf < 1
        q_i = Fraction(0)
        for row in range(3):
            row_sum = Fraction(0)
            for col in range(3):
                acc = QInterval.point(Fraction(1) if row == col else Fraction(0))
                for k in range(3):
                    acc = acc.sub(H_int[k][col].scale(Y[row][k]))
                row_sum += acc.abs_max()
            if row_sum > q_i:
                q_i = row_sum

        if q_i >= 1:
            raise VerificationError(f"roots[{idx}]: Krawczyk contraction failed: q = {float(q_i):.6g} >= 1")

        # 7. Exact Krawczyk self-map condition: ||Y F(x0)||_inf + q * r < r
        lhs = res_inf + q_i * rad
        if lhs >= rad:
            raise VerificationError(
                f"roots[{idx}]: Krawczyk box self-map failed: ||YF(x0)||_inf + q*r >= r "
                f"({float(lhs):.6e} >= {float(rad):.6e})"
            )
        k_ratio = lhs / rad
        if q_i > max_q:
            max_q = q_i
        if k_ratio > max_k_ratio:
            max_k_ratio = k_ratio

        # 8. Exact interval determinant sign enclosure -> certified Morse index 1 or 2
        det_iv = det3_sym_interval(ihxx, ihxy, ihxz, ihyy, ihyz, ihzz)
        if m_idx == 1:
            if det_iv.hi >= 0:
                raise VerificationError(
                    f"roots[{idx}]: claimed index 1 requires det H(B) < 0, got [{float(det_iv.lo):.3e}, {float(det_iv.hi):.3e}]"
                )
            m1_cert += 1
        else:
            if det_iv.lo <= 0:
                raise VerificationError(
                    f"roots[{idx}]: claimed index 2 requires det H(B) > 0, got [{float(det_iv.lo):.3e}, {float(det_iv.hi):.3e}]"
                )
            m2_cert += 1

        centers.append((x0, y0, z0))
        radii.append(rad)

    # 9. Pairwise strict box disjointness: ||x0_i - x0_j||_inf > r_i + r_j
    n = len(centers)
    for i in range(n):
        xi, yi, zi = centers[i]
        ri = radii[i]
        for j in range(i + 1, n):
            xj, yj, zj = centers[j]
            dist_inf = max(abs(xi - xj), abs(yi - yj), abs(zi - zj))
            if dist_inf <= ri + radii[j]:
                raise VerificationError(
                    f"Boxes {i} and {j} are not strictly disjoint: "
                    f"||x_i - x_j||_inf = {float(dist_inf):.6e} <= r_i + r_j = {float(ri + radii[j]):.6e}"
                )

    # 10. Exact Poincare-Hopf ledger check
    if m1_cert != m1_claimed or m2_cert != m2_claimed:
        raise VerificationError(
            f"Morse count mismatch: certified (m1={m1_cert}, m2={m2_cert}) != claimed ({m1_claimed}, {m2_claimed})"
        )
    if m1_cert + m2_cert != n_real_claimed:
        raise VerificationError(f"m1 + m2 != n_real_claimed ({m1_cert}+{m2_cert} != {n_real_claimed})")
    # d_top is m2 - m1 of the certified set. It is not an independently computed
    # topological degree, so no ledger equality is asserted here.

    return {
        "case_id": str(data.get("case_id", "")),
        "degree": degree,
        "bezout_bound": bezout_expected,
        "d_top": m2_cert - m1_cert,
        "n_real": n_real_claimed,
        "m1": m1_cert,
        "m2": m2_cert,
        "max_q": max_q,
        "max_k_ratio": max_k_ratio,
    }


def verify_certificate_file(path: pathlib.Path) -> dict:
    try:
        raw = path.read_text(encoding="utf-8")
        data = json.loads(raw)
    except Exception as exc:
        raise VerificationError(f"Failed to read/parse {path}: {exc}") from exc
    return verify_certificate_dict(data)


def main(argv: Sequence[str]) -> int:
    if len(argv) < 2:
        sys.stderr.write("Usage: verify_harmonic_krawczyk.py <cert1.json> [cert2.json ...]\n")
        return 2
    t0 = time.perf_counter()
    for p_str in argv[1:]:
        p = pathlib.Path(p_str)
        ts = time.perf_counter()
        res = verify_certificate_file(p)
        dt = time.perf_counter() - ts
        print(
            f"PASS {p.name}: deg={res['degree']} N_real={res['n_real']}/{res['bezout_bound']} "
            f"m1={res['m1']} m2={res['m2']} d_top={res['d_top']:+d} "
            f"max_q={float(res['max_q']):.3e} max_K_ratio={float(res['max_k_ratio']):.3e} ({dt:.3f}s)"
        )
    print(f"ALL_VERIFIED_EXACT count={len(argv) - 1} elapsed={time.perf_counter() - t0:.3f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
