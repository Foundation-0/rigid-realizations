"""Independent sweep oracle. Interpolate the Rodrigues residual and bisect."""
from fractions import Fraction as Q

A, B, C = (1, 0), (Q(3, 5), Q(4, 5)), (Q(-33, 65), Q(56, 65))
DRIVE, GRID = 128, 16384


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def rotate(u, t, v):
    """Numerator of R_u(t) v for planar u, v."""
    w = 2 * t * t * dot(u, v)
    x, y = ((1 - t * t) * a + w * b for a, b in zip(v, u))
    return x, y, 2 * t * (u[0] * v[1] - u[1] * v[0])


def polynomial(d, b):
    first = rotate(B, -b, A)

    def residual(z):
        c = b * z
        product = dot(first, rotate(C, c, d))
        return ((1 + b * b) * (1 + c * c) * dot(A, d) - product) / (2 * b * b)

    low, zero, high = map(residual, (-1, 0, 1))
    return (high + low) / 2 - zero, (high - low) / 2, zero


def bracket(a, h, p, side):
    def f(x):
        return (a * x + h) * x + p

    def derivative(x):
        return 2 * a * x + h

    lo, hi = (-4 * GRID, 0) if side < 0 else (0, 4 * GRID)
    if side * f(Q(lo, GRID)) <= 0 or side * f(Q(hi, GRID)) >= 0:
        raise ValueError("starting bracket")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if side * f(Q(mid, GRID)) >= 0:
            lo = mid
        else:
            hi = mid
    m, r = Q(lo, GRID), Q(2, GRID)
    y = 1 / derivative(m)
    norm = max(abs(1 - y * derivative(x)) for x in (m - r, m + r))
    slack = r - abs(y * f(m)) - norm * r
    if side * m <= r or slack <= 0:
        raise ValueError("Krawczyk inclusion")
    margin = slack * abs(derivative(m)) * 65**2 * DRIVE**2 * GRID**2
    if margin.denominator != 1:
        raise ValueError("unexpected scale")
    return lo, margin.numerator


def main():
    for label, d in (("K", (Q(-5, 13), Q(-12, 13))), ("G", (0, -1))):
        for n in range(-DRIVE // 2, DRIVE // 2 + 1):
            if n:
                g = polynomial(d, Q(n, DRIVE))
                print(label, n, *bracket(*g, -1), *bracket(*g, 1))


if __name__ == "__main__":
    main()
