#!/usr/bin/env python3
"""Rational, uniform contraction test for every length of the coupled chain.

The input comprises 64 centers for each support shape, in units of 10^-20.
No Newton code or candidate generator is imported. See PROOF.md for the
polynomial bounds that cover the full continuum of scales and offsets.
"""
import argparse
from fractions import Fraction as F
from pathlib import Path
import sys


def require(test, msg):
    if not test:
        raise ValueError(msg)


def inverse_norm(mat):
    n = len(mat)
    rows = [list(map(F, row)) + [F(i == j) for j in range(n)] for i, row in enumerate(mat)]
    for k in range(n):
        i = max(range(k, n), key=lambda j: abs(rows[j][k]))
        rows[i], rows[k] = rows[k], rows[i]
        pivot = rows[k][k]
        require(pivot != 0, 'singular Jacobian')
        rows[k] = [z/pivot for z in rows[k]]
        for j in range(n):
            if j != k and rows[j][k]:
                v = rows[j][k]
                rows[j] = [z-v*w for z, w in zip(rows[j], rows[k])]
    return max(sum(map(abs, row[n:])) for row in rows)


def dp(a, b):
    return sum(x*y for x, y in zip(a, b))


def scale(v, k):
    return [k*x for x in v]


def zero_system(y, sign):
    """Evaluate F at s=0,h=0 and its derivative w.r.t. (a,b,c,d)."""
    a, b, c, d = [y[i:i+3] for i in (0, 3, 6, 9)]
    e = [xi-yi for xi, yi in zip(b, a)]
    o = [0, 0, 0]
    u, v = [0, 0, 2], [0, 200, 0]
    p, q = [4*sign, 0, 3*sign], [-63, 100, 84]
    f = [dp(a, a)-1, dp(a, u), dp(b, b)-1, dp(b, v), dp(e, e)-2,
         dp(c, c)-1, dp(d, d)-1, dp(c, e), dp(d, e), dp(c, d), dp(c, p), dp(d, q)]
    j = [scale(a, 2)+o+o+o, u+o+o+o, o+scale(b, 2)+o+o, o+v+o+o,
         scale(e, -2)+scale(e, 2)+o+o, o+o+scale(c, 2)+o, o+o+o+scale(d, 2),
         scale(c, -1)+c+e+o, scale(d, -1)+d+o+e, o+o+d+c, o+o+p+o, o+o+o+q]
    return max(map(abs, f)), inverse_norm(j)


def verify(path, sign, t):
    r = F(1, 10**9)
    rows = [[int(w) for w in row.split()] for row in path.read_text().splitlines()]
    require(len(rows) == 64 and all(len(row) == 12 for row in rows), 'wrong data dimensions')
    grid = 10**20
    sep = min(max(abs(a-b) for a, b in zip(y, z))
              for i, y in enumerate(rows) for z in rows[:i])
    require(F(sep, grid) > 2*r, 'overlapping cubes')
    worst = error = cond = 0
    for i, row in enumerate(rows):
        y = [F(j, grid) for j in row]
        require(max(map(abs, y))+r < 2, 'invalid coordinate bound')
        f, m = zero_system(y, sign)
        bound = m*((f+1000*t)/r + 24*r + 1000*t)
        require(bound < 1, f'no uniform contraction for {path.name} box {i}')
        worst, error, cond = max(worst, bound), max(error, f), max(cond, m)
    require(error < F(1, 10**17), 'large residual')
    require(cond < 10**4, 'large inverse norm')
    require(worst < F(1, 100), 'insufficient margin')
    print(f'PASS {path.name} 64 uniform contractions, bound < 1/100, '
          f'inverse norm < 10000, residual < 1e-17, separation >= {sep}/10^20')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--excess-scale', action='store_true', help='negative control')
    parser.add_argument('--folder', type=Path, default=Path(__file__).with_name('certs'))
    args = parser.parse_args()
    t = F(1, 100 if args.excess_scale else 10**18)
    for name, sign in [('plus', 1), ('minus', -1)]:
        verify(args.folder/(name+'.txt'), sign, t)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(f'FAIL {exc}')
