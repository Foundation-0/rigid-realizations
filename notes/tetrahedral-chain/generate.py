#!/usr/bin/env python3
"""Generate candidates. Only the separate integer checker certifies them.

Python 3.10+ standard library. Output is written to a specified directory.
Decimal linear algebra is for reproducibility, not trusted interval arithmetic.
"""
from decimal import Decimal as D, getcontext, InvalidOperation
from itertools import product
from pathlib import Path
import argparse
import json

getcontext().prec = 64


def vec(*u):
    return tuple(map(D, u))


def plus(u, v):
    return tuple(a+b for a, b in zip(u, v))


def times(c, u):
    return tuple(c*a for a in u)


def diff(u, v):
    return plus(u, times(-1, v))


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return (b*f-c*e, c*d-a*f, a*e-b*d)


def unit(v):
    return times(1/dot(v, v).sqrt(), v)


def eliminate(matrix, rhs):
    """Solve a decimal square system for one or more right-hand sides."""
    rows = [a+b for a, b in zip(matrix, rhs)]
    n = len(rows)
    for j in range(n):
        i = max(range(j, n), key=lambda k: abs(rows[k][j]))
        rows[i], rows[j] = rows[j], rows[i]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for k, row in enumerate(rows):
            if j != k and row[j]:
                rows[k] = [x-row[j]*y for x, y in zip(row, rows[j])]
    return [row[n:] for row in rows]


def newton(fixed, bars, start):
    n = 3*len(start)
    x = [a for p in start for a in p]
    for _ in range(24):
        points = fixed + [x[j:j+3] for j in range(0, n, 3)]
        jac, residual = [], []
        for i, j, target in bars:
            u = diff(points[i], points[j])
            row = [D(0)]*n
            for vertex, k in ((i, 2), (j, -2)):
                if vertex >= len(fixed):
                    r = 3*(vertex-len(fixed))
                    row[r:r+3] = times(k, u)
            jac.append(row)
            residual.append([dot(u, u)-target])
        if max(abs(r[0]) for r in residual) < D('1e-40'):
            eye = [[D(i == j) for i in range(n)] for j in range(n)]
            return x, eliminate(jac, eye)
        step = eliminate(jac, residual)
        x = [a-r[0] for a, r in zip(x, step)]
    raise ValueError("Newton iteration stalled")


def write(path, fixed, bars, starts):
    centers, matrices = [], []
    B, R, T = 78, 36, 60
    for start in starts:
        x, inv = newton(fixed, bars, start)
        centers.append([round(t*(1 << B)) for t in x])
        matrices.append([[round(t*(1 << T)) for t in row] for row in inv])
    obj = dict(free=len(bars)//3, count=len(centers), scale=B, radius=R, inverse=T,
               anchors=[list(map(int, p)) for p in fixed],
               edges=[[i, j] for i, j, _ in bars], squared=[s for i, j, s in bars],
               centers=centers, preconditioners=matrices)
    path.write_text(json.dumps(obj, separators=(',', ':'))+'\n')
    print("Wrote", path, len(centers), "candidates")


O, Y, Z = vec(0, 0, 0), vec(0, 1, 0), vec(0, 0, 1)
L = 1000


def limits(p, q):
    """Intersect each direction circle with the plane normal to w."""
    for axis, s, w, t in product([Y, Z], [-1, 1], [p, q], [-1, 1]):
        proj = diff(w, times(dot(w, axis), axis))
        coeff = -s*dot(w, axis)/dot(proj, proj).sqrt()
        tangent = unit(cross(axis, w))
        v = plus(times(coeff, unit(proj)), times(t*(1-coeff**2).sqrt(), tangent))
        e = unit(plus(times(s, axis), v))
        if axis == Y:
            a, b = times(-s, Y), v
        else:
            a, b = times(-1, v), times(s, Z)
        if w == q:
            c, d = unit(q), unit(cross(q, e))
        else:
            c, d = unit(cross(e, p)), unit(p)
        for i, j in product([-1, 1], repeat=2):
            # Scale every physical position by 2/s = 2000 (s = 1/1000, L = 1000):
            # 2a, 2b, a+b+2000ic, a+b+2000jd.
            yield [times(2, a), times(2, b), plus(plus(a, b), times(2*L*i, c)),
                   plus(plus(a, b), times(2*L*j, d))]


def tetrahedron(folder, sign):
    p, q = times(sign, vec(4, 0, 3)), vec(-63, 100, 84)
    fixed = [O, times(4*L, Z), times(400*L, Y), times(2*L, p), times(2*L, q)]
    bars = [(0, 5, 4), (1, 5, 4+(4*L)**2), (0, 6, 4), (2, 6, 4+(400*L)**2),
            (3, 7, 104*L*L), (4, 8, 84104*L*L), (5, 6, 8)]
    bars += [(i, j, 4*L*L+2) for i in (5, 6) for j in (7, 8)]
    bars += [(7, 8, 8*L*L)]
    label = 'plus' if sign == 1 else 'minus'
    write(folder/(label+'.json'), fixed, bars, limits(p, q))
    # Independently checkable approximations at the scale-zero limit.
    rows = []
    for a2, b2, c2, d2 in limits(p, q):
        u2 = times(D('0.5'), plus(a2, b2))
        vals = [times(D('0.5'), x) for x in (a2, b2)]
        vals += [times(D(1)/(2*L), diff(x, u2)) for x in (c2, d2)]
        rows.append(' '.join(str(round(x*10**20)) for v in vals for x in v))
    (folder/(label+'.txt')).write_text('\n'.join(rows)+'\n')


def trilaterate(a, b, c, r, s, t, negative):
    u, v = diff(b, a), diff(c, a)
    m, n, h = dot(u, u), dot(v, v), dot(u, v)
    g, k = (r*r-s*s+m)/2, (r*r-t*t+n)/2
    det = m*n-h*h
    w = plus(times((n*g-h*k)/det, u), times((m*k-h*g)/det, v))
    height = (r*r-dot(w, w)).sqrt()
    return plus(plus(a, w), times(-height if negative else height, unit(cross(u, v))))


def seeds():
    a, b, c = vec(2520/ D(29), 2400/ D(29), 0), O, vec(0, 87, 0)
    y = D(614**2+87**2-610**2)/174
    rho = (614**2-y*y).sqrt()
    # Scan a rational parametrization of the upper half of the circle
    # for vertex 7. The moving variable runs from zero through one.
    def sample(u, signs):
        v = 1-u
        t = rho/(u*u+v*v)
        g = vec(t*(v*v-u*u), y, 2*t*u*v)
        try:
            d = trilaterate(a, c, g, 386, 375, 717, signs & 8)
            e = trilaterate(a, d, g, 260, 427, 651, signs & 4)
            f = trilaterate(a, b, e, 118, 57, 265, signs & 2)
            h = trilaterate(b, f, g, 55, 27, 610, signs & 1)
        except InvalidOperation:  # negative squared height
            return None, None
        eh = diff(e, h)
        return dot(eh, eh)-260**2, (d, e, f, g, h)

    def scan(lo, left, hi, right, branch, depth=0):
        if left is None and right is None:
            return
        if left is None or right is None:
            if depth >= 24:
                return
            mid = (lo+hi)/2
            value, _ = sample(mid, branch)
            yield from scan(lo, left, mid, value, branch, depth+1)
            yield from scan(mid, value, hi, right, branch, depth+1)
        elif left*right < 0:
            for _ in range(36):
                mid = (lo+hi)/2
                value, points = sample(mid, branch)
                if value is None:
                    return
                if value*left > 0:
                    lo = mid
                else:
                    hi = mid
            yield points

    divisions = 256
    for signs in range(16):
        lo = D(0)
        left, _ = sample(lo, signs)
        for index in range(1, divisions+1):
            hi = D(index)/divisions
            right, _ = sample(hi, signs)
            for points in scan(lo, left, hi, right, signs):
                for mirror in (-1, 1):
                    yield [vec(29*x, 29*y0, mirror*29*z) for x, y0, z in points]
            lo, left = hi, right


def g160(folder):
    fixed = [vec(2520, 2400, 0), O, vec(0, 2523, 0)]
    lengths = [(2,7,614), (3,7,610), (1,4,386), (3,4,375), (4,7,717),
               (1,5,260), (4,5,427), (5,7,651), (1,6,118), (2,6,57),
               (5,6,265), (2,8,55), (6,8,27), (7,8,610), (5,8,260)]
    bars = [(i-1, j-1, (29*r)**2) for i, j, r in lengths]
    write(folder/'g160.json', fixed, bars, seeds())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    folder = parser.parse_args().folder
    folder.mkdir(exist_ok=True, parents=True)
    tetrahedron(folder, 1)
    tetrahedron(folder, -1)
    g160(folder)
