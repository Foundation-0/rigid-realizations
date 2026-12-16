"""Exact unpinned rigidity gaps and a test of triangle patching. See STIFFNESS.md."""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor, isqrt

EDGES = ((1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3),
         (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (4, 5),
         (4, 7), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8))
NINE = tuple(e for e in EDGES if e != (2, 7)) + ((2, 9), (3, 9), (7, 9), (8, 9))
TEN = tuple(e for e in EDGES if e not in ((5, 7), (5, 8))) + (
    (4, 9), (5, 9), (7, 9), (8, 9), (5, 10), (6, 10), (8, 10), (9, 10),
)
GRAPHS = {8: EDGES, 9: NINE, 10: TEN}
SCALE = 1 << 40


def gram(points, edges):
    """R R^t for unnormalised rigidity rows, with one-based vertex labels."""
    dimension = len(points[0])
    rows = []
    for i, j in edges:
        row = [0] * (dimension * len(points))
        for k, (x, y) in enumerate(zip(points[i - 1], points[j - 1])):
            row[(i - 1) * dimension + k] = x - y
            row[(j - 1) * dimension + k] = y - x
        rows.append(row)
    return tuple(tuple(sum(x * y for x, y in zip(a, b)) for a in rows) for b in rows)


def above(g, shift, multiplier=1):
    """Sylvester test on an integer matrix minus shift I by symmetric Bareiss."""
    a = [[multiplier * x for x in row] for row in g]
    n = len(a)
    for i in range(n):
        a[i][i] -= shift
    previous = 1
    for k in range(n):
        # The pivot is the next leading principal determinant.
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, n):
            row = a[i]
            for j in range(k + 1, i + 1):
                row[j] = (pivot * row[j] - row[k] * a[j][k]) // previous
        previous = pivot
    return True


def singular_bracket(g):
    """Enclose sqrt(lambda_min(g)) on an integer grid, for g positive definite."""
    # The smallest diagonal gives an upper bound on the eigenvalue.
    lo = 0
    hi = isqrt(min(row[i] for i, row in enumerate(g))).bit_length()
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if above(g, 1 << (2 * mid)):
            lo = mid
        else:
            hi = mid
    low = 1 << lo
    if lo == 0 and not above(g, low * low):
        raise ValueError("singular or unresolved centre")
    high = 2 * low
    for _ in range(4):
        mid = (low + high) // 2
        if above(g, mid * mid):
            low = mid
        else:
            high = mid
    return low, high


def gaps(boxes):
    """Per-box lower and upper bounds for the least nonzero eigenvalue of R^t R."""
    results = []
    brackets = {}  # Reflections often have identical integer Grams.
    n = len(boxes[0][0])
    edges = GRAPHS[n]
    for points, radius in boxes:
        if len(points) != n or any(len(p) != 3 for p in points) or radius < 0:
            raise ValueError("invalid spatial box")
        if not isinstance(radius, Q) or any(not isinstance(x, Q) for p in points for x in p):
            raise ValueError("expected rational centres and radii")
        grid = [tuple(round(x * SCALE) for x in p) for p in points]
        g = gram(grid, edges)
        if g not in brackets:
            brackets[g] = singular_bracket(g)
        lo, hi = brackets[g]
        error = (isqrt(24 * len(edges)) + 1) * (radius + Q(1, 2 * SCALE))
        lower = Q(lo, SCALE) - error
        if lower <= 0:
            raise ValueError("box too wide to certify a positive stiffness gap")
        results.append((lower**2, (Q(hi, SCALE) + error)**2))
    return results


def cell(q, shared):
    """Upper endpoint of a triangle and gap of its diagonal-split Gram, if PD."""
    # q lists squared lengths. Split each indicated diagonal between two cells.
    a, b, c = (2 * x for x in q)
    u, v, w = (Q(sum(q) - 2 * x, 2) for x in reversed(q))
    endpoint = max(a + abs(u) + abs(v), b + abs(u) + abs(w), c + abs(v) + abs(w))
    a, b, c = (x if split else 2 * x for x, split in zip(q, shared))
    det = a*b*c + 2*u*v*w - a*w*w - b*v*v - c*u*u
    if a <= 0 or a*b <= u*u or det <= 0:
        return endpoint, None
    return endpoint, det / endpoint**2


def triangles(n):
    for face in combinations(range(1, n + 1), 3):
        edges = tuple(combinations(face, 2))
        if all(e in GRAPHS[n] for e in edges):
            yield face, edges


def spatial_patch(n, lengths):
    squared = {e: Q(x)**2 for e, x in zip(GRAPHS[n], lengths, strict=True)}
    coverage = dict.fromkeys(squared, 0)
    upper = dict.fromkeys(range(1, n + 1), 0)
    failed = []
    for face, edges in triangles(n):
        endpoint, lower = cell([squared[e] for e in edges], (True,) * 3)
        for v in face:
            upper[v] += endpoint / 2
        for e in edges:
            coverage[e] += 1
        if lower is None:
            failed.append(face)
    if set(coverage.values()) != {2}:
        raise ValueError("triangles do not cover each edge twice")
    return max(upper.values()), failed


def flatten(n):
    """Uniform triangular gaps coexist with quadratic global softening."""
    edges = GRAPHS[n]
    lifted = [(s, s**2, s**3) for s in range(-4, n - 4)]
    flat = [(x, y, 0) for x, y, z in lifted]
    local, global_den = {8: (16, 8), 9: (16, 16), 10: (32, 512)}[n]
    for _, bars in triangles(n):
        if not above(gram(flat, bars), 1, local):
            raise ValueError("face gap check failed")
    if not above(gram(lifted, edges), 1, global_den) or above(gram(flat, edges), 0):
        raise ValueError("global flattening check failed")
    cost = 2 * sum((lifted[i-1][2] - lifted[j-1][2])**2 for i, j in edges)
    print(f"n={n}, 0<t<=1, all face gaps > 1/{local}, "
          f"t^2/{global_den} < global gap <= {cost} t^2")


def benchmark():
    """Two triangular cells sharing edge 12. h=0 is the flat limit."""
    edges = ((1, 2), (1, 3), (2, 3), (1, 4), (2, 4))
    split = (True, False, False)
    _, top = cell([Q(4), Q(2), Q(2)], split)
    for h in map(Q, ("1", "9/10", "3/4", "1/10", "1/1000", "0")):
        den = h.denominator
        grid = ((-den, 0), (den, 0), (0, den), (0, -h.numerator))
        g = gram(grid, edges)
        endpoint, bottom = cell([Q(4), 1 + h*h, 1 + h*h], split)
        bound = None if bottom is None else min(top, bottom) - (1 - h)
        if endpoint != 12 or above(g, 0) != (h > 0):
            raise ValueError("unexpected endpoint or rank")
        # Independent full Gram checks of both the patch and the soft direction.
        if bound is not None and bound > 0:
            if not above(g, bound.numerator * den**2, bound.denominator):
                raise ValueError("patch check failed")
        y = (-1, 0, 0, 2, 2)
        energy = sum(x * a * b for row, a in zip(g, y) for x, b in zip(row, y))
        if energy != 24 * h.numerator**2:
            raise ValueError("soft direction check failed")
        print(f"h={h}  full row rank={h > 0}  patch={bound}  Rayleigh={8*h*h/3}")
    for n in GRAPHS:
        flatten(n)


def audit(boxes, lengths=None):
    """Print global diagnostics and return all per-box gap enclosures in order."""
    bounds = gaps(boxes)
    for label, f in (("minimum", min), ("maximum", max)):
        lo = f(a for a, _ in bounds)
        hi = f(b for _, b in bounds)
        unit = Q(1, 1000)
        while 1000 * unit > lo:
            unit /= 10
        print(f"{label} gap in [{floor(lo/unit)}, {ceil(hi/unit)}] * {unit} "
              f"across {len(bounds)} boxes "
              f"(endpoint boxes {next(i for i, p in enumerate(bounds, 1) if p[0] == lo)}, "
              f"{next(i for i, p in enumerate(bounds, 1) if p[1] == hi)})")
    if lengths is not None:
        upper, failed = spatial_patch(len(boxes[0][0]), lengths)
        print(f"triangle cover gives lambda_max <= {ceil(upper*1000)}/1000, "
              f"split Gram fails positive definiteness on {failed}")
    return bounds


if __name__ == "__main__":
    benchmark()
