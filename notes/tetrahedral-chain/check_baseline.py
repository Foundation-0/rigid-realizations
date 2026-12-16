#!/usr/bin/env python3
"""Standalone exact audit of the Bartzos G160 data. Python >= 3.10, no packages."""
import argparse
import itertools
import json
import math
import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUNDLE = ROOT / "rigid_realizations_l880_pr_bundle/results/g160-bartzos-132"
CERT = BUNDLE / "g160_bartzos132_certificate.json"
# Edge labels and 1000 times the *lengths*, in the published input's order.
LENGTH = {(int(e[0]), int(e[1])): Q(n, 1000) for e, n in zip(
    "12 23 37 58 13 26 45 68 14 27 47 78 15 28 56 16 34 57".split(),
    (1999, 1426, 10447, 4279, 1568, 879, 7278, 398, 6611,
     10536, 11993, 10474, 4402, 847, 4321, 1994, 6494, 11239), strict=True)}
AXES = range(3)
V = range(1, 9)
NONEDGES = sorted(set(itertools.combinations(V, 2)) - LENGTH.keys())
QUADS = list(itertools.combinations(V, 4))
P = 1 << 24  # integer preconditioner denominator
C = 1 << 48  # integer center denominator


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load(path):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), "duplicate JSON key")
        return result

    def no_float(token):
        raise ValueError("unexpected float " + token)

    return json.loads(path.read_text(), object_pairs_hook=unique,
                      parse_float=no_float, parse_constant=no_float)


def check_edges(d, key):
    require(d["graph"] == "G160" and d["dimension"] == 3, "wrong instance")
    pairs = list(zip(d["edges"], d[key], strict=True))
    require(len(pairs) == 18 and all(
        type(s) is str and len(e) == 2 and all(type(i) is int for i in e)
        for e, s in pairs), "bad edge/length format")
    require({tuple(e): Q(s) for e, s in pairs} == LENGTH, "wrong edge lengths")


def vector(row):
    return len(row) == 15 and all(type(v) is int for v in row)


def frame(d):
    check_edges(d, "edge_lengths")
    edges = sorted(LENGTH)
    indices = [i for i, (u, v) in enumerate(edges) if v > 3]
    require(d["edges"] == list(map(list, edges)) and
            d["remaining_edge_indices"] == indices and
            d["free_vertices"] == [4, 5, 6, 7, 8], "wrong order")
    for key, expected in (("num_vertices", 8), ("num_edges", 18),
                          ("certified_real_chiral_halves", 66),
                          ("certified_real_realizations_SE3", 132),
                          ("center_scale_exp2", 48), ("box_radius_exp2", 24),
                          ("precond_scale_exp2", 24)):
        require(d[key] == expected, "wrong metadata " + key)
    a, b, c = LENGTH[1, 2], LENGTH[1, 3], LENGTH[2, 3]
    x = (a*a + b*b - c*c) / (2*a)
    h2 = b*b - x*x
    for axis, expected in (("x", [0, a, x]), ("z", [0]*3)):
        require([Q(d["pinned_" + axis][str(i)]) for i in (1, 2, 3)] == expected,
                "wrong pin " + axis)
    y = d["pinned_y_interval"]
    require(all(list(map(Q, y[i])) == [0, 0] for i in ("1", "2")), "wrong base")
    lo, hi = map(Q, y["3"])
    require(0 < lo < hi and lo*lo <= h2 <= hi*hi, "pin height misses sqrt")
    mid, err = (lo + hi)/2, (hi - lo)/2
    grid = math.lcm(C, 1000, x.denominator, mid.denominator, err.denominator)
    pin = {1: (0, 0, 0), 2: (int(grid*a), 0, 0),
           3: (int(grid*x), int(grid*mid), 0)}
    return grid, pin, int(grid*err), [edges[i] for i in indices]


def differences(pts, delta, u, v):
    return [(pts[u][k] - pts[v][k], delta[u][k] + delta[v][k]) for k in AXES]


def certify_row_system(pts, delta, edges, grid, matrix, label):
    """Test the fixed-point map x -> x - matrix F(x)/P on the full box."""
    require(len(matrix) == 15 and all(map(vector, matrix)), "bad preconditioner")
    # Use integer units 1/grid for coordinates and first derivatives,
    # 1/grid**2 for values. Only the pinned height varies at the box center.
    f, fdev, jac, jdev = [], [], [], []
    for u, v in edges:
        dif = differences(pts, delta, u, v)
        f.append(sum(z*z for z, _ in dif) - int(grid*LENGTH[u, v])**2)
        h = delta[3][1] if u == 3 else 0
        fdev.append(h * (2*abs(dif[1][0]) + h))
        jac.append([2*z*((i == u) - (i == v)) for i in range(4, 9) for z, _ in dif])
        jdev.append(2*((u > 3) + (v > 3))*sum(t for _, t in dif))
    columns = list(zip(*jac))
    radius = grid // (1 << 24)
    divisor = P*grid
    worst = 0
    for i, row in enumerate(matrix):
        def dot(values):
            return sum(a*b for a, b in zip(row, values, strict=True))

        def err(values):
            return sum(abs(a)*b for a, b in zip(row, values, strict=True))

        error = abs(dot(f)) + err(fdev)
        defect = sum(abs(divisor*(i == j) - dot(col)) for j, col in enumerate(columns))
        defect += err(jdev)
        worst = max(worst, error + radius*defect)
        require(worst < radius*divisor, f"contraction failed at box {label}, row {i}")
    return Q(worst, radius*divisor)


def absdet_lower(pts, delta, quad):
    """Bound the absolute determinant of the three difference vectors from below."""
    u, *others = quad
    rows = [differences(pts, delta, v, u) for v in others]
    det = err = 0
    for i, j, k in itertools.permutations(AXES):
        term = (rows[0][i], rows[1][j], rows[2][k])
        value = math.prod(z for z, _ in term)
        det += value if (j-i) % 3 == 1 else -value
        err += math.prod(abs(z)+t for z, t in term) - abs(value)
    return abs(det) - err


def audit(d):
    grid, pin, height_err, edges = frame(d)
    centers, matrices = d["centers_num"], d["preconds_num"]
    require(len(centers) == len(matrices) == 66, "expected 66 representatives")
    radius = grid // (1 << 24)
    delta = {1: (0,)*3, 2: (0,)*3, 3: (0, height_err, 0),
             **{i: (radius,)*3 for i in range(4, 9)}}
    doubled = []
    gaps = {e: [] for e in NONEDGES}
    worst = 0
    determinant = None
    for label, (center, matrix) in enumerate(zip(centers, matrices, strict=True)):
        require(vector(center), "bad center")
        # Center numerators suffice for the separation test, including mirrors.
        doubled.extend([center, [-z if i % 3 == 2 else z for i, z in enumerate(center)]])
        pts = pin.copy()
        for i in range(4, 9):
            pts[i] = tuple(center[3*(i-4)+k]*(grid//C) for k in AXES)
        worst = max(worst, certify_row_system(pts, delta, edges, grid, matrix, label))
        for e, intervals in gaps.items():
            dif = differences(pts, delta, *e)
            low = sum(max(0, abs(z)-t)**2 for z, t in dif)
            high = sum((abs(z)+t)**2 for z, t in dif)
            intervals.append((low, high))
        det = min(absdet_lower(pts, delta, quad) for quad in QUADS)
        require(det > 0, f"unresolved quadruple at box {label}")
        determinant = det if determinant is None else min(det, determinant)
    for x, y in itertools.combinations(doubled, 2):
        require(any(abs(u-v) > 2*(C >> 24) for u, v in zip(x, y)),
                "overlapping boxes including mirrors")
    distances = {}
    for e, intervals in gaps.items():
        gap = min(b[0]-a[1] for a, b in itertools.pairwise(sorted(intervals)))
        require(gap > 0, f"unresolved squared distances for nonedge {e}")
        distances[e] = Q(gap, grid**2)
    require(all(any(set(e) <= set(quad) for e in NONEDGES) for quad in QUADS),
            "unexpected K4")
    return worst, min(distances.values()), Q(determinant, grid**3)


def reduce_square(rows):
    """Gauss-Jordan on the first n columns, returning determinant and transformed rows."""
    rows = [list(map(Q, line)) for line in rows]
    det = Q(1)
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        require(pivot is not None, "singular matrix")
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            det = -det
        d = rows[i][i]
        det *= d
        rows[i] = [a/d for a in rows[i]]
        for j in range(len(rows)):
            if j != i and (factor := rows[j][i]):
                rows[j] = [a-factor*b for a, b in zip(rows[j], rows[i], strict=True)]
    return det, rows


def stress_audit(corrupt):
    """Exact generic global rigidity witnesses for each of the ten completions."""
    p = [None, (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
         (2, 3, 1), (-2, 1, 4), (5, -3, 1), (2, 7, 4)]
    edges = sorted(LENGTH)
    # Rows of [R^T | -D^T] in the pinned coordinate chart. R and D are
    # half-Jacobians of the edges and nonedges respectively.
    rows = []
    for i in V:
        for k in range(min(3, i-1)):
            rows.append([((i == u) - (i == v))*(p[u][k]-p[v][k]) *
                         (1 if (u, v) in LENGTH else -1) for u, v in edges+NONEDGES])
    det, solved = reduce_square(rows)
    for j, e in enumerate(NONEDGES):
        weights = [row[18+j] for row in solved] + [Q(1)]
        if corrupt and j == 0:
            weights[0] += 1
        omega = [[Q(0)]*9 for _ in range(9)]  # use indices 1..8
        for (u, v), w in zip(edges+[e], weights, strict=True):
            omega[u][u] += w
            omega[v][v] += w
            omega[u][v] -= w
            omega[v][u] -= w
        require(all(sum(omega[i][v]*p[v][k] for v in V) == 0 for i in V for k in AXES),
                f"stress equilibrium failed for {e}")
        # The first four points are an affine basis. Any nonzero order-four
        # minor forces rank 4 since constant and coordinate vectors are null.
        reduce_square([row[5:] for row in omega[5:]])
    return det


def orientation_caps():
    caps = []
    for count in range(1, 5):
        potential = list(itertools.combinations(range(count), 2))
        best = 0
        for m in range(min(len(potential), 5) + 1):
            for edges in itertools.combinations(potential, m):
                scores = Counter(tuple(heads.count(i) for i in range(count))
                                 for heads in itertools.product(*edges))
                best = max(best, max(scores.values()))
        caps.append((1 << count)*best)
    require(caps == [2, 4, 16, 48], "orientation bound failed")
    return caps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=CERT)
    parser.add_argument("--corrupt", choices=["duplicate", "singular", "length", "pin", "stress"],
                        help="inject a defect in memory, expect exit status 1")
    args = parser.parse_args()
    check_edges(load(ROOT / "inputs/g160-published.json"), "lengths")
    d = load(args.certificate)
    if args.corrupt == "duplicate":
        for key in ("centers_num", "preconds_num"):
            d[key][1] = d[key][0]
    elif args.corrupt == "singular":
        d["preconds_num"][0][0] = [0]*15
    elif args.corrupt == "length":
        d["edge_lengths"][0] = "2"
    elif args.corrupt == "pin":
        d["pinned_y_interval"]["3"] = ["1", "1001/1000"]
    worst, gap, determinant = audit(d)
    det = stress_audit(args.corrupt == "stress")
    print("PASS orientation caps for K4-free blocks of sizes 1..4", orientation_caps())
    print("PASS pinned half-Jacobian determinant", det, "and 10 rank-four stresses")
    print("PASS 66 strict contractions, 132 pairwise disjoint boxes counting mirrors")
    print("max contraction + relative shift <=", math.ceil(worst*10**9), "/ 10^9")
    print("10 nonedges each separate 66 shapes, squared gap >=", int(gap*10**12), "/ 10^12")
    print("70 tetrahedra per shape, min absolute determinant >=",
          int(determinant*10**12), "/ 10^12")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, IndexError, ZeroDivisionError, OSError) as exc:
        print("FAIL", exc, file=sys.stderr)
        sys.exit(1)
