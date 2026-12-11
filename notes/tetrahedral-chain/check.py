#!/usr/bin/env python3
"""Independent integer proof of simple, disjoint roots with fixed spatial anchors.

Usage: python3 check.py witness.json [--expect COUNT]
       python3 check.py --self-test

Free coordinates run xyz per vertex, after all anchors. Equations follow the
edge list and use squared distance minus the supplied integer target. The
certificate describes closed cubes in the maximum norm. It proves a lower
bound for this particular pinned problem, with no assertion of exhaustiveness.
"""

import argparse
import json
import sys
from copy import deepcopy
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_keys(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"repeated JSON key {key}")
        obj[key] = value
    return obj


def array(seq, size, name, *, integers=False):
    require(type(seq) is list and len(seq) == size, f"bad {name} dimension")
    if integers:
        require(all(type(x) is int for x in seq), f"noninteger in {name}")
    return seq


def system(anchors, edges, targets, x, D):
    """Return D² F and D J at x/D. The derivative includes the factor 2."""
    points = anchors + [x[k:k+3] for k in range(0, len(x), 3)]
    f, j = [], []
    for (a, b), target in zip(edges, targets):
        diff = [u - v for u, v in zip(points[a], points[b])]
        f.append(sum(v*v for v in diff) - target*D*D)
        row = [0] * len(x)
        for vertex, sign in ((a, 2), (b, -2)):
            if vertex >= len(anchors):
                start = 3 * (vertex - len(anchors))
                row[start:start+3] = [sign*v for v in diff]
        j.append(row)
    return f, j


def verify(data, expected=None):
    require(type(data) is dict, "expected an object")
    for key in ("free", "count", "scale", "radius", "inverse"):
        require(type(data.get(key)) is int, f"bad {key}")
    n, count = 3 * data["free"], data["count"]
    require(n > 0 and count > 0, "need free vertices and at least one root")
    require(expected is None or count == expected, "unexpected root count")
    B, R, T = data["scale"], data["radius"], data["inverse"]
    require(min(B, R, T) >= 0, "expected nonnegative dyadic exponents")
    L = max(B, R)
    D, b, E = 1 << L, 1 << (L-R), 1 << T

    anchors = data["anchors"]
    require(type(anchors) is list and len(anchors) >= 3, "need at least three anchors")
    anchors = [[v*D for v in array(p, 3, "anchor", integers=True)] for p in anchors]
    h = len(anchors)
    edges = array(data["edges"], n, "edges")
    targets = array(data["squared"], n, "squared", integers=True)
    require(min(targets) > 0, "nonpositive squared length")
    seen, variation = set(), []
    for edge in edges:
        a, z = sorted(array(edge, 2, "edge", integers=True))
        require(0 <= a < z < h + n//3 and z >= h, f"invalid edge {edge}")
        require((a, z) not in seen, f"repeated edge {edge}")
        seen.add((a, z))
        # Each of the 3t nonzero slots in this Jacobian row varies by
        # at most 2tb after scaling, t being the number of free ends.
        t = 1 + int(a >= h)
        variation.append(6*t*t*b)

    centers = array(data["centers"], count, "centers")
    matrices = array(data["preconditioners"], count, "preconditioners")
    centers = [[v << (L-B) for v in array(c, n, "center", integers=True)]
               for c in centers]
    separation = None
    for k, x in enumerate(centers):
        for other in centers[:k]:
            gap = max(abs(u-v) for u, v in zip(x, other))
            require(gap > 2*b, f"box {k} touches or overlaps an earlier box")
            if separation is None or gap < separation:
                separation = gap

    # A = P/E and G(y) = y - A F(y). In row i, bound |G(c)-c|/r
    # plus the row sum of |I-AJ(y)| over the cube, r = b/D. Everything
    # below is in units of 1/(bDE). Strict inequality gives an interior
    # self-map and a contraction. In particular AJ(y) is invertible
    # throughout, so both A and J(y) are invertible. Fixed points are roots.
    worst = 0
    for k, x in enumerate(centers):
        f, j = system(anchors, edges, targets, x, D)
        columns = list(zip(*j))
        for i, p in enumerate(array(matrices[k], n, "matrix")):
            array(p, n, "matrix row", integers=True)
            shift = abs(sum(u*v for u, v in zip(p, f)))
            defect = sum(abs((D*E if i == s else 0) -
                             sum(u*v for u, v in zip(p, col)))
                         for s, col in enumerate(columns))
            change = sum(abs(u)*v for u, v in zip(p, variation))
            bound = shift + b*(defect + change)
            require(bound < b*D*E, f"contraction failed at box {k}, row {i}")
            worst = max(worst, bound)
    return count, Fraction(worst, b*D*E), (
        None if separation is None else Fraction(separation, D))


def self_test():
    # Unit heights on opposite sides of a right triangle. Centers are
    # deliberately offset by 1/1024 and the inverse is taken at the roots.
    good = dict(anchors=[[0, 0, 0], [1, 0, 0], [0, 1, 0]],
                edges=[[3, 0], [1, 3], [2, 3]], squared=[1, 2, 2],
                free=1, count=2, scale=10, radius=4, inverse=1,
                centers=[[0, 0, 1025*s] for s in (1, -1)],
                preconditioners=[[[1, -1, 0], [1, 0, -1], [s, 0, 0]]
                                 for s in (1, -1)])
    require(verify(good, 2) == (2, Fraction(3, 8), Fraction(1025, 512)),
            "unexpected tetrahedron bounds")
    print("PASS two offset boxes on a tetrahedron")
    for key, replacement, reason in (
            ("squared", [1, 3, 2], "contraction failed"),
            ("preconditioners", [[[0]*3]*3]*2, "contraction failed"),
            ("centers", [good["centers"][0]]*2, "touches or overlaps"),
            ("edges", [[3, 0], [0, 3], [3, 2]], "repeated edge"),
            ("count", 1, "centers dimension")):
        bad = deepcopy(good)
        bad[key] = replacement
        try:
            verify(bad)
        except ValueError as exc:
            require(reason in str(exc), f"wrong rejection for {key}: {exc}")
            print(f"PASS rejected altered {key} ({exc})")
        else:
            raise ValueError(f"accepted altered {key}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?")
    parser.add_argument("--expect", type=int)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        if args.certificate is None:
            return
    if args.certificate is None:
        parser.error("supply a certificate or --self-test")
    with open(args.certificate, encoding="utf-8") as stream:
        data = json.load(stream, object_pairs_hook=unique_keys)
    count, bound, gap = verify(data, args.expect)
    print(f"PASS {count} disjoint simple real pinned roots, max normalized bound {bound} < 1")
    if gap is not None:
        print(f"Minimum center distance in max norm {gap}")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError) as error:
        sys.exit(f"FAIL {error}")
