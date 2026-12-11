#!/usr/bin/env python3
"""Emit one rational-length labelled member of the chain family to stdout.

The number in the output counts guaranteed regular algebraic placements,
including possible inter-block coincidences before a common perturbation.
All lengths are *actual* lengths as strings, possibly fractions.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import isqrt
import sys

# Some intentionally large examples exceed Python's default integer print limit.
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def build(k, seeds=0, extra=0):
    if min(k, seeds, extra) < 0:
        raise ValueError('all counts must be nonnegative')
    den = 10**(42+36*k)
    lengths = {}

    def bar(i, j, length):
        key = tuple(sorted((i, j)))
        if i == j or key in lengths or length <= 0:
            raise ValueError(f'bad edge {key}')
        lengths[key] = length

    def rounded(i, j, square):
        n = isqrt(int(square*den**2))
        value = F(n, den)
        if not value**2 <= square < F(n+1, den)**2:
            raise ValueError('unexpected square root')
        bar(i, j, value)

    # 0,1,2,3,4 name O,U,V,P,Q. U and P are independently trilaterated.
    anchors = [(0, 0, 0), (0, 0, 2), (0, 200, 0), (4, 0, 3), (-63, 100, 84)]
    for i, j in combinations(range(5), 2):
        if (i, j) != (1, 3):
            rounded(i, j, sum((x-y)**2 for x, y in zip(anchors[i], anchors[j])))
    n, prev = 5, 0
    for i in range(k):
        z = F(1, 10**(36*(k-i)))  # z = s_i squared, indexing i from 0
        a, b, c, d = range(n, n+4)
        for u, v, square in [(a, prev, z), (a, 1, z+4), (b, prev, z), (b, 2, z+40000),
                             (c, 3, 26), (d, 4, 21026), (a, b, 2*z), (c, d, 2)]:
            rounded(u, v, square)
        for u in (a, b):
            for v in (c, d):
                rounded(u, v, 1+z/2)
        prev = a
        n += 4
    # Map G160 vertices 1, 2, 3 to V, O, Q respectively.
    for _ in range(seeds):
        labels = [None, 2, 0, 4, *range(n, n+5)]
        for u, v, r in [(1,4,386), (1,5,260), (1,6,118), (2,6,57), (2,7,614),
                        (2,8,55), (3,4,375), (3,7,610), (4,5,427), (4,7,717),
                        (5,6,265), (5,7,651), (5,8,260), (6,8,27), (7,8,610)]:
            bar(labels[u], labels[v], F(5*r, 3))
        n += 5
    for _ in range(extra):
        for v in (0, 2, 4):
            bar(n, v, F(200))
        n += 1
    if len(lengths) != 3*n-6:
        raise ValueError('bad edge count')
    return dict(graph='tetrahedral chain', dimension=3, n=n, pinned=[0, 2, 4],
                edges=list(lengths), lengths=[str(x) for x in lengths.values()],
                lower_bound_SE3=4*64**k*144**seeds*2**extra)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('blocks', type=int)
    parser.add_argument('--seeds', type=int, default=0, help='G160 copies')
    parser.add_argument('--extra', type=int, default=0, help='trilaterated vertices')
    args = parser.parse_args()
    print(json.dumps(build(args.blocks, args.seeds, args.extra), indent=2))
