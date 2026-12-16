"""Enclose the remaining nonreal G160 solutions and measure a common open region."""

import argparse
import importlib.util
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

# Load the sibling checker explicitly under python -I.
spec = importlib.util.spec_from_file_location("verify", Path(__file__).with_name("verify.py"))
real = importlib.util.module_from_spec(spec)
spec.loader.exec_module(real)

DEFAULT = Path(__file__).with_name("certificates") / "nonreal.json"


def read_centres(extra, count):
    real.require(type(extra) is dict and set(extra) == {"centres", "scale", "radius"},
                 "wrong nonreal fields")
    radius = real.rational(extra["radius"])
    scale = extra["scale"]
    real.require(type(scale) is int and scale > 0 and radius > 0, "invalid scale or radius")
    rows = extra["centres"]
    real.require(type(rows) is list and len(rows) == count > 0, "wrong nonreal count")
    for row in rows:
        real.require(type(row) is list and len(row) == 15, "wrong complex dimension")
        real.require(all(type(z) is list and len(z) == 2 and all(type(x) is int for x in z)
                         for z in row), "expected integer real and imaginary parts")
        real.require(any(abs(y) > scale*radius for _, y in row), "box reaches real locus")
    for a, b in combinations(rows, 2):
        real.require(any(abs(x-y) > 2*scale*radius for u, v in zip(a, b)
                         for x, y in zip(u, v)), "overlapping complex boxes")
    return rows, scale, radius


def margin(pin, err, lengths, row, scale, radius):
    """Realify 15 holomorphic quadratic equations in interleaved coordinate order."""
    s = lcm(scale, *(q.denominator for q in (*pin, *lengths, err, radius)))
    coords = [(int(q*s), 0) for q in pin]
    coords.extend((a*(s//scale), b*(s//scale)) for a, b in row)
    f, jac = [], []
    pin_error = 0
    for (u, v), length in zip(real.EDGES, lengths):
        if v <= 3:
            continue
        re, im = -int(length*s)**2, 0
        dr, di = [0]*30, [0]*30
        for i in range(3):
            x, y = coords[3*(u-1)+i]
            a, b = coords[3*(v-1)+i]
            x, y = x-a, y-b
            re += x*x - y*y
            im += 2*x*y
            if u == 3 and i == 1:
                e = int(err*s)
                pin_error = max(pin_error, e*(2*max(abs(x), abs(y)) + e))
            for vertex, sign in ((u, 2), (v, -2)):
                if vertex > 3:
                    j = 6*(vertex-4) + 2*i
                    dr[j], dr[j+1] = sign*x, -sign*y
                    di[j], di[j+1] = sign*y, sign*x
        f.extend((re, im))
        jac.extend((dr, di))

    # jac/s and f/s² are the nominal derivative and residual. Every derivative
    # row has <= 12 varying entries of radius <= 4 max(radius, err).
    matrix, d, defect = real.preconditioner(jac, s)
    norm = Fraction(max(sum(map(abs, r)) for r in matrix), d)
    shift = Fraction(max(abs(real.dot(r, f)) for r in matrix), d*s*s)
    slope = Fraction(max(defect), d*s) + 48 * max(radius, err) * norm
    real.require(slope < 1 and norm > 0, "nonreal contraction fails")
    slack = (radius*(1-slope) - shift)/norm - Fraction(pin_error, s*s)
    real.require(slack > 0, "nonreal Krawczyk inclusion fails")
    return slack / 2


def verify_nonreal(data, extra):
    """Return a perturbation radius for the nonreal roots alone."""
    edges, lengths, boxes = real.parse(data)
    real.require(data["graph"] == "G160", "expected G160")
    rows, scale, radius = read_centres(extra, 160-len(boxes))
    pin, err = real.frame(edges, lengths)
    return min(min(lengths)**2/2, *(margin(pin, err, lengths, row, scale, radius)
                                   for row in rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("real", nargs="?", default=real.DEFAULT)
    parser.add_argument("nonreal", nargs="?", default=DEFAULT)
    args = parser.parse_args()
    try:
        data = real.load(args.real)
        boxes, step = real.verify(data, with_step=True)
        eps = min(step, verify_nonreal(data, real.load(args.nonreal)))
        bound = Fraction(1)
        while bound > eps:
            bound /= 2
        print(f"G160: {len(boxes)} real + {160-len(boxes)} nonreal, all nonsingular")
        print(f"joint non-pin squared-length perturbation <= {bound} in infinity norm")
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
