"""Certify ordinary G640 folds on a line of squared lengths, using exact rationals."""

import importlib.util
from fractions import Fraction as Q
from math import ceil, floor, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("verify", HERE / "verify.py")
proof = importlib.util.module_from_spec(spec)
spec.loader.exec_module(proof)
RADIUS = Q(1, 10**25)


def fold(data, raw):
    edges, lengths, _ = proof.parse(data)
    proof.require(edges == proof.G640, "wrong graph")
    pin, err = proof.frame(edges, lengths)
    proof.require(not err, "fold test requires a rational frame")
    proof.require(type(raw) is list and len(raw) == 37, "wrong augmented dimension")
    centre = list(map(proof.rational, raw))
    scale = lcm(*(x.denominator for x in (*pin, *lengths, *centre)))
    x = [int(p*scale) for p in (*pin, *centre[:18])]
    v = [0]*9 + [int(p*scale) for p in centre[18:36]]
    t = centre[-1]
    proof.require(t > RADIUS, "non-positive squared length")
    active = [(e, length) for e, length in zip(edges, lengths) if e[1] > 3]
    param = [e for e, _ in active].index((2, 9))
    jac = [[0]*37 for _ in range(37)]
    residual = [0]*37
    for j, ((a, b), length) in enumerate(active):
        for k in range(3):
            u, w = 3*(a-1)+k, 3*(b-1)+k
            dx, dv = x[u]-x[w], v[u]-v[w]
            residual[j] += dx**2
            residual[18+j] += 2*dx*dv
            for index, sign in ((u, 2), (w, -2)):
                if index >= 9:
                    jac[j][index-9] = sign*dx
                    jac[j+18][index-9] = sign*dv
                    jac[j+18][index+9] = sign*dx
        if j == param:
            residual[j] -= int(t*scale**2)
            jac[j][-1] = -scale
        else:
            residual[j] -= int(length*scale)**2
    residual[-1] = (v[-1]-scale)*scale
    jac[-1][35] = scale

    # Each row of the augmented derivative has at most 12 variable
    # entries, each varying by at most four radii.
    y, d, defect = proof.preconditioner(jac, scale)
    norm = Q(max(sum(map(abs, row)) for row in y), d)
    q = Q(max(defect), d*scale) + 48*RADIUS*norm
    shift = Q(max(abs(proof.dot(row, residual)) for row in y), d*scale**2)
    proof.require(q < 1 and shift + q*RADIUS < RADIUS, "fold inclusion failed")

    # The indicated inverse entry is 1/t'' with z9 as the local parameter.
    value = Q(y[17][18+param], d)
    delta = q*norm/(1-q)
    proof.require(abs(value) > delta, "curvature sign unresolved")
    return t, 1/(value+delta), 1/(value-delta)


def main():
    root = HERE / "certificates"
    data = proof.load(root / "g640.json")
    t0 = proof.rational(data["lengths"][data["edges"].index([2, 9])])**2
    for name in ("low", "high"):
        t, lo, hi = fold(data, proof.load(root / f"fold-{name}.json"))
        valid = ((t+RADIUS < t0 and lo > 0) if name == "low"
                 else (t-RADIUS > t0 and hi < 0))
        proof.require(valid, "wrong side or sign")
        print(f"{name} G640 fold, squared bar 29 in "
              f"[{floor((t-RADIUS)*10**16)}, {ceil((t+RADIUS)*10**16)}] / 10^16, "
              f"curvature in [{floor(lo)}, {ceil(hi)}]")


if __name__ == "__main__":
    main()
