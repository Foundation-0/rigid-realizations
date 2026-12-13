"""Propose a double root from two nearby G640 boxes. No proof is done here."""

import json
import sys
from decimal import Decimal as D, localcontext
from pathlib import Path


def rational(s):
    numerator, _, denominator = s.partition("/")
    return D(numerator) / D(denominator or 1)


def solve(rows):
    """Gaussian elimination with partial pivoting on the augmented matrix."""
    n = len(rows)
    for i in range(n):
        pivot = max(range(i, n), key=lambda k: abs(rows[k][i]))
        rows[pivot], rows[i] = rows[i], rows[pivot]
        row = rows[i]
        rows[i] = [x / row[i] for x in row]
        for j in range(i+1, n):
            scale = rows[j][i]
            if scale:
                rows[j] = [x - scale*y for x, y in zip(rows[j], rows[i])]
    result = [D(0)] * n
    for i in reversed(range(n)):
        result[i] = rows[i][-1] - sum(rows[i][j]*result[j] for j in range(i+1, n))
    return result


def matrix(z, squared):
    """Linearise F(x,t), J(x)v, v_z9 - 1 with the negative residual last."""
    pos = [D(0)]*3 + [D("1.2"), D(0), D(0), D("0.6"), D("0.63"), D(0)] + z[:18]
    vel = [D(0)]*9 + z[18:36]
    rows, tangent = [], []
    for (i, j), q in squared.items():
        if j <= 3:
            continue
        a, b = 3*(i-1), 3*(j-1)
        variable = (i, j) == (2, 9)
        residual = z[-1] if variable else q
        drift = D(0)
        jac, jac_v = [D(0)]*27, [D(0)]*27
        for axis in range(3):
            u, w = a+axis, b+axis
            dx, dv = pos[u]-pos[w], vel[u]-vel[w]
            jac[u], jac[w] = 2*dx, -2*dx
            jac_v[u], jac_v[w] = 2*dv, -2*dv
            residual -= dx*dx
            drift -= 2*dx*dv
        rows.append(jac[9:] + [D(0)]*18 + [-D(variable), residual])
        tangent.append(jac_v[9:] + jac[9:] + [D(0), drift])
    normalise = [D(0)]*35 + [D(1), D(0), 1-z[35]]
    return rows + tangent + [normalise]


def propose(data, pair):
    squared = {tuple(e): rational(q)**2 for e, q in zip(data["edges"], data["lengths"])}
    # The midpoint and rescaled secant seed the fold equations.
    a, b = [[(rational(l)+rational(u))/2 for l, u in data["boxes"][i]]
            for i in pair]
    x = [(p+q)/2 for p, q in zip(a, b)]
    v = [(p-q)/(a[-1]-b[-1]) for p, q in zip(a, b)]
    z = x + v + [squared[2, 9]]
    for _ in range(16):
        delta = solve(matrix(z, squared))
        z = [x+dx for x, dx in zip(z, delta)]
        if max(map(abs, delta)) < D("1e-60"):
            return z
    raise ValueError("augmented Newton iteration failed")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 90
        pair = {"high": (64, 72), "low": (242, 244)}[sys.argv[2]]
        candidate = propose(json.loads(Path(sys.argv[1]).read_text(encoding="utf-8")), pair)
        scale = 10**50
        print(json.dumps([f"{round(x*scale)}/{scale}" for x in candidate], indent=2))
