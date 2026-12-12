"""Generate approximate complex G160 boxes. Only nonreal.py checks the result."""

import argparse
import json
from decimal import Decimal as D, localcontext
from fractions import Fraction
from pathlib import Path

# Four untrusted Newton starts near Besevic's Table 1, scaled to bar 12 = 1.2.
# Each row gives a point's x, y, z in (real, imaginary) pairs, in units 10^-7.
STARTS = [
    (
        33516433, 1584, -19269618, -1508, 37843, -2170453,
        14150470, -18525549, 13848868, -27682855, -40578054, -15908142,
        10447917, 0, 18434772, 4480549, 4679331, -17651646,
        -55876104, 2256865, -54751052, 2149395, 4368707, 62002060,
        13273489, -180911, 21808273, 3391370, 3485013, -21156175,
    ),
    (
        33601578, 11576, -19350709, -11025, -163435, 3685434,
        13386441, -15945888, 11604722, -21111554, 35108643, 13058107,
        10447917, 0, 15005298, 4517377, -4818580, 14067336,
        79684316, -4003614, 74354111, -3812966, 6954254, 79734149,
        13245116, -181173, 17641137, 3678145, -3839047, 16843003,
    ),
    (
        -20846752, -129, 32504843, 123, -6138, 1091755,
        16404888, -31794184, 15159674, -18933521, -43497084, -18589891,
        10447917, 0, 15744650, 2871235, 3055443, -14795429,
        -58130086, 2585133, -56897701, 2462031, 4846981, 66305099,
        13368007, -164941, 19039965, 2265747, 2346446, -18288977,
    ),
    (
        -20885782, -4787, 32542015, 4559, 108383, -2291359,
        13433681, -25451962, 12778872, -13779130, 36963344, 14013756,
        10447917, 0, 13537539, 3119244, -3392171, 12448336,
        82026725, -4481192, 76584976, -4267802, 7646775, 83780778,
        13332291, -189943, 16263264, 2530205, -2658476, 15383375,
    ),
]


def solve(columns, rhs):
    a = list(map(list, zip(*columns, rhs)))
    n = len(rhs)
    for j in range(n):
        p = max(range(j, n), key=lambda k: abs(a[k][j]))
        a[p], a[j] = a[j], a[p]
        for i in range(j+1, n):
            w = a[i][j]/a[j][j]
            for k in range(j+1, n+1):
                a[i][k] -= w*a[j][k]
    x = [D(0)]*n
    for j in reversed(range(n)):
        x[j] = (a[j][-1] - sum(a[j][k]*x[k] for k in range(j+1, n)))/a[j][j]
    return x


def polish(lengths, start):
    a, b, c = (lengths[edge] for edge in ((1, 2), (1, 3), (2, 3)))
    x = (a*a + b*b - c*c)/(2*a)
    y = (b*b - x*x).sqrt()
    base = [D(0)]*18
    base[6], base[12], base[14] = a, x, y

    def residual(free):
        pts = base + free
        out = []
        for (u, v), bar in lengths.items():
            if max(u, v) <= 3:
                continue
            delta = [pts[6*u-6+i]-pts[6*v-6+i] for i in range(6)]
            re, im = -bar*bar, D(0)
            for r, s in zip(delta[::2], delta[1::2]):
                re += (r-s)*(r+s)
                im += 2*r*s
            out.extend((re, im))
        return out

    z = [D(k)*a/12_000_000 for k in start]
    for _ in range(24):
        f = residual(z)
        if max(map(abs, f)) < D("1e-37"):
            return z
        # Symmetric differences have no truncation error for quadratics.
        columns = []
        for j, value in enumerate(z):
            t = z.copy()
            t[j] = value+1
            plus = residual(t)
            t[j] = value-1
            minus = residual(t)
            columns.append([(u-v)/2 for u, v in zip(plus, minus)])
        z = [q-d for q, d in zip(z, solve(columns, f))]
    raise ValueError("complex Newton failed")


def generate(data):
    scale = 10**24
    centres = []
    with localcontext() as ctx:
        ctx.prec = 60
        lengths = {}
        for edge, length in zip(data["edges"], data["lengths"]):
            f = Fraction(length)
            lengths[tuple(edge)] = D(f.numerator)/f.denominator
        for start in STARTS:
            z = [round(k*scale) for k in polish(lengths, start)]
            for sign in (1, -1):
                for mirror in (1, -1):
                    w = [mirror*t if i % 6 >= 4 else t for i, t in enumerate(z)]
                    centres.append([[a, sign*b] for a, b in zip(w[::2], w[1::2])])
    return {"centres": centres, "scale": scale, "radius": "1/100000"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).with_name("certificates") / "g160.json"
    parser.add_argument("path", type=Path, nargs="?", default=default)
    args = parser.parse_args()
    print(json.dumps(generate(json.loads(args.path.read_text(encoding="utf-8")))))
