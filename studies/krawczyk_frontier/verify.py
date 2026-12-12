"""Exact real Krawczyk test for labelled spatial frameworks, modulo direct isometries."""

import argparse
import json
import re
from fractions import Fraction
from math import ceil, floor, isqrt, lcm
from pathlib import Path

DEFAULT = Path(__file__).with_name("certificates") / "g160.json"
EDGES = (
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 6), (2, 7), (2, 8),
    (3, 4), (3, 7), (4, 5), (4, 7), (5, 6), (5, 7), (5, 8), (6, 8), (7, 8),
)
G640 = tuple(edge for edge in EDGES if edge != (2, 7)) + (
    (2, 9), (3, 9), (7, 9), (8, 9),
)
G2560 = tuple(e for e in EDGES if e not in ((5, 7), (5, 8))) + (
    (4, 9), (5, 9), (7, 9), (8, 9), (5, 10), (6, 10), (8, 10), (9, 10),
)
GRAPHS = {"G160": (8, EDGES, 160), "G640": (9, G640, 640), "G2560": (10, G2560, 2560)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def no_float(token):
    raise ValueError(f"non-integer JSON number {token}")


def load(path=DEFAULT):
    return json.loads(Path(path).read_text(encoding="utf-8"), parse_float=no_float,
                      parse_constant=no_float, object_pairs_hook=unique)


def rational(s):
    require(type(s) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", s),
            "expected integer or p/q string")
    return Fraction(s)


def parse(data):
    require(type(data) is dict, "expected JSON object")
    name = data.get("graph")
    require(type(name) is str and name in GRAPHS, "unknown graph")
    n, edges, limit = GRAPHS[name]
    unknowns = [axis + str(v) for v in range(4, n+1) for axis in "xyz"]
    metadata = dict(graph=name, n=n, dimension=3, pinned=[1, 2, 3],
                    edges=list(map(list, edges)), unknowns=unknowns, complex_count=limit)
    # Structural equality must distinguish 1 from true and 1.0.
    for key, expected in metadata.items():
        require(json.dumps(data.get(key)) == json.dumps(expected), f"incorrect {key}")
    require(set(data) == metadata.keys() | {"lengths", "boxes", "claimed_real_count", "made_by"},
            "unexpected or missing field")
    require(type(data["made_by"]) is str and data["made_by"].strip(), "missing provenance")
    lengths = data["lengths"]
    require(type(lengths) is list and len(lengths) == len(edges), "length count")
    lengths = tuple(map(rational, lengths))
    require(min(lengths) > 0, "non-positive length")

    count = data["claimed_real_count"]
    require(type(count) is int and 0 < count <= limit and type(data["boxes"]) is list
            and len(data["boxes"]) == count, "incorrect claimed_real_count")
    boxes = []
    for raw in data["boxes"]:
        require(type(raw) is list and len(raw) == len(unknowns), "wrong box dimension")
        box = []
        for pair in raw:
            require(type(pair) is list and len(pair) == 2, "invalid interval")
            lo, hi = map(rational, pair)
            require(lo < hi, "empty interior")
            box.append((lo, hi))
        boxes.append(box)
    require(disjoint(boxes), "boxes overlap")
    return edges, lengths, boxes


def disjoint(boxes):
    # A sweep on x4 skips pairs strictly separated along that axis.
    active = []
    for box in sorted(boxes, key=lambda b: b[0][0]):
        active = [b for b in active if b[0][1] >= box[0][0]]
        for b in active:
            if not any(hi < u or v < lo for (lo, hi), (u, v) in zip(box, b)):
                return False
        active.append(box)
    return True


def frame(edges, lengths):
    """The exact pin has y3 in [y, y+err]. Only this coordinate is uncertain."""
    a, b, c = (lengths[edges.index(edge)] for edge in ((1, 2), (1, 3), (2, 3)))
    x = (a*a + b*b - c*c) / (2*a)
    h2 = b*b - x*x
    require(h2 > 0, "degenerate or impossible pin")
    exact = Fraction(isqrt(h2.numerator), isqrt(h2.denominator))
    if exact**2 == h2:
        zero = Fraction(0)
        return (zero, zero, zero, a, zero, zero, x, exact, zero), zero
    scale = 1 << 192
    y = Fraction(isqrt(floor(h2 * scale**2)), scale)
    err = Fraction(0) if y*y == h2 else Fraction(1, scale)
    zero = Fraction(0)
    return (zero, zero, zero, a, zero, zero, x, y, zero), err


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def preconditioner(matrix, scale):
    """Propose C=Y/d by fixed-point elimination. Check its defect exactly."""
    n = len(matrix)
    bits = 160
    d = 1 << bits
    work = [[x*d//scale for x in row] + [d if i == j else 0 for j in range(n)]
            for i, row in enumerate(matrix)]
    for k in range(n):
        i = max(range(k, n), key=lambda i: abs(work[i][k]))
        work[k], work[i] = work[i], work[k]
        pivot = work[k][k]
        require(pivot, "singular fixed-point pivot")
        base = work[k] = [x*d//pivot for x in work[k]]
        for j, row in enumerate(work):
            if j != k and row[k]:
                work[j] = [x - ((row[k]*y) >> bits) for x, y in zip(row, base)]
    y = [row[n:] for row in work]
    # From here on Y can be arbitrary. Use the original integer matrix,
    # never its rounded version. Defect units are 1/(d*scale).
    cols = list(zip(*matrix))
    defect = [sum(abs(dot(row, col) - (d*scale if i == j else 0))
                  for j, col in enumerate(cols)) for i, row in enumerate(y)]
    return y, d, defect


def enclose(edges, lengths, pin, err, box):
    """Enclose K(B) and bound the inverse norm on B. All scales are exact."""
    centre = pin + tuple((lo+hi)/2 for lo, hi in box)
    radii = [(hi-lo)/2 for lo, hi in box]
    # Store coordinates in units 1/s, squared residuals in units 1/s².
    s = lcm(*(q.denominator for q in (*lengths, *centre, *radii, err)))
    coords = [int(x*s) for x in centre]
    r = [int(x*s) for x in radii]
    e = int(err*s)
    jac, f, df, dj = [], [], [], []
    for (u, v), length in zip(edges, lengths):
        if v <= 3:
            continue
        a, b = 3*(u-1), 3*(v-1)
        diff = [coords[b+i] - coords[a+i] for i in range(3)]
        f.append(dot(diff, diff) - int(length*s)**2)
        df.append(e*(2*abs(diff[1]) + e) if u == 3 else 0)
        row = [0]*len(centre)
        for i, delta in enumerate(diff):
            row[b+i], row[a+i] = 2*delta, -2*delta
        jac.append(row[9:])
        # Each free endpoint contributes three derivatives ±2*(p_v-p_u).
        free = 2 if u > 3 else 1
        dj.append(2*free*(3*free*max(r) + (e if u == 3 else 0)))

    y, d, defect = preconditioner(jac, s)
    # Row sums of |I - C J(B)| are bounded by (defect + |Y| dj) / (d*s).
    # Contraction implies C J is invertible, hence so are C and J.
    # Enclose |C F(m)| using signed cancellation at the nominal pin and df
    # for the additional pin uncertainty. Keep one common denominator d*s².
    q_num = norm = 0
    slack = []
    for row, radius, error in zip(y, r, defect):
        weights = list(map(abs, row))
        q = error + dot(weights, dj)
        require(q < d*s, "contraction fails")
        margin = d*s*radius - abs(dot(row, f)) - dot(weights, df) - q*max(r)
        require(margin > 0, "strict Krawczyk inclusion fails")
        q_num = max(q_num, q)
        norm = max(norm, sum(weights))
        # Spend at most half the margin on changes to non-pin squared lengths.
        slack.append(Fraction(margin, 2*s*s*sum(weights)))
    # With E = I - C J, C = (I - E) J^-1 and J^-1 = (I - E)^-1 C.
    lower = Fraction(s*norm, d*s + q_num)
    upper = Fraction(s*norm, d*s - q_num)
    row_sums = [sum(map(abs, row)) for row in jac]
    j_lo = max(total - delta for total, delta in zip(row_sums, dj))
    j_hi = max(total + delta for total, delta in zip(row_sums, dj))
    condition = (lower*j_lo/s, upper*j_hi/s)
    points = tuple(centre[i:i+3] for i in range(0, len(centre), 3))
    return (points, max(err, *radii)), Fraction(q_num, d*s), lower, upper, condition, min(slack)


def basin(boxes, max_q, inverse_bounds, eps):
    """Try disjoint cubes of radius k times each box's maximum radius R.

    The original test gives ||C F(m)|| < R. The Jacobian error grows by
    at most k, so the contraction is at most k*max_q <= 1/2. For k >= 4
    this leaves room for another k*R/4 of residual after preconditioning.
    """
    centres = [[(lo+hi)/2 for lo, hi in box] for box in boxes]
    radii = [max(hi-lo for lo, hi in box)/2 for box in boxes]
    k = floor(1 / (2*max_q))
    while k >= 4:
        cubes = [[(x-k*r, x+k*r) for x in m] for m, r in zip(centres, radii)]
        if disjoint(cubes):
            extra = min(k*r/(4*b) for r, b in zip(radii, inverse_bounds))
            if extra > eps:
                return k, extra
            break
        k //= 2
    return 1, eps


def verify(data, *, report=False, with_step=False):
    edges, lengths, boxes = parse(data)
    pin, err = frame(edges, lengths)
    records = []
    for index, box in enumerate(boxes, 1):
        try:
            records.append(enclose(edges, lengths, pin, err, box))
        except ValueError as exc:
            raise ValueError(f"box {index} failed {exc}") from exc
    _, q, lo, hi, conditions, slack = zip(*records)
    factor, eps = basin(boxes, max(q), hi, min(slack))
    eps = min(eps, min(lengths)**2 / 2)
    step = Fraction(2) ** (eps.numerator.bit_length() - eps.denominator.bit_length())
    if step > eps:
        step /= 2
    if report:
        print(f"{data['graph']} has at least {len(records)} disjoint nonsingular real roots modulo SE(3)")
        print(f"max contraction <= {ceil(max(q)*10**12)}/10^12")
        for name, low, high in (("||J^-1||_inf", lo, hi), ("cond_inf(J)", *zip(*conditions))):
            first, last = high.index(min(high)), high.index(max(high))
            for k in dict.fromkeys([first, last]):
                print(f"box {k+1} has {floor(low[k])} <= {name} <= {ceil(high[k])}")
        print(f"simultaneous non-pin squared-length perturbation <= {step} in infinity norm"
              f" (radius factor {factor})")
    enclosures = [record[0] for record in records]
    return (enclosures, step) if with_step else enclosures


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?", default=DEFAULT)
    args = parser.parse_args()
    try:
        verify(load(args.path), report=True)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
