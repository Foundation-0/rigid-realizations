"""Convert explore.c output into trial boxes. Only verify.py establishes claims."""

import argparse
import json
import sys
from decimal import Decimal as D, localcontext
from fractions import Fraction
from pathlib import Path

PIN = {(1, 2): D("1.2"), (1, 3): D(".87"), (2, 3): D(".87")}
DEGREE = {8: 160, 9: 640, 10: 2560}
GRID = 10**24
HALF = 10**10  # half-width 10^-14


def refine(bars, free):
    """High precision Newton polish in the explorer's rational frame."""
    m = len(free)
    for _ in range(7):
        points = list(map(D, ["0", "0", "0", "1.2", "0", "0", ".6", ".63", "0"])) + free
        a = []
        for (u, v), length in bars.items():
            row = [D(0)] * (m + 9)
            residual = length**2
            for k in range(3):
                i, j = 3*u - 3 + k, 3*v - 3 + k
                d = points[i] - points[j]
                row[i], row[j] = d, -d
                residual -= d*d
            a.append(row[9:] + [residual / 2])
        for j in range(m):
            p = max(range(j, m), key=lambda i: abs(a[i][j]))
            a[p], a[j] = a[j], a[p]
            for i in range(j+1, m):
                if a[i][j]:
                    ratio = a[i][j] / a[j][j]
                    for k in range(j+1, m+1):
                        a[i][k] -= ratio * a[j][k]
        delta = [D(0)] * m
        for i in reversed(range(m)):
            rhs = a[i][m] - sum(a[i][j]*delta[j] for j in range(i+1, m))
            delta[i] = rhs / a[i][i]
            free[i] += delta[i]
        if max(map(abs, delta)) < D("1e-31"):
            return tuple(round(x * GRID) for x in free)
    raise ValueError("polish failed")


def read_block(header, stream):
    n, count = map(int, header.split())
    bars = {}
    for _ in range(3*n - 9):
        u, v, length = next(stream).split()
        bars[int(u), int(v)] = D(length)
    with localcontext() as ctx:
        ctx.prec = 56
        centres = sorted({refine(bars, list(map(D, next(stream).split()))) for _ in range(count)})
    boxes = []
    for point in centres:
        for sign in (1, -1):
            x = [sign*t if i % 3 == 2 else t for i, t in enumerate(point)]
            boxes.append([[f"{v-HALF}/{GRID}", f"{v+HALF}/{GRID}"] for v in x])
    edges = sorted(PIN | bars, key=lambda e: (max(8, e[1]), e))
    lengths = [str(Fraction((PIN | bars)[e])) for e in edges]
    return dict(graph=f"G{DEGREE[n]}", dimension=3, n=n, edges=edges, lengths=lengths,
                pinned=[1, 2, 3], unknowns=[c+str(i) for i in range(4, n+1) for c in "xyz"],
                complex_count=DEGREE[n], claimed_real_count=len(boxes),
                made_by="explore.c and generate.py v1, Codex for @ahrazzle, 2026-12-12",
                boxes=boxes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for header in sys.stdin:
        data = read_block(header, sys.stdin)
        path = args.output / (data["graph"].lower() + ".json")
        boxes = data.pop("boxes")
        # One box per line for inspection and line-oriented diffs.
        head = json.dumps(data, indent=2)[:-2]
        body = ",\n".join("    " + json.dumps(box, separators=(",", ":")) for box in boxes)
        path.write_text(head + ',\n  "boxes": [\n' + body + '\n  ]\n}\n', encoding="utf-8")
        print(path, len(boxes), "trial boxes")


if __name__ == "__main__":
    main()
