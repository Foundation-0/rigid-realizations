"""Negative controls and differential tests, also active under python -O."""
import ast
from itertools import product
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boxes import Ball, krawczyk
from exact import Q, certify, count, evaluate, require
from origami import K, sectors, verify_loop


def rejected(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise RuntimeError(f"{function.__name__} accepted a bad case")


def python_checks():
    for name in ("proof", "exact", "boxes", "origami", "contact", "sweep"):
        tree = ast.parse((HERE / (name+".py")).read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), "bare assertion")
            if isinstance(node, ast.Constant):
                require(type(node.value) is not float, "float literal in proof")
            if isinstance(node, ast.Name):
                require(node.id != "float", "float conversion in proof")
    rejected(count, [0])
    rejected(count, [1, 2, 0.0])
    rejected(certify, "bad", [-1, 1], 0, 1)
    rejected(certify, "bad", [-1, 0, 1], -2, 2)
    rejected(certify, "bad", [0, 0, 1], -1, 1)
    rejected(certify, "bad", [0, 2, 1], -1, 1)  # strict inclusion fails at equality
    rejected(certify, "bad", [0, 1], 1, -1)
    rejected(sectors, K[::-1])
    rejected(krawczyk, [Ball(0, 1)], [0], [[0]])
    rejected(verify_loop, K, Q(1, 4), 0, [Ball(0, Q(1, 100))]*3)


def check_transform(local):
    # Check the change of variable by polynomial identity at d+1 distinct points.
    roots = (HERE / "roots.txt").read_text(encoding="ascii").splitlines()
    for row, raw in zip(local.splitlines(), roots, strict=True):
        name, d, *coeffs = row.split()
        label, lo, hi, *original = raw.split()
        a, p = list(map(int, coeffs)), list(map(int, original))
        require(name == label and len(a) == len(p) == int(d)+1, "row mismatch")
        m, r = (Q(lo)+Q(hi))/2, (Q(hi)-Q(lo))/2
        ratio = a[-1]/(p[-1]*r**int(d))
        require(ratio > 0, "orientation")
        for u in range(-1, int(d)):
            require(evaluate(a, u) == ratio*evaluate(p, m+r*u), "bad local coordinates")


def c_checks(exe):
    for row in ("", "x 1 0", "x 2 0 1 0", "x 1 0 1\nx 1 0 1", "x 1 1 1",
                "x 1 0 1 trailing", "x 2 0 2 1", "x 2 -1 0 4", "x 1 0 1\x00",
                "x 1 0 "+str(2**450)):
        r = subprocess.run([exe], input=row, text=True, capture_output=True)
        require(r.returncode == 1 and r.stderr.startswith("replay: "), "bad rejection")
    rows, expected = [], []
    for d in range(1, 5):
        for p in product((-1, 0, 1), repeat=d+1):
            if p[-1]:
                name = "p"+str(len(rows))
                rows.append(" ".join(map(str, [name, d, *p])))
                expected.append(f"{name} {count(p)}\n")
    result = subprocess.run([exe, "--count"], input="\n".join(rows), text=True,
                            stdout=subprocess.PIPE, check=True)
    require(result.stdout == "".join(expected), "differential Sturm test")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        python_checks()
        check_transform(Path(sys.argv[1]).read_text(encoding="ascii"))
    else:
        c_checks(sys.argv[2])
