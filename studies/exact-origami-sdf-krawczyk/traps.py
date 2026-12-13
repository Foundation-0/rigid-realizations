"""Deliberate binary64 failures, run separately from the rational checks."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import contact_traps
from exact import require
from origami import DELTA, U, cross, four, neg, turn


def direction(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def continuation():
    u = float(U)
    ray = direction(u)
    z = 0.0
    for h in (4*float(DELTA), float(DELTA)):
        last = neg(direction((u+h)/(1-u*h)))
        axes = ((1.0, 0.0), ray, turn(ray, ray), last)
        p, r, s = four(axes, 0.25)
        for _ in range(2):
            z -= ((s*z+r)*z+p)/(2*s*z+r)
        require((s*z+r)*z+p == 0, "nonzero machine residual")
        yield cross(ray, last), z


def main():
    (first, before), (last, after) = continuation()
    require(first < 0 and before > 0 and last == 2.0**-54 and after < 0, "mode jump")
    print("origami", first.hex(), before.hex(), last.hex(), after.hex())
    c = contact_traps.run()
    print("contact", *c["plane_bracket"], c["capsule_trial"], c["capsule_residual"], c["height"])


if __name__ == "__main__":
    main()
