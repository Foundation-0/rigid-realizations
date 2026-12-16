"""Binary64 diagnostics only. The rational replay never uses these results."""

from contact import H, L, M, OFFSET
from exact import require


def run():
    require(all(float(x) == x for x in (L, M, H, OFFSET)), "rounded input")
    low = float(L)
    high = low + 2.0**-50
    require(low*low < 52 < high*high, "plane bracket")
    require(high - (high*high - 52)/(2*high) == low and
            low - (low*low - 52)/(2*low) == high and
            (low+high)/2 == high, "rounded plane steps")

    def residual(z):
        square = z*z
        return square*square - float(H)

    mid = float(M)
    a, b = mid - 2.0**-52, mid + 2.0**-52
    require(residual(a) < 0 < residual(b), "quartic bracket")
    newton = b - residual(b)/(4*(b*b)*b)
    trial = newton if a < newton < b else (a+b)/2
    require(trial == newton == mid == (a+b)/2 and residual(trial) == -(2.0**-52),
            "rounded quartic sign")
    if residual(trial) < 0:
        a = trial
    else:
        b = trial
    require(a == M and a < b and M**4 > H, "post-update interval should have no root")
    heights = [1.0 - float(d) for d in (OFFSET, 0, -OFFSET)]
    require(heights == [1.0]*3, "merged tangencies")
    return dict(plane_bracket=[low.hex(), high.hex()], capsule_trial=trial.hex(),
                capsule_residual=residual(trial).hex(), height=heights[0].hex())
