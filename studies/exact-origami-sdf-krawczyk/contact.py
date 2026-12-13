"""Signed Euclidean gaps on three fixed-orientation slices. See CONTACT.md."""

from exact import Q, census, certify, require, sturm, variations

N = (Q(3, 5), Q(4, 5), Q(0))
L = Q(8118979690322419, 2**50)
M = 1 + Q(19, 2**31)
H = 1 + Q(76, 2**31) + Q(1, 2**51)
OFFSET = Q(1, 2**61)


def support(name, degree, power, lo, hi):
    """Separate the outward support value from the negative algebraic root."""
    poly = [-power] + [0] * (degree - 1) + [1]
    require(0 < lo < hi, name)
    census(name, poly, 2)
    certify(name, poly, lo, hi)
    certify(name + "-back", poly, -hi, -lo)
    return poly


def plane():
    # Support of diag(2,1,3/2) times the unit ball in direction 5N.
    axes = (2, 1, Q(3, 2))
    power = sum((a * 5 * n)**2 for a, n in zip(axes, N))
    step = Q(1, 2**50)
    lo, hi = L + step / 4, L + step / 2
    support("plane", 2, power, lo, hi)

    # Both exact Newton steps lie strictly between adjacent machine numbers.
    for z in (L, L + step):
        require(L < z - (z*z - power) / (2*z) < L + step, "plane Newton")
    gap = ((L - hi) / 5, (L - lo) / 5)
    require(-Q(1, 10**12) < gap[0] < gap[1] < 0, "plane penetration")
    return dict(offset=L, normal=N, gap=gap)


def capsule():
    # F(x,y,z) = x^4/Nx^2 + y^4/Ny^2 + z^4. Check support and gradient at N.
    nx, ny, _ = N
    require(nx**4 / nx**2 + ny**4 / ny**2 == 1, "quartic ray")
    require((4*nx**3 / nx**2, 4*ny**3 / ny**2, 0) == tuple(4*c for c in N),
            "quartic normal")
    lo, hi = M - Q(1, 2**56), M - Q(1, 2**58)
    poly = support("capsule", 4, H, lo, hi)
    radius = Q(1, 4)
    gap = (M - hi, M - lo)
    require(0 < gap[0] < gap[1] and M**4 > H, "capsule separation")
    # Check both the original Newton bracket and what survives the update.
    step = Q(1, 2**52)
    require(M - step + radius > hi, "outside capsule projection regime")
    chain = sturm(poly)
    left, mid, right = (variations(chain, z) for z in (M-step, M, M+step))
    require(left == mid + 1 and mid == right, "lost root")
    return dict(axis_offset=M + radius, radius=radius, normal=N, gap=gap,
                midpoint_residual=M**4 - H)


def sweep(dy):
    """Two homothetic ellipsoids with combined semiaxes (2,1,3/2)."""
    y = 1 - dy
    poly = [4 * (y*y - 1), 0, 1]
    roots = 1 + (dy > 0) - (dy < 0)
    census(("miss", "tangent", "crossing")[roots], poly, roots)
    result = dict(height=y, min_gap=y-1, roots=roots)
    if dy < 0:
        return result
    if dy == 0:
        require(poly == [0, 0, 1], "double contact")
        certify("tangent", [0, 1], -OFFSET, OFFSET)  # square-free part of x^2
        return dict(result, normal=(0, 1, 0))

    unit = Q(1, 2**29)
    lo, hi = unit * (1 - OFFSET / 2), unit
    require(-poly[0] == unit**2 * (1 - OFFSET / 2), "grazing discriminant")
    certify("entry", poly, -hi, -lo)
    certify("exit", poly, lo, hi)
    # Normalise (x/4,y,0) at either root, where x² = -poly[0].
    require(0 < y < 1 and y*y < y*y - poly[0]/16 < 1, "normal length")
    require(-Q(1, 10**12) < y-1 < 0, "missed penetration")
    return dict(result, entry_normal=((-hi/(4*y), -lo/4), (y, 1), (0, 0)),
                exit_normal=((lo/4, hi/(4*y)), (y, 1), (0, 0)))


def run():
    require(sum(c*c for c in N) == 1, "unit normal")
    return dict(plane=plane(), capsule=capsule(), crossing=sweep(OFFSET),
                tangent=sweep(Q(0)), miss=sweep(-OFFSET))
