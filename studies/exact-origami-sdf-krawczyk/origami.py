"""Projective quaternion closure of planar crease fans, in a flat-state chart."""
from itertools import product

from boxes import Ball, krawczyk
from exact import Q, census, certify, evaluate, isolate, remainder, require, trim


def angle(t):
    """Unit vector for the angle with tangent of half angle t."""
    return Q(1-t*t, 1+t*t), Q(2*t, 1+t*t)


def turn(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def neg(a):
    return -a[0], -a[1]


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def sectors(axes):
    rays = list(zip(axes, axes[1:]+axes[:1]))
    require(all(dot(u, u) == 1 and cross(u, v) > 0 for u, v in rays), "improper sector")
    require(sum(u[1] <= 0 < v[1] for u, v in rays) == 1, "winding")
    return [(dot(u, v), cross(u, v)) for u, v in rays]


def kawasaki(axes):
    angles = sectors(axes)
    for parity in (0, 1):
        u = (1, 0)
        for v in angles[parity::2]:
            u = turn(u, v)
        if u != (-1, 0):
            return False
    return True


A = (Q(1), Q(0))
B, V = angle(Q(1, 2)), angle(Q(2, 3))
C, S = turn(B, V), neg(V)
K = (A, B, C, S)
GENERAL = (A, B, C, (Q(0), Q(-1)))
U, DELTA = Q(11, 36), Q(1, 2**54)


def perturbed(h):
    w = (U+h)/(1-U*h)
    return A, angle(U), turn(angle(U), angle(U)), neg(angle(w))


NEAR = perturbed(DELTA)
MIURA = (B, neg(A), (B[0], -B[1]), A)
E = turn(neg(S), angle(1))
F = turn(E, V)
D = neg(turn(neg(S), V))
SIX = (A, B, C, E, F, D)


def four(axes, b):
    a, u, v, d = axes
    p = cross(u, a)*cross(u, d)
    q = cross(v, d)*cross(v, a)
    r = cross(u, a)*cross(v, d)
    t = p+q-2*r*dot(u, v)
    return [p, 2*r, q+t*b*b]


def loop(axes, b, slopes, partial=None):
    w, x, y, k = 1, 0, 0, 0
    for i, ((u, v), t) in enumerate(zip(axes, slopes, strict=True)):
        h = int(i != partial)
        if not h:
            t = 1
        w, x, y, k = (w*h-b*b*t*(x*u+y*v), x*h+t*(w*u-b*b*k*v),
                      y*h+t*(w*v+b*b*k*u), k*h+t*(x*v-y*u))
    return w, x, y, k


def components(axes, b, ratio, z):
    """Middle product (w,b*x,b*y,b²*k), with c=b*z, e=c, f=b*ratio."""
    a, d = axes[0], axes[-1]
    slopes = [1, z] if len(axes) == 4 else [1, z, z, ratio]
    w, x, y, k = loop(axes[1:-1], b, slopes)
    h = cross(a, d)*w + dot(a, d)*b*b*k
    left, right = -cross((x, y), d), -cross(a, (x, y))
    return k*h-left*right, left, right, h, k


def polynomials(axes, b, ratio=0):
    # Middle entries have degree <= 2, the determinant has degree <= 4.
    # Recover coefficients by exact central differences.
    values = [components(axes, b, ratio, i) for i in range(-2, 3)]
    out = []
    for m, n, o, p, q in zip(*values):
        d4 = Q(m-4*n+6*o-4*p+q, 24)
        d3 = Q(q-m-2*(p-n), 12)
        out.append(trim([o, Q(p-n, 2)-d3, Q(p+n, 2)-o-d4, d3, d4]))
    if len(axes) == 4:
        g, _, right, h, _ = out
        require(g == trim(four(axes, b)), "two closure reductions disagree")
        # Huffman's opposite-crease relation, cleared of denominators.
        u, v, w, x = [angle[1] for angle in sectors(axes)]
        residual = [Q(0)]*3
        for factor, poly in ((w*x*(1+b*b)-u*v*b*b, right), (-u*v, h)):
            for i, a in enumerate(poly):
                for j, c in enumerate(poly):
                    residual[i+j] += factor*a*c
        require(not remainder(residual, g), "opposite crease relation")
    return out


def vector(axes, b, ratio, point, partial=None, drive=1):
    """Vector part of the full loop divided by b,b,b². Differentiate one factor."""
    left, z, right = point
    slopes = [left, drive, z, right] if len(axes) == 4 else [left, drive, z, z, ratio, right]
    return loop(axes, b, slopes, partial)[1:]


def verify_loop(axes, b, ratio, box, drive=1):
    partials = [vector(axes, b, ratio, box, i, drive) for i in (0, 2, len(axes)-1)]
    if len(axes) == 6:
        extra = vector(axes, b, ratio, box, 3, drive)
        partials[1] = [a+d for a, d in zip(partials[1], extra)]
    jac = list(zip(*partials))
    krawczyk(box, vector(axes, b, ratio, [x.m for x in box], drive=drive), jac)


def branches(name, axes, b, expected, ratio=0, bits=44):
    """Sturm exhaustion, a finite chart check and independent full-loop inclusion."""
    g, left, right, h, _ = polynomials(axes, b, ratio)
    census(name, g, expected)
    brackets = isolate(g, bits)
    require(len(brackets) == expected, name+" count")
    rows = []
    for i, (lo, hi) in enumerate(brackets):
        label = name+"-"+str(i)
        certify(label, g, lo, hi)
        z = Ball((lo+hi)/2, (hi-lo)/2)
        den = evaluate(h, z)
        require(abs(den.m) > den.r, "half-turn outside chart")
        mid = [Q(evaluate(left, z.m), den.m), z.m, Q(evaluate(right, z.m), den.m)]
        box = [Ball(x, 65536*z.r) for x in mid]
        # Inclusion of the lifted scalar root ties both independent tests together.
        for idx, p in ((0, left), (2, right)):
            require(abs(evaluate(p, z) - mid[idx]*den) < box[idx].r*(abs(den.m)-den.r),
                    "lift outside loop box")
        if len(axes) == 6:
            eps = Q(1, 2**50)
            verify_loop(axes, Ball(b, eps), Ball(ratio, eps), box)
        else:
            verify_loop(axes, b, ratio, box)
        rows.append(box)
    for first, second in zip(rows, rows[1:]):
        require(first[1].ends()[1] < second[1].ends()[0], "overlapping modes")
    return rows


def signs(box):
    return ''.join('+' if x.m > x.r else '-' if x.m < -x.r else '?' for x in box)


def show(boxes):
    return [[x.ends() for x in box] for box in boxes]


def crimp(axes, pattern):
    """Explore every local minimum. A larger cosine means a smaller sector."""
    require(kawasaki(axes) and len(axes) == len(pattern) and set(pattern) <= set("+-"),
            "expected a Kawasaki fan with fixed signs")

    def reduce_angles(angles, folds):
        if len(angles) == 2:
            return angles[0] == angles[1] and folds[0] == folds[1]
        for i in range(len(angles)):
            ordered = angles[i:]+angles[:i]
            signs = folds[i:]+folds[:i]
            a, b, c = ordered[:3]
            if signs[1] != signs[2] and b[0] >= max(a[0], c[0]):
                merged = turn(turn(a, (b[0], -b[1])), c)
                require(merged[1] > 0 or merged == (-1, 0), "invalid crimp")
                if reduce_angles([merged]+ordered[3:], signs[0]+signs[3:]):
                    return True
        return False

    return reduce_angles(sectors(axes), pattern)


def tolerance():
    theta = (Q(15, 17), Q(8, 17))
    psi = (Q(1073, 1105), Q(264, 1105))
    drive = Q(56, 33)
    corners = {}
    for i, j in [*product((-1, 1), repeat=2), (0, Q(1, 2)), (0, 0)]:
        u, v = angle(Q(i, 64)), turn(psi, angle(Q(j, 4096)))
        axes = A, turn(theta, u), turn(theta, theta), neg(turn(theta, v))
        alpha, beta, _, _ = sectors(axes)
        p, r, s = four(axes, drive)
        margin = theta[1]**2 - (1+drive**2)*v[1]**2 + drive**2*u[1]**2
        require(r*r/4-p*s == alpha[1]*beta[1]*margin, "sector discriminant")
        if i:
            require(margin > 0 and p > 0 and r < 0 and s > 0 and four(axes, 0)[2] < 0,
                    "corner failed")
            name = "corner_%d_%d" % (i, j)
            corners[name] = dict(margin=margin, boxes=show(branches(name, axes, drive, 2)))
        elif j:
            census("loss", [p, r, s], 0)
            require(margin < 0, "missing interior loss")
            loss = margin
        else:
            census("lock", [p, r, s], 1)
            require(margin == 0, "missing fold")
            z = Q(33, 34)
            q = four(axes, Q(0))[2]
            t = (s-q)/drive**2
            require(s > 0 and t > 0 and p+r*z+s*z*z == r+2*s*z == 0, "fold derivatives")
            _, left, right, h, k = components(axes, drive, 0, z)
            require(h == left == 0 and right != 0, "reciprocal chart")
            # At d = infinity use (0,D) as the last quaternion.
            a = drive*k/right
            require(vector(axes, drive, 0, (k/right, z, 1), partial=3) == (0, 0, 0),
                    "fold lift")
            # Augment g by g_z and free lambda = b². g_lambda and g_zz are nonzero.
            radius = Q(1, 2**14)
            x, lam = Ball(z, radius), Ball(drive**2, radius)
            coeff = q+t*lam
            krawczyk([x, lam], [0, 0],
                     [[r+2*coeff*x, t*x*x], [2*coeff, 2*t*x]])
            certify("lock-z", [r, 2*s], *x.ends())
            certify("lock-drive2", [r*r-4*p*q, -4*p*t], *lam.ends())
    return dict(corners=corners, lost_margin=loss, lock=[a, drive, drive*z, "pi"])


def remote():
    """At b=f=0 the raw quartic has two additional roots away from the flat fan."""
    axes = A, C, E, D
    const = sum(four(axes, Q(0)))
    quad = sum(four(axes, Q(1)))-const
    require(const*279 == -281*quad != 0, "remote polynomial")
    census("collapsed", [0, 0, const, 0, quad], 3)
    boxes = []
    for i, (lo, hi) in enumerate(isolate([const, 0, quad], 40)):
        certify("remote-"+str(i), [const, 0, quad], lo, hi)
        c = Ball((lo+hi)/2, (hi-lo)/2)
        _, x, y, h, _ = components(axes, c, 0, Q(1))
        require(abs(h.m) > h.r and abs(c.m) > 1, "remote lift")
        box = [Ball(q, Q(1, 2**28)) for q in ((c*x).m/h.m, c.m, (c*y).m/h.m)]
        for idx, p in ((0, x), (2, y)):
            require(abs(c*p - box[idx].m*h) < box[idx].r*(abs(h.m)-h.r), "remote box")
        # Raw tan-half-angle variables a,c,d with independent small drives b,f.
        near_zero = Ball(0, Q(1, 2**50))
        verify_loop(SIX, 1, near_zero, box, drive=near_zero)
        boxes.append(box)
    require(len(boxes) == 2, "remote count")
    return show(boxes)


def split():
    # Make the shared crease the drive at each vertex, with opposite outward rays.
    fans = (C, S, A, B), (D, neg(S), E, F)
    require(all(kawasaki(ax) for ax in fans), "split sector sums")
    modes = (((Q(1, 7), Q(-1, 7), 1), (2, 2, -1)),
             ((Q(1, 5), Q(-1, 5), 1), (5, 5, -1)))
    for axes, slopes in zip(fans, modes):
        for l, z, r in slopes:
            for b in (0, 1):  # affine in b² after scaling the vector components
                require(vector(axes, b, 0, (l, z, r)) == (0, 0, 0), "seam slopes")
    results = {}
    for label, b in (("flat", Q(0)), ("fold", Q(1, 4))):
        left, right = [branches("split%d-" % i + label, ax, b, 2)
                       for i, ax in enumerate(fans)]
        for ax, rows in zip(fans, (left, right)):
            for l, z, r in rows:
                require(crimp(ax, signs([l, Ball(1), z, r])), "split crimp")
        # Reassemble perimeter order A,B,C,E,F,D. The two seam factors cancel.
        pairs = [[x[1], x[2], x[0], y[1], y[2], y[0]] for x, y in product(left, right)]
        require(len({signs(p) for p in pairs}) == 4, "split assembly")
        passes = [signs(p) for p in pairs if crimp(SIX, signs(p))]
        require(passes == ["-++-++"], "recombined crimp")
        results[label] = {signs(p): [x.ends() for x in p] for p in pairs}
        results["perimeter_crimps"] = passes
    return results


def run():
    continuous_six()
    results = {}
    for name, axes, flat_foldable in (("k", K, True), ("miura", MIURA, True),
                                      ("general", GENERAL, False), ("near", NEAR, False),
                                      ("six", SIX, True)):
        require(kawasaki(axes) == flat_foldable, "sector test")
        result = dict(axes=axes)
        for label, b in (("flat", Q(0)), ("fold", Q(1, 4))):
            n = 4 if b and axes == SIX else 2
            roots = branches(name+"-"+label, axes, b, n, Q(1, 2),
                             bits=88 if axes == NEAR else 44)
            if axes in (SIX, K):
                patterns = [signs([l, Ball(1), z, z, Ball(Q(1, 2)), r] if axes == SIX
                                  else [l, Ball(1), z, r]) for l, z, r in roots]
                require(all(crimp(axes, pat) == (axes == K) for pat in patterns),
                        "local fold assignment")
                result[label+"_signs"] = patterns
            if axes == NEAR:
                require(signs(roots[1]) == "-++", "wrong exact near-flat mode")
            if axes == MIURA:
                require(vector(axes, b, 0, (0, 0, 1)) == (0, 0, 0), "straight fold")
            result[label] = show(roots)
        results[name] = result
    before = branches("before", perturbed(4*DELTA), Q(1, 4), 2, bits=88)
    require(signs(before[1]) == "-++", "wrong initial mode")
    results["before"] = dict(axes=perturbed(4*DELTA), fold=show(before))
    return dict(vertices=results, remote=remote(), split=split(), tolerance=tolerance())


def continuous_six():
    # In x=b² the determinant has degree at most 3. Four evaluations
    # establish these identities, including the leading z coefficient.
    for b in range(4):
        x = b*b
        g = polynomials(SIX, b, Q(1, 2))[0]
        tests = [-13801-9378*x+206631*x*x, 2831-369*x, -32089+156646*x-10849*x*x]
        require([16900*evaluate(g, z) for z in (-3, 0, 1)] == tests, "quartic signs")
        require(16900*(g[4] if len(g) == 5 else 0) == x*(10044-1156*x), "leading term")
    require(206631 < 13801*256 and 369 < 2831*16 and 156646 < 32089*16 and
            1156 < 10044*16, "signs on drive interval")
