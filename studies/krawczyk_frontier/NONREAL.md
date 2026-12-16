# Why the G160 count is locally exact

**Claimed.** The G160 certificate has 144 real solutions and 16 further
nonreal solutions. Both counts persist throughout the closed cube of changes
to the 15 unpinned squared lengths printed by the checker. This excludes an
improvement within that cube. Whether there are lengths giving more real
solutions elsewhere remains open. No singularity or cusp is inferred.

Run from this directory with standard-library Python.

```sh
python3 -IB complex_seeds.py | cmp - certificates/nonreal.json
python3 -IB nonreal.py
```

The generator starts from four approximate complex solutions near
[Besevic's Table 1](https://hexagonmath.org/pdf/2612.00246v2#page=3)
with lengths divided by 100. It applies decimal Newton iteration at the
study lengths and generates the conjugates and reflections. The checker
uses no generator code. It checks each of the 16 boxes separately.

## Exact interval test

Write each free coordinate as a real and imaginary pair. The file
`nonreal.json` stores the integer pairs in `centres` in the unknown order
of `g160.json`. Divide by `scale` and use the same rational half-width
`radius` for all 30 real components. The test requires disjoint closed boxes
and an imaginary component excluding zero in every box.

In complex coordinates the distance equation uses the polynomial sum of
squares without conjugation. In real coordinates each difference $a+ib$
contributes $(a^2-b^2,2ab)$, with derivative block
$2((a,-b),(b,a))$ and opposite signs at the endpoints.
A box of radius $r$ and a pinned height error bounded by $e$ give a
Jacobian perturbation of at most $48\max(r,e)$ in infinity norm. Each
row has at most 12 nonzero entries, each changing by at most
$4\max(r,e)$. At the centre the height uncertainty adds at most
$e(2\max(|a|,|b|)+e)$ to either residual component on the affected bars.
Let $p$ be the maximum such bound.

For the nominal centre derivative $J$ and residual $f$, the checker uses
a rational matrix $C$. Put

$$
q=\|I-CJ\|_\infty+48\max(r,e)\|C\|_\infty.
$$

It verifies positive slack in

$$
\|Cf\|_\infty + (p+\delta)\|C\|_\infty + qr < r
$$

for simultaneous additive changes bounded by $\delta$ in each unpinned
squared length. This proves strict Krawczyk inclusion and $q<1$. Thus the
preconditioned fixed-point map contracts, the enclosed root is unique and
the derivative stays invertible. The reported dyadic radius also respects
the real checker and positivity of the squared lengths.

## Why these 160 exhaust the fibre

Here is a degree bound for this graph alone. Use the four missing squared
distances $A,B,C,D$ on pairs $17,18,24,25$ as in
[Besevic, section 2.1](https://hexagonmath.org/pdf/2612.00246v2#page=3).
They complete a chain of five-point distance matrices.

| Labels | Missing squared distances used |
| --- | --- |
| 12347 | A, C |
| 12457 | A, C, D |
| 12578 | A, B, D |
| 12568 | B, D |

Each five-point Cayley–Menger determinant vanishes in three dimensions.
Each variable occurs at most twice in a determinant term, once per
symmetric entry. The [multihomogeneous Bézout bound, Theorem 1.5 of Cucker and Malajovich](https://pmu.uy/pmu13/pmu13.pdf#page=113)
with one variable per group therefore gives at most

$$
[ABCD]\;2^4(A+C)(A+C+D)(A+B+D)(B+D) = 16\cdot5 = 80
$$

isolated complex distance tuples.

First consider simple pinned roots with all tetrahedra nondegenerate.
A distance tuple from such a root reconstructs at most two pinned placements.
The three distances from point 4 to the fixed triangle 123 determine it
up to reflection. Then the
tetrahedra 1234, 1247, 1257 and 1258 determine points 7, 5, 8 and 6
respectively. Subtracting one squared-distance equation from the other
three gives an invertible linear system for the next point. The remaining
equation holds precisely when the five-point determinant vanishes, by the
Schur complement of the tetrahedron's nonsingular Gram matrix.
This reconstruction works locally for all nearby tuples satisfying the
determinants, with either local choice of square root for point 4.
Thus each such tuple is isolated, since a simple pinned root is isolated.
There are at most 160 such placements.

The same bound holds for any finite collection of simple pinned roots.
Vary the three pin coordinates $x_2,x_3,y_3$ and the 15 other squared
lengths together over the complex numbers. Near each simple root these
parameters give local coordinates on the 18-dimensional space of framed
placements by the inverse function theorem. Vanishing of any tetrahedron
volume is a proper polynomial condition there. An arbitrarily small
perturbation avoids all these conditions simultaneously on the finitely
many branches, retaining all the roots in disjoint neighbourhoods.

Finally suppose an extra root existed at a parameter with 160 simple roots.
Even if the extra root were singular, we could perturb its framed placement
slightly to make its pinned derivative invertible. The determinant is a
nonzero polynomial since there is a certified simple root. The new pin
and squared lengths would still retain the original 160 simple branches
away from this extra root, contradicting the bound. This also excludes
additional positive-dimensional components.
