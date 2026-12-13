# Can both directions be recovered from separate starts?

Fix the planar crease directions
`A=(1,0)`, `B=(3,4)/5`, `C=(-33,56)/65`.
The last ray is `D=(-5,-12)/13` in K and `D=(0,-1)` in G.
If the first two sector angles are α and β, K places D at π + β.
G breaks this alternating sector sum. Each drive is `b=n/128` with
`1 ≤ |n| ≤ 64`. The unknown is the ratio `z=c/b` of adjacent fold
half-angle tangents.

Let `U=R_B(b)R_C(c)`. Closure requires `A·UD=A·D`. Conversely, rotate
UD back to D about A. This leaves a rotation fixing D, which the last
crease cancels. Both rotations are unique modulo full turns since A and
D are nonparallel.

The Python oracle evaluates `(A·D−A·UD)(1+b²)(1+c²)/(2b²)` by Rodrigues'
formula at z = −1, 0 and 1 and interpolates the quadratic. C expands
the same expression using the signed planar determinant [ , ].

```
P = [B,A][B,D]       Q = [C,D][C,A]       R = [B,A][C,D]
T = P + Q − 2R(B·C)
g(z) = P + 2Rz + (Q + Tb²)z²
```

Both roots have finite lifts. The sign tests put them in (−4,0) and
(0,4), and in K they are exactly −2 and 1/7. The squared scalar part
of the unit quaternion of U is `(1−bc B·C)²/((1+b²)(1+c²))`. In G this
is positive since |bc| < 1. In K it is at least `(21/26)²/(5/2)` since
|c| ≤ 1 and B·C = 5/13. In each case it exceeds `(A·D)²`, so U and its
inverse move every unit vector by less than `2√(1−(A·D)²)`. A half turn
at A or D would require precisely this chord for D or A, respectively.

## Replay

Each output row gives the geometry, n, then the centre and margin of
the negative and positive roots in that order. Take `H=16384`,
`x=Hz` and `f(x)=65²·128²·H² g(x/H)`. Python bisects both brackets.
C starts integer Newton at x/H = −4, −3, 1 and 2 and requires the two
starts per side to recover the same floor m, checked by signs at m and
m+1. The box has centre m and radius 2 in x. Strict Krawczyk inclusion
with preconditioner `1/f'(m)` follows from the positive integer margin

```
2 |f'(m)| − |f(m)| − 8 |leading coefficient of f|.
```

The disjoint boxes exhaust the quadratic. The search checks |x| ≤ 4H
before each step. Even including the two neighbouring grid points,
|f(x)| is bounded by `65²·128² (2|x|² + 2H|x| + H²) < 2^60` because
|P|, |Q|, |R| ≤ 1 and |T| ≤ 4. Derivatives stay below 2^46 in magnitude.
The integer step divides by a nonzero integer so the subtraction also
fits in signed 64 bits.

One timed solve covers both roots at one signed drive and geometry.
`--bench` repeats the 256 inputs 2,048 times, checking a checksum of
the margins against the printed pass. CPU time excludes geometry setup
and printing. The two signs of b share a reduced polynomial, and K's
ratio polynomial is independent of b. The rate measures this repeated
closure calculation, with no search over crease patterns.
