# Checking a spatial real-root count

[verify.py](verify.py) reads the rational lengths and closed boxes in the
[repository format](../../NOTE.md). Each box is counted once, including
each reflected box separately. The three complex counts come from
[Grasegger, Koutschan and Tsigaridas, Table 16](https://arxiv.org/pdf/1710.08237#page=22).
[test_verify.py](test_verify.py) checks the graph identifications by relabelling
and encoding each edge $i<j$ at bit $(j-1)(j-2)/2+i-1$, counting from bit
zero. The real lower bounds use no
assumption about the number of complex roots.

## One real root per box

Fix vertices 1, 2 and 3 at the origin, on the positive $x$ axis and in the
$xy$ plane with positive $y$, respectively. Non-collinearity makes this
representative unique modulo direct motions. The law of cosines fixes the
third vertex's $x$ coordinate. Integer square roots give its height exactly when rational and otherwise enclose it
between $h$ and $h+e$ with $e\le 2^{-192}$. For every remaining edge use
$F_{uv}=\|p_v-p_u\|^2-\ell_{uv}^2$, with Jacobian $J$ in the free coordinates.

Let $m$ be a box centre, $r_i$ its coordinate radii and $R=\max_i r_i$.
Compute $F_0,J_0$ at $(m,h)$. For an edge with $t$ free endpoints, write
$a=e$ if it meets vertex 3 and $a=0$ otherwise. The uncertainty in
$F(m)$ is at most $b=a(2|y_v-y_u|+a)$ using the nominal coordinates.
The absolute row sum of $J-J_0$ throughout the box is at most
$w=2t(3tR+a)$, since the free derivatives are signed copies of $2(p_v-p_u)$.

Fixed-point elimination proposes a dyadic matrix $C$. Using exact rational
arithmetic, the checker recomputes the defect against the original $J_0$.
With absolute values taken entrywise it tests

$$
q_i=\sum_j |I-CJ_0|_{ij} + (|C|w)_i < 1,\qquad
|(CF_0)_i|+(|C|b)_i+q_iR < r_i.
$$

The second inequality puts the Krawczyk enclosure strictly inside the
box. The first makes $x\mapsto x-CF(x)$ a contraction and makes $CJ$
invertible everywhere in the box. Thus both $C$ and $J$ are invertible
and the unique fixed point is a real zero. Any infinitesimal motion of
the pinned triangle extends to a rigid motion of space. Subtracting it
leaves a vector in the kernel of $J$, hence zero. For distinctness the
checker sweeps the first coordinate, requiring strict interval separation
in some coordinate for every pair still active. Touching boxes fail.

## Conditioning and a common neighbourhood

With $q=\max_i q_i$, the infinity norm of the inverse lies between
$\|C\|_\infty/(1+q)$ and $\|C\|_\infty/(1-q)$ by writing
$C=(I-E)J^{-1}$ with $\|E\|_\infty\le q$. Bounding each absolute row
sum of $J_0$ above and below using $w$ also encloses the condition number.
The report shows the boxes with the smallest and largest upper bounds,
using one-based indices and outward integer rounding.

Change all **non-pin squared lengths** simultaneously. Spending half
the remaining inclusion margin in each row, divided by that row's
absolute sum in $C$, gives a positive allowable perturbation in infinity
norm. To improve it, try disjoint cubes of radii $kR$ around the same
centres, with a common integer $k\ge4$ and $kq\le1/2$ for every box.
The Jacobian uncertainty grows by at most $k$. The old preconditioned
residual is strictly below $R$, and the new contraction term is at most
$kR/2$. This leaves $kR/4$ for the preconditioned perturbation. Divide by
the upper bound on $\|J^{-1}\|_\infty$ above, which also bounds
$\|C\|_\infty$. Take the minimum over boxes, cap the step at half the
smallest squared length, and round down to a power of two. The resulting
neighbourhood preserves the certified lower bound. It gives no upper
bound on the distance to a singularity.
