# Two ordinary folds on G640

**Claimed.** Keep every length in [the G640 certificate](certificates/g640.json)
fixed except bar 29, and let $t$ be its squared length. The study point is
$t_0=(256987/10^8)^2$. Two singular placements have the following
enclosures from [folds.py](folds.py). Curvature means the second derivative
of $t$ along the solution curve with $z_9$ as parameter.

| Centre file | Interval for $10^{16}t$ | Curvature | Nearby side with two local roots |
|---|---|---|---|
| [lower](certificates/fold-low.json) | [60358143463, 60358143464] | [7, 8] | above |
| [upper](certificates/fold-high.json) | [68787313292, 68787313293] | [−485, −484] | below |

Both folds face the study point. These are local conclusions. No path
from a specific certified regular root to either fold has been enclosed.
There could be intermediate singularities or gains elsewhere in the fibre.

## Proof

Use the 18 free coordinates $x$, residuals $F(x,t)$ in non-pin edge order
and $J=F_x$. The parameter derivative is $-e$, where $e$ selects bar 29.
Let $w$ select the coordinate $z_9$. The 37 entries in each file are
the rational centre in order $(x,v,t)$. Give every entry radius $10^{-25}$.
The augmented equations and their Jacobian are

$$
P=(F,Jv,w^T v-1),\qquad
A=\begin{pmatrix} J&0&-e\\ H_v&J&0\\0&w^T&0\end{pmatrix},
\qquad H_v u=F_{xx}[v,u].
$$

The verifier computes $P,A$ at the centre and a dyadic preconditioner
$C$. Each row of $A$ has at most 12 varying entries, each varying by
at most four times the radius $r$. With infinity norms, the exact checks

$$
q=\|I-CA\|+48r\|C\|<1,\qquad \|CP\|+qr<r
$$

give a unique real zero inside the box and invertibility of the augmented
Jacobian throughout it. At the zero, $Jv=0$ and $w^T v=1$. The first
18 rows of $A$ have full row rank, so $J$ has rank 17 and $e$ is outside
its image. Thus $F=0$ is locally a smooth curve with tangent $(v,0)$
and $z_9$ a valid parameter. The unpinned framework has one extra
infinitesimal flex, so the stiffness gap above the six rigid motions
vanishes there.

To determine the sign, solve $A(a,b,s)^T=(0,e,0)^T$ at the true zero.
Then $s=0$, $a=\alpha v$ and $\alpha H_v v+Jb=e$. The scalar
$\alpha=w^Ta$ is the entry of the inverse used in the code. Enclose
it by the corresponding entry of $C$ plus or minus $q\|C\|/(1-q)$.
This interval excludes zero. Differentiating $F=0$ twice gives
$Jx''+H_v v=e t''$. Modulo the image of $J$ the last two equations give
$t''=1/\alpha$. The nonzero quadratic term proves an ordinary fold and
rules out a cusp at each enclosed point.

The decimal Newton generator uses secants between pairs of regular centres
only as initial guesses. To reproduce the checks, run

```sh
python3 -IB fold_seed.py certificates/g640.json low > low.json
python3 -IB fold_seed.py certificates/g640.json high > high.json
cmp low.json certificates/fold-low.json
cmp high.json certificates/fold-high.json
python3 -IB folds.py
```
