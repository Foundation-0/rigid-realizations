# Stiffness of the unpinned framework

**Status.** Claimed. All numerical bounds below follow from [stiffness.py](stiffness.py).
Run `python3 -I -B audit.py --check-counts` in this directory for the spatial
certificates and the two benchmark families. Run `python3 -I -B stiffness.py`
for the benchmarks alone.

## A gap for every real box

Use the full rigidity matrix $R$, with the two nonzero vertex blocks of row $ij$
equal to $p_i-p_j$ and $p_j-p_i$. Thus the full squared-distance derivative is
$2R$. This convention makes the stiffness $K=R^\top R$ scale quadratically with
the coordinates. Put $G=RR^\top$. Its smallest eigenvalue gives the least stiffness
on the orthogonal complement of rigid motions for these isostatic graphs. Indeed,
$G\succ0$ gives full row rank, leaving exactly six spatial rigid motions in the
kernel of $K$. The pinned inverse Jacobian reported by [verify.py](verify.py)
instead measures sensitivity in the chosen coordinate frame.

For each box let $r$ bound all coordinate errors, including the pin. Round the
rational centres to the nearest multiple of $1/S$, $S=2^{40}$, using integer
arithmetic. Write $A$ for $S$ times the resulting rigidity matrix. Each of the
$m$ rows has at most six affected entries, each in error by at most
$2(r+1/(2S))$. Consequently

$$
\|R-A/S\|_2 \le \|R-A/S\|_F
\le \sqrt{24m}\,(r+1/(2S)) \le e,
$$

where $e$ uses the next integer above $\sqrt{24m}$. The code brackets the least
singular value of $A$ by integers $l,u$. Each test asks if
$AA^\top-d^2 I\succ0$. Symmetric fraction-free elimination computes the signs of
successive leading determinants and stops at the first nonpositive one
(Sylvester's criterion). The smallest diagonal bounds the initial search from
above. Reflected boxes can reuse a test only when their integer Grams coincide.

The minimum of $\|R^\top y\|$ over unit $y$ changes by at most $e$. The check
requires $l/S>e$ and returns the rational interval

$$
[(l/S-e)^2,\ (u/S+e)^2].
$$

This covers the entire box. The printed minimum and maximum use the corresponding
extrema of the two endpoints separately, rounded outwards. An endpoint box
identifies where a bound was attained. Overlapping intervals may leave several
candidates for the actual extremum.

## What triangle bounds can transfer

For a triangular cell $T$, the local edge Gram $G_T$ has diagonals $2q_i$ for
squared lengths $q_i$, and off-diagonals $(q_i+q_j-q_k)/2$. Let $M_T$ be its
maximum absolute row sum. Since $G_T$ and $K_T$ share their nonzero spectrum,

$$
(M_T I-K_T)K_T\succeq0.
$$

The program checks that every spatial edge occurs in exactly two triangles.
Summing the local quadratic forms on their own vertices gives the upper bound

$$
\lambda_{\max}(K) \le \tfrac12\max_v\sum_{T\ni v} M_T.
$$

A **lower** bound needs more information. In edge coordinates split each shared
diagonal equally between its two cells. Call the resulting local block $B_T$.
When $B_T\succ0$, its largest eigenvalue is still at most $M_T$, so its smallest
is at least $b_T=\det(B_T)/M_T^2$. If each adjacent pair of edges occurs in at
most one triangle, summing these blocks leaves only the couplings $D$ between
edges with no common cell. Each edge occurs at least once, hence

$$
\lambda_{\min}(G)\ge\min_T b_T-\|D\|_\infty.
$$

The spatial audit lists cells failing the positivity prerequisite. Such a failure
rules out this particular estimate. The full Gram test still applies.

### Two planar triangles on one bar

Take $(-1,0),(1,0),(0,1),(0,-h)$ with edges $12,13,23,14,24$, $0\le h\le1$.
Both upper endpoints are 12. The only residual couplings are $13$ with $14$
and $23$ with $24$, each $1-h$. Direct full Gram tests check the positive
patch bounds independently.

| $h$ | Lower bound from the patch | Full row rank |
|---|---|---|
| $1$ | $2/9$ | yes |
| $9/10$ | $6161/120000$ | yes |
| $3/4$ | inconclusive, $-559/3072$ | yes |
| $1/10$, $1/1000$ | lower cell fails positivity | yes |
| $0$ | lower cell fails positivity | no |

The vector $(-1,0,0,2,2)$ gives the Rayleigh quotient $8h^2/3$ for $G$.
At $h=0$ an extra infinitesimal motion appears. More precisely, equal squared
lengths $q$ on bars $14,24$ force $x_4=0$ and $y_4^2=q-1$. The two real branches
collide in an ordinary fold at $q=1$ and disappear for $q<1$. A small positive
gap by itself cannot diagnose a cusp in the spatial search.

### Spatial cells stay rigid while the global gap vanishes

On each spatial graph set $s=i-5$ and $p_i=(s,s^2,t s^3)$ for $0\le t\le1$.
This is a separate family of squared lengths. Each edge Gram satisfies
$G(t)=G(0)+t^2 H$, with $H\succeq0$ the contribution of the third coordinates.
The same identity holds on each triangular cell. The tests at zero give
$G_T(0)\succ a I$ on **every** triangle and singular $G(0)$ globally. The
test at one gives $G(1)\succ b I$. Thus for $0<t\le1$,

$$
b t^2 < \lambda_{\min}(G(t)) \le t^2\operatorname{tr} H.
$$

The lower bound follows from $G(t)\succeq t^2G(1)$. For the upper bound use a
unit vector in the kernel of $G(0)$. The trace is twice the sum of squared
differences of the cubed parameters.

| Vertices | $a$ | $b$ | $\operatorname{tr} H$ |
|---|---|---|---|
| 8 | $1/16$ | $1/8$ | 48,598 |
| 9 | $1/16$ | $1/16$ | 82,088 |
| 10 | $1/32$ | $1/512$ | 161,316 |

Even uniform positive face gaps and bounded upper endpoints allow global
stiffness to tend to zero. A positive transfer needs geometric control of how
the cells meet.
