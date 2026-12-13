# What changes when a vertex is split?

**Claimed.** Consider the six rays below. Two separate four-crease vertices
can each pass a local flat-foldability test and close their rotation loops.
When the short crease between them is contracted, three of the four sign
patterns fail the same test on the six rays. The distinction matters if a
local check is used inside a design search.

[Appendix D of the preprint](https://arxiv.org/html/2606.26299v1#A4)
and the [local tests in origami-design](https://github.com/google-deepmind/origami-design/blob/6d59e2a1bed6c292202bfd3e5a32b404f6d77d9d/src/bp_pipeline/crease_pattern/vertex.py#L240-L357)
motivate the test. [origami.py](origami.py) uses rational unit directions
to check the alternating sector sums and to explore every eligible crimp.
It adds a separate question about rigid motion through the unfolded state.

## Closure and the flat crossing

Write $P(t)=(1-t^2,2t)/(1+t^2)$ and identify planar rotations with complex
multiplication. Each outward crease direction $U$ is a planar unit vector.
Use the quaternion $(1,tU)$ for rotation by $\gamma$ about it, with
$t=\tan(\gamma/2)$. Its norm squared is $1+t^2$. A half turn has homogeneous
coordinates $(0,U)$. The ordered product must have zero vector part.
The scalar part then cannot vanish. All three equations are polynomial.

Take a positive fold as a mountain and a negative fold as a valley.
Use lower-case letters for fold parameters. The first and last axes are
$A,D$. Let $b$ drive the second crease, $c=bz$, and write the product
between the first and last factors as $(w,bX,b^2 k)$, with $X$ planar.
Set $s=[A,D]\ne0$ with brackets denoting planar determinant. Define

$$
h=sw+(A\cdot D)b^2 k,\qquad L=-[X,D],\qquad R=-[A,X],
\qquad g(z)=kh-LR.
$$

Indeed, the middle product must be proportional to
$(1,-aA)(1,-dD)$. Comparing the four components gives proportionality
factor $h/s$ and

$$
g=0,\qquad a/b=L/h,\qquad d/b=R/h.
$$

Conversely these equations reconstruct that product whenever $h\ne0$.
In homogeneous coordinates the four entries $h,bL,bR,b^2 k$ form a
nonzero two by two matrix of rank one at a root for $b\ne0$. Its two
projective factors determine both outside rotations uniquely even at a
chart boundary. A missing leading term on homogenising in $z$ requires
checking $c=\infty$ separately.

At the unfolded fan, direct linearisation loses the out-of-plane equation.
Use variables $(a/b,z,d/b)$ and divide the loop components by $b,b,b^2$
before setting $b=0$. The scaled product in the code implements these
polynomial equations directly. A simple root of the resulting quadratic
gives a direction through the origin. The nonzero quadratic coefficient
excludes a vertical direction in the $(b,c)$ plane. The two distinct
directions give a transverse crossing. With a signed drive, reversing
all folds gives the other half of each branch.

For every regular example the scalar Sturm boxes exhaust the real roots.
The checker bounds $h$ away from zero there, encloses the lift, and
checks the full scaled loop again. It differentiates each quaternion
factor in turn. For centre $m$, radii $r_i$, interval Jacobian $J$ and
inverse centre Jacobian $Y$, each row must satisfy

$$
|(YF(m))_i|+\sum_j \sup |(I-YJ)_{ij}|r_j < r_i .
$$

This gives strict self-mapping and contraction in the weighted maximum
norm. The same argument works with interval parameters held fixed
throughout a solve. The generated boxes record **ratios** in the order
above. At zero drive they describe the tangents through a single flat
configuration.

## Four creases and a sign error

Let $A=(1,0)$, $B=P(1/2)$, $V=P(2/3)$, $C=BV$ and $S=-V$.
For four axes the middle product gives precisely the quadratic derived
in [the sweep](SWEEP.md). The table gives all ratios at the unfolded
crossing and at $b=1/4$.

| Ordered rays | At zero drive | At $1/4$ |
|---|---|---|
| Kawasaki–Justin $(A,B,C,S)$ | $-2,1/7$ | same |
| Miura $(B,-A,\overline B,A)$ | $0,5/3$ | same |
| General $(A,B,C,(0,-1))$ | zeros of $169-286z-154z^2$ | zeros of $2704-4576z-2339z^2$ |

As a geometric cross-check, label the sector sines in cyclic order
$u,v,w,x$. Compute the dot product between the folded first and third
rays by going around the fan in either direction. The change from its
unfolded value is $2uv b^2/(1+b^2)=2wx d^2/(1+d^2)$, the
[opposite-crease relation of Huffman](https://cris.unibo.it/retrieve/8dd974d3-eba0-48c3-acbd-0a418a034340/explicit%20kinematic%20equations%20post%20print.pdf#page=4).
After substituting $d=bR/h$ and cancelling $b^2$, the numerator must
have zero remainder modulo the closure quadratic.

Both alternating sector sums are $\pi$ for the first two. The Miura
zero mode is a straight fold with two inactive creases. The last fan can
move away from the unfolded state although it fails the alternating sums.

For the rounding witness put $u=11/36$, $U=P(u)$,
$w=(u+\eta)/(1-u\eta)$ and take $(A,U,U^2,-P(w))$.
The Kawasaki defect is $\delta=2\arctan\eta$. If $U$ makes angle
$\alpha$ with $A$, the constant, linear and quadratic coefficients are

$$
\sin\alpha\sin\delta,\quad -2\sin\alpha\sin(\alpha-\delta),\quad
-\sin(\alpha-\delta)\sin(2\alpha)+b^2\sin\alpha\sin\delta.
$$

At $b=1/4$ their signs stay $+,-,-$ from $\eta=2^{-52}$ down to
$2^{-54}$, since $\sin\alpha=792/1417$, $\sin(2\alpha)>1/2$ and
$0<\delta<2^{-50}$. The small root stays positive. Its sign pattern
in crease order is $-+++$ at both ends.

Start Newton at zero and take two steps at each end, carrying the first
solution to the second. Binary64 evaluates $[U,-P(w)]$ at the second
end as $+2^{-54}$ although its exact value is $-2\eta/(1+\eta^2)$.
The computed $z$ goes from positive to negative with a zero machine
residual at both ends. This reverses the assigned sign of crease C.
The negative iterate lies far from the other true root.

## Two ways to constrain the same six rays

Use $(A,B,C,E,F,D)$ with $E=(-S)P(1)$, $F=EV$ and $D=SV$.
Join consecutive ray tips at unit radius to make six rigid triangles.
The unconstrained fan has six fold parameters with three rotation
conditions. We study two different restrictions of it.

**Two drives.** Impose $e=c$ and set $f=b\rho$. At $(b,\rho)=(1/4,1/2)$
the primitive determinant is

$$
718832-6611904z-1015841z^2+1030068z^3+159548z^4 .
$$

The four sign patterns in increasing $z$ are
$\text{++--++},\ \text{-+--+-},\ \text{-+++++},\ \text{-+++++}$.
The last two configurations have the same signs. The checker certifies
the four disjoint loop boxes uniformly for changes of at most $2^{-50}$
in each of $b,\rho$. It also checks two bounded slope boxes with the
same parameter radii at $(0,1/2)$.

There are four simple projective solutions all the way to arbitrarily
small positive drives at $\rho=1/2$. With $x=b^2$, $0<x\le1/16$,
the leading coefficient of $16900g$ is $x(10044-1156x)>0$.
Its values at $-3,0,1$ are respectively

$$
-13801-9378x+206631x^2<0,\quad
2831-369x>0,\quad
-32089+156646x-10849x^2<0.
$$

These signs separate four roots. The identities are checked at four
values of $x$ since the middle product has four factors and $g$ has
degree at most three in $x$. A projective continuation permits half
turns. No claim of collision-free continuation follows.

Exactly at $b=f=0$ delete the two identity factors. The four remaining
axes are $A,C,E,D$ with both middle parameters equal to $c$. The raw
equation reduces, up to scale, to $c^2(279c^2-281)=0$. The slope chart
separates the two flat directions. The other configurations survive at
$c=\pm\sqrt{281/279}$. Their boxes use **raw** $(a,c,d)$ and remain
valid for independent $|b|,|f|\le 2^{-50}$.

**One drive after splitting.** Replace the vertex by two points a unit
distance apart along $S$. Take the ordered loops $(C,S,A,B)$ and
$(D,-S,E,F)$ with common seam parameter $t$. The factors on the seam
cancel up to scale since $(1,tS)(1,-tS)=1+t^2$. Both loops close and
their outer rotations give a closed six-ray product. This construction
replaces the equal-fold constraint above.

| Loop | First mode | Second mode |
|---|---|---|
| $(a,b,c)/t$ | $(-1/7,1,1/7)$ | $(2,-1,2)$ |
| $(e,f,d)/t$ | $(-1/5,1,1/5)$ | $(5,-1,5)$ |

Each side exhausts a quadratic independent of $t$. The full scaled
loop is affine in $t^2$ for fixed ratios, so substitution at zero and
one checks the table for every finite seam drive. The four pairings
meet at the unfolded state.

For each assignment, crimp opposite signs bordering a sector no larger
than either neighbour. The three sectors $p,q,r$ become $p-q+r$.
On these fans the alternating sums initially equal $\pi$ and decrease
equally, so each remaining angle is at most $\pi$. Comparing cosines
therefore suffices. Try every eligible choice and require equal final
angles and matching signs. With $t>0$ both individual vertices pass
for each pairing. Only `-++-++` passes on the recombined six rays.
None of the four two-drive patterns above pass. These tests concern the
specified signs at a single vertex.

## Four good corners and an interior lock

Keep A and the third ray fixed. Write $\tan(\theta/2)=1/4$,
$\tan(\psi/2)=4/33$. Vary the other two rays independently through

$$
\tan(u/2)\in[-1/64,1/64],\qquad
\tan((v-\psi)/2)\in[-1/4096,1/4096].
$$

The sectors are $\theta+u,\theta-u,\pi-\theta+v,\pi-\theta-v$.
These are correlated sector errors because the rays occur in pairs.
Throughout the box $|u|<v<\theta<\pi/4$, as the half-angle addition
formula puts $\tan(v/2)$ between $1/9$ and $1/8$.

Writing $g=p+rz+sz^2$, substitution gives
$r^2/4-ps=\sin(\theta+u)\sin(\theta-u)M$ with

$$
M=\sin^2\theta-(1+b^2)\sin^2 v+b^2\sin^2 u.
$$

This classifies the continuous box. Positive, zero and negative $M$
mean two simple projective roots, a double root and no real root.
It decreases with $b^2$. At $b=56/33$ all corners have $M>0$.
At each corner $p>0,r<0$, so the smaller positive solution
$2p/(-r+2\sqrt{r^2/4-ps})$ stays finite and smooth from zero drive.
The other branch passes through $c=\infty$ as $s$ changes sign.
Both are smooth as rotations. For positive $z$, vanishing $h$ requires
$L=0$ since $R=-\sin(\theta+u)-z\sin 2\theta<0$. Substitution of
$z=\sin(v-u)/\sin(\theta-v)$ in $h=0$ gives $M=0$, excluded at the
corners.

At $u=0,v=\psi$ the drive reaches a fold at $z=33/34$. The half-angle
parameters are $(-17/28,56/33,28/17,\infty)$. The code uses the reciprocal
last chart and checks the loop at the half turn. With $\lambda=b^2$
free, $g=g_z=0$ has nonzero Jacobian determinant $-g_\lambda g_{zz}$.
A two-variable Krawczyk inclusion isolates it. The lock is a limit on
increasing this drive. Already at $u=0,\tan((v-\psi)/2)=1/8192$, still
strictly inside the box, the target drive has no real solution.
