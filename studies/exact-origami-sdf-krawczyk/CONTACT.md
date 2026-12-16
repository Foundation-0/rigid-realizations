# What can a bracket lose in one step?

**Claimed.** In the quartic example even an interior Newton step, accepted
on a bracket with the correct endpoint signs, discards the contact. Bisecting
gives exactly the same trial point. The sign of the residual at that point
decides which half survives.

[MuJoCo #4060](https://github.com/google-deepmind/mujoco/pull/4060)
concerns ties in a constraint solver's line search. The
[4.1.0 SDF collision code](https://github.com/google-deepmind/mujoco/blob/4.1.0/src/engine/engine_collision_sdf.c#L1160-L1196)
uses multiple starts and gradient descent. We take the question about
rounding a step onto the opposite endpoint and test it on three analytic
contact pairs of our own. These give no evidence of failures in that engine.

[contact.py](contact.py) computes the signed Euclidean gap for fixed
orientations, negative for penetration. Equivalently, measure signed
distance of the relative translation to the set where the bodies intersect.
The polynomials locate its zeros. Their values generally have different
units from the gap. Normals point from the first body to the second.
[Python](contact_traps.py) and [C](contact_traps.c) separately replay the
binary64 operations with round-to-nearest, ties-to-even.

## Quartic body and capsule

Take the unit normal $n=(3/5,4/5,0)$ and set

$$
F(X,Y,Z)=X^4/n_x^2+Y^4/n_y^2+Z^4,\qquad
H=1+76\cdot 2^{-31}+2^{-51}.
$$

The first body is $F\le H$. The capsule has radius $r=1/4$ and axis
$(u+r)n+(0,0,s)$ for $|s|\le1$. Write $q=H^{1/4}$. Since $F(qn)=H$
and $\nabla F(qn)=4q^3n$, convexity gives a supporting plane through
$qn$ with normal $n$. Adding the centred axis segment preserves the plane.
Adding the radius ball moves the plane out by $r$ and puts a ball at $qn$
touching that plane. Between this ball and the half-space, the signed gap
is exactly $u-q$ whenever $u+r\ge q$, which covers the entire bracket.
Only the positive root of $u^4-H$ gives this contact.

Take $m=1+19\cdot2^{-31}$ and endpoints $m\pm2^{-52}$. Newton from
the upper endpoint with $p(u)=(u\cdot u)(u\cdot u)-H$ and derivative
$4(u\cdot u)u$ lands at $m$. All inputs are exactly representable. With
each product rounded separately, $p(m)$ evaluates to $-2^{-52}$, yet

$$
m^4-H=544179009092793269521/2^{124}>0.
$$

Updating the negative endpoint to $m$ leaves two positive exact residuals.
The certified root lies in $(m-2^{-56},m-2^{-58})$, giving a **positive**
gap in $(2^{-58},2^{-56})$ at $m$.

## Ellipsoid and plane

Take an ellipsoid with semiaxes $(2,1,3/2)$ centred at the origin, and
the half-space $3X+4Y\ge u$. Maximising the linear form on the scaled
unit ball gives $\sqrt{6^2+4^2}=\sqrt{52}$, normal $n$ and gap
$(u-\sqrt{52})/5$. The negative root of $u^2-52$ again fails the
support condition. Both discarded roots have their own algebraic boxes.

Set $L=8118979690322419/2^{50}$ and $e=2^{-50}$. Each exact Newton step
from an endpoint of $[L,L+e]$ lands strictly inside. In binary64 each
lands at the other endpoint and the midpoint rounds up. No binary64
number lies inside. The exact root lies between $L+e/4$ and $L+e/2$,
so the gap at $L$ is between $-e/10$ and $-e/20$.

## Grazing ellipsoids

Use axis-aligned ellipsoids with semiaxes $1/4$ and $3/4$ times
$(2,1,3/2)$ and centres $(0,d,0)$ and $(x,1,0)$. By convexity and
central symmetry, their Minkowski difference at zero translation is the
full ellipsoid with those combined semiaxes. At height $y=1-d$ contact
requires $x^2+4(y^2-1)=0$. The minimum signed gap along the sweep is
$y-1$ at $x=0$. The ellipsoid lies below the plane at height one and
contains the unit ball, so these give matching bounds there and the
plane bounds the gap below everywhere.

| $d$ | Distinct real roots | Minimum gap |
|---|---|---|
| $2^{-61}$ | Two, $x^2=2^{-58}(1-2^{-62})$ | $-2^{-61}$ |
| $0$ | One double root, $x=0$ | $0$ |
| $-2^{-61}$ | None | $2^{-61}$ |

The two simple roots have opposite signs, so entry and exit can be
isolated separately. Normalise $(x/4,y,0)$ using the enclosure
$y<\|(x/4,y,0)\|<1$ at either root. At tangency the normal is
$(0,1,0)$. Sturm counts one distinct root of $x^2$ and Krawczyk applies
to the square-free factor $x$. Subtracting the two centre coordinates in
binary64 gives $y=1$ in all three cases, erasing the penetration in the
first and inventing a tangency in the last.
