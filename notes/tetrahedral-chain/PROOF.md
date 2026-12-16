# Sixty-four ways to append a tetrahedron

**Mathematical claim for review, 11 December 2026.** The analytic argument in §§1–5 gives the growth rate without a numerical hypothesis. Sections 6–7 give explicit rational witnesses with uniform error bounds. The separate 144 factor in §8 uses a finite certificate. The argument and priority still need outside review.

## 1. Claim and counting convention

Label all vertices. Use the squared Euclidean norm, extended **bilinearly** over the complex numbers. Count modulo translations and determinant-one rotations, denoted by SE(3) in the real case. Fix an ordered triangle with nonzero area at prescribed positions. A direct motion matching two copies is unique. Reflection through the pinned triangle gives a second class for a space-spanning placement. With full congruence divide the final counts by **two once**, regardless of the number of blocks. No quotient by graph automorphisms is taken.

Call a pinned solution regular if the Jacobian of the remaining squared distances in the remaining coordinates is invertible. Let R(n) denote the maximum number of distinct real direct classes of a generically minimally rigid spatial graph on n labelled vertices, achievable at common generic real data.

For integers k,j,r ≥ 0 there is a graph on n = 5+4k+5j+r vertices satisfying

    R(n) ≥ 4 · 64^k · 144^j · 2^r.

For j=0 this is the **exact generic complex count of the specified graph**, and all of it is attained on a real open set. This does not determine R(n) exactly. With k=floor((n−5)/4), j=0 and r=n−5−4k the lower bound implies

    R(n) = Ω((2√2)^n),      liminf R(n)^(1/n) ≥ 2√2.

Indeed 64=(2√2)^4 and r≤3. This beats the reported 396^(1/6) since 64^3=262144 > 396²=156816. For larger n one can improve the constant in a residue class by taking j=(n−5) mod 4, r=0 and k=(n−5−5j)/4 when nonnegative, since 144>2·64.

## 2. Graph and prescribed bars

Use coordinates X,Y,Z for the standard unit vectors. Start with five vertices O,U,V,P,Q and all pairs except UP. Their intended positions are

    O = 0,     U = 2Z,     V = 200Y,
    P = ±(4,0,3),         Q = (−63,100,84).

Use distances from these positions for the nine bars. Pin O,V,Q, with sides 200,145,145. The other two vertices independently have three distances to this triangle. Both are off its plane. In fact P is normal to it. There are four choices, each regular by three-sphere intersection. Up to a simultaneous reflection they have U as displayed and either sign of P.

Append a complete tetrahedron A,B,C,D. Write H for O on the first step and for the **preceding A** thereafter. Use the following squared lengths, with s>0 possibly different on each step.

| Bars | Squared target |
|---|---:|
| AH, BH | s² |
| AU | 4+s² |
| BV | 40000+s² |
| CP | 26 |
| DQ | 21026 |
| AB | 2s² |
| AC, AD, BC, BD | 1+s²/2 |
| CD | 2 |

The twelve new constraints match twelve new coordinates. The chain is coupled. For a fixed preceding placement the new equations use its A as a sphere center. Removing the five initial vertices leaves a connected chain of tetrahedra of bounded degree. In particular this is not a generalized fan with arbitrarily many bounded-size pages on a bounded-size common core. For j=r=0 the four vertices U,V,P,Q have unbounded degree as k grows, so such a core must contain them. Removing those four leaves a connected graph of bounded degree. Removing a bounded number of further vertices can create only a bounded number of components. Using H=O throughout instead yields a conventional fan with the same multiplication.

## 3. The regular limiting system

Set H=s h, A=s a, B=s b, u=(a+b)/2, e=b−a, C=s u+c, D=s u+d. In this paragraph U,P are the chosen support positions. The system is equivalent for s>0 to the vanishing of these twelve expressions in a,b,c,d.

    |a−h|²−1,         a·U − s(|a|²−1)/2,
    |b−h|²−1,         b·V − s(|b|²−1)/2,
    |e|²−2,           |c|²−1,       |d|²−1,
    c·e,              d·e,          c·d,
    c·P − s u·(c−P) − s²|u|²/2,
    d·Q − s u·(d−Q) − s²|u|²/2.

For example C−A=c+s e/2 and C−B=c−s e/2. Subtract and average the two squared equations, using the AB equation. Then use |c|² and |d|² to reduce CD, CP, DQ. The changes are invertible linear row operations on residuals, with nonzero rescalings, and the coordinate change is invertible. Thus regularity transfers at every positive s. We study the extended normalized system at (s,h)=(0,0), without asserting rigidity of a collapsed physical framework.

Now a and b are unit vectors in the xy and xz planes and satisfy a_x b_x=0. This gives four circles, a=±Y with b moving, or b=±Z with a moving. Away from their crossings they are smooth, cut out transversely by the first five equations. For instance at a=±Y the tangent to its circle is along X, and the derivative of a_x b_x in this direction is nonzero when b_x≠0.

Write E=e/√2. The remaining equations say that E,c,d form an orthonormal frame and c·P=d·Q=0. In the orthogonal basis P,Q,M=P×Q, c lies in span(Q,M) and d in span(P,M). Their M components have product zero. Consequently:

* If c is parallel to Q then E·Q=0, with two signs of c and two choices of the unit d orthogonal to E,c.
* If d is parallel to P then E·P=0, again with four sign choices.

For each of the four circles and W=P or Q, the ith coordinate of E is fixed at ±1/√2 for i=y or z. Intersecting with E·W=0 gives two simple points since 2W_i²<|W|². Neither is a crossing, since W_y²≠W_z². The cases are disjoint since a common solution would have E parallel to M and hence 2M_i²=|M|². The integer checks, unchanged by replacing P by −P, are

| Vector | Squared norm | Twice y² | Twice z² |
|---|---:|---:|---:|
| P | 25 | 0 | 18 |
| Q | 21025 | 20000 | 14112 |
| M = ±(−300,−525,400) | 525625 | 551250 | 320000 |

This yields 4·2·2·4=64 distinct solutions. To check the differential in the first case, a tangent variation has d'·Q=0, whence d'·c=0. Differentiating c·d and |c|² gives c' orthogonal to d and c, so c' is parallel to E. Since c'·P=0 and E·P≠0, c'=0. Then E'·Q=0 and the simple circle intersection gives zero velocity of a,b. With E and c stationary, d'=0. Interchanging P,c with Q,d handles the second case. Thus each square Jacobian has zero kernel. The relative orientations split 32 and 32 by the independent signs. They remain distinct with fixed supports.

## 4. Independent choices, genericity and the common perturbation

By the implicit function theorem, take a common small parameter neighborhood for all 64 solutions on each support shape and both shapes together. For each fixed shape separately the 64 coordinate neighborhoods can be disjoint with |a|∞<2, and the Jacobians stay nonsingular. Thus for some T>0 and every 0<s≤T and |h|∞≤2T there are at least 64 regular extensions. Reflecting transports this conclusion to the other support choices, using reflected coordinates for the offset bound.

For a length k chain let s_i=T^(k+1−i) for 1≤i≤k, with T<1. The first offset vanishes. Subsequently h=(s_(i−1)/s_i)a_(i−1)=T a_(i−1), so the same lengths work for **every** preceding branch. This choice is made for each finite k. There is no need for a single infinite sequence of generic lengths. Distinct tuples differ at a first differing block. The pinned Jacobian is block lower triangular and every diagonal block is invertible. The support and chain therefore produce at least 4·64^k regular solutions. The same extension principle works on a larger old isostatic graph whenever every selected regular placement, in its own suitable frame, gives admissible supports and offset for the *same* added lengths. No assertion about arbitrary placements of five old vertices is needed.

Each appended vertex with three equal lengths 200 to O,V,Q contributes another factor two. Their circumcenter in the triangle plane is 100Y + (11025−10000)/210 times (−3,0,4)/5. Its distance to O is less than 101, so both heights are nonzero. Such vertices account for r.

In fact the graph operation preserves generic rigidity for **any** generically rigid host with five distinct designated vertices H,U,V,P,Q, even without a triangle. The determinant of the 12 new rows in the 12 new columns is a polynomial in the four new and five designated positions. It is nonzero somewhere by one positive-scale witness. Its product with a nonzero maximal host rigidity minor is a nonzero polynomial, also a minor by block triangularity. Thus the generic rank gain is twelve. Minimality follows for isostatic hosts by the edge count. The simultaneous real gain requires the geometric hypotheses above.

A noncollinear pinned triangle removes exactly the six infinitesimal Euclidean motions. The triangle constraints have rank three on the triangle, and a motion preserving them can be matched on its vertices by a unique infinitesimal rigid motion. The remaining pinned Jacobian is square and invertible at a witness. Hence the full rank is 3n−6, attained generically since a minor is nonzero. Every bar is independent and deletion drops rank. The usual generic rigidity rank criterion gives generic minimal rigidity.

At a fixed finite k,j,r there are finitely many selected classes. Choose disjoint neighborhoods in the pinned coordinates. The base pin moves smoothly with its three squared lengths, for example in the usual upper-triangular coordinate gauge. The implicit function theorem gives open length neighborhoods of the same witness for each root. Their finite intersection contains a full open neighborhood of the witness in **all** squared lengths. This allows breaking all repeated length equalities and any nonadjacent coincidences. Choose algebraically independent positive squared lengths there, avoiding a countable union of polynomial zero sets. The direct classes persist, including mirror pairs. If genericity is defined on unrestricted vertex coordinates, the squared-distance map is a submersion at each placement. Its local inverse image of this open region contains an open set of placements and hence generic ones. Intersections of bars are not excluded in the framework model.

## 5. Why the extension is optimal at this size

Use the [sphere lifting and orientation bound](https://arxiv.org/pdf/2005.14485v2) for m new vertices and 3m bars incident to them. In brief, introduce w_i=x_i·x_i as a fourth coordinate per vertex. Its defining equation has degree two in that group. A pin bar becomes linear, and an internal bar ij has equation w_i+w_j−2x_i·x_j=target, of bidegree (1,1). On a product of projective four-spaces the [multihomogeneous Bézout bound](https://arxiv.org/pdf/cs/0405021v1) is

    [∏ z_i^4]  ∏ (2 z_i) ∏ z_i^(p_i) ∏_{ij internal} (z_i+z_j),

where p_i is the number of incident pin bars. This is 2^m times the number of orientations with indegrees 3−p_i. Simple affine solutions persist after a common generic coefficient perturbation so the bound still applies to them in special systems. The lifting preserves regularity by substitution.

Fixing the directions of every missing edge injects these orientations into tournaments with one prescribed indegree vector. For m=1,2,3,4 the maxima are 1,1,2,4 by enumeration of at most 64 tournaments. Hence the caps are 2,4,16,64. Here p=(2,2,1,1) attains multiplicity four. The exponent 2√2 is optimal among successions of these pinned steps with at most four new vertices, a fixed initial size and an intact isostatic host. Larger steps, edge replacements and other graph families are outside this upper bound. See [the G160 audit](baseline.md) for the strict cap 48 when the four new vertices lack a K4.

For generic squared lengths, the pinned systems of these isostatic graphs are finite and regular over the complex numbers. To see this, use a motion chart with the first vertex at zero, second on the x-axis and third in the xy-plane. Retain the three triangle variables for this argument. A nondegenerate triangle over the complex numbers with a nonisotropic first side admits this normalization by an orthogonal direct motion. The chart has 3n−6 variables. Its squared-distance polynomials have nonvanishing Jacobian determinant somewhere by the full-rank witness and triangle pin. They are algebraically independent and the chart function field is a finite extension of their rational function field. Each coordinate therefore satisfies a nontrivial polynomial over the squared lengths with nonvanishing leading coefficient at algebraically independent data. There are finitely many possibilities and every solution has algebraically independent chart coordinates by transcendence degree. In particular the determinant never vanishes there. Selecting the same bases of the two triangle square roots for all classes removes any chart multiplicity.

The support has at most four normalized solutions, by the two independent sphere triples. Each step has at most 64 and each padded vertex at most two, using triangularity at regular solutions. Thus for j=0 the complex bound 4·64^k·2^r is matched by the real construction. For these particular witnesses one can also exclude additional singular affine roots for j=0. If a lifted block had a further affine root z, assign each row a distinct variable in an allowed group using an orientation with indegrees (1,1,2,2). There are four assigned rows per group including the norm and pin rows. Perturb each polynomial by ε times its assigned variable minus that variable’s value at z, meaning add ε(x_i−z_i) in row i after reordering variables. These perturbations homogenize within the same multidegrees. The root z persists and its Jacobian determinant now has nonzero leading coefficient in ε. For arbitrarily small ε it is simple, while all 64 old simple roots persist in disjoint neighborhoods away from z. This violates the same cap. Thus no further affine root is possible for any of the certified inputs. Induct from the four support solutions and use ordinary trilateration for the padding. This argument concerns affine placements and makes no claim about solutions at infinity.

## 6. Explicit rational lengths for arbitrarily long chains

Take T=10^(-18) and the s_i above. Let z=T^k (equal to 1 for k=0) and g=10^(-42)z². For the support and tetrahedral bars round every actual length **down** to a multiple of g. This is the construction in [family.py](family.py). It uses integer square roots and has no search step. All lengths remain positive. Each ideal length is less than 250, so the additive change δ in any squared target is at most 500g in absolute value. Equal targets stay equal. The lengths OV,VQ,OQ,OU,OP and the short lengths AH,BH are exact multiples of g, so they do not change.

For clarity, the support shifts can be bounded without a numerical solve. Use the orthonormal axes Y, R=(−3,0,4)/5, N=(4,0,3)/5. Then V=200Y, Q=100Y+105R. For each X in {U,P} write X=yY+wR+vN and a₀=|OX| (2 or 5). From its three bars,

    y = (a₀²+40000−|XV|²)/400,
    w = (a₀²+21025−|XQ|²−200y)/210,
    v = ±√(a₀²−y²−w²).

Nominal (y,w,|v|) are (0,8/5,6/5) and (0,0,5). Rounding changes y by at most 2g, w by at most 5g, and the radicand by less than 17g. In particular v stays nonzero and changes by less than 18g for each fixed sign. The two support positions each move by less than 32g. Simultaneous reflection in the Y,R plane covers both signs of U, so the two nominal orientations of P suffice.

Write α,β,κ,λ for the shifts δ on AB, CD, CP, DQ, respectively, and η=δ_AC−α/4. Let U',P' be the rounded support positions in the chosen frame. The normalized equations of §3 are modified as follows.

* Use U',P' for U,P. Add δ_AU/(2s) and δ_BV/(2s) to the two linear projection rows.
* In the fifth row subtract α/s². In the sixth and seventh rows subtract η. The eighth and ninth are unchanged. In row ten add −η+β/2.
* In the last two rows add (κ−η)/2 and (λ−η)/2 respectively.

These follow by the same row operations as before, using equality of the four middle lengths. In particular the small AB target cannot magnify rounding too far, since g/s²≤10^(-42).

## 7. The uniform certificate

Let F₀ be the 12-row system of §3 at s=0,h=0 with nominal supports, and F the rounded normalized system. The infinity norms here are vector max norms and induced maximum row sums. Squared distances throughout remain Euclidean. When every coordinate of a,b,c,d has magnitude ≤2, |h|∞≤2T and T^k≤s≤T (the scheduled scales s_i=T^(k+1−i) of §6, for which g/s²≤10^(-42)),

    ||F−F₀||∞ ≤ 1000T,           ||DF−DF₀||∞ ≤ 1000T.

Here derivatives keep the preceding block and supports fixed. For example the first row changes by at most 24T+12T², with derivative change ≤12T. Projection rows change by at most 7T+192g+250g/s with derivative change ≤6T+96g. The middle rows change only by constants bounded by 1200g/s². The last two rows have |u|∞≤2, |P'|∞,|Q|∞≤100 and |c−P'|∞,|d−Q|∞≤102. The scalar terms cost at most 612T+6T²+192g+1200g. The derivative row sum changes by at most 306T+6T+6T²+96g. Thus the two 1000T bounds include rounding. For F₀ the derivative varies by at most 24r₀ on a cube of radius r₀. The largest coefficient comes from |b−a|², with six derivative entries changing by at most 4r₀ each.

[check_chain.py](check_chain.py) reads the 64 centers per sign from plain integer rows, scaled by 10^20. For each center y set M=DF₀(y)^(-1) and r₀=10^(-9). Exact rational elimination verifies the inverse and the strict inequality

    ||M||∞ [(||F₀(y)||∞ + 1000T)/r₀ + 24r₀ + 1000T] < 1/100.

The script checks coordinate bounds and pairwise disjoint cubes as well. The bracketed terms control the relative center displacement and Lipschitz constant of x ↦ x−M F(x) on the cube. The map takes the closed cube into its interior and is a contraction. The unique fixed point is a real zero and ||I−M DF||∞<1 gives regularity. Since the same constants apply for all s,h with T^k≤s≤T and |h|∞≤2T, this certifies all k by induction. A rejected excessive scale shows failure of this test, not nonexistence at that scale.

The limiting proof alone gives existence, and the exact uniform proof supplies specific rational lengths. No numerical root tracker is needed to verify either. For a separate moderate-scale demonstration, certs/plus.json and certs/minus.json use H=O, s=1/1000 and no rounding, multiplying all coordinates and lengths by 2000. They are checked directly in physical coordinates. They do not assert uniformity at s=1/1000.

## 8. G160 as a compatible seed

[Besevic's earlier G160 witness](https://github.com/ivan-fr/spatial-g160-records/tree/5aecbe3d1b11e19a6785766ae7b7f4d221b3c166) has triangle 1,2,3 with sides 120,87,87. The coordinate pins used here, after scaling every length by 29, are (2520,2400,0), (0,0,0), (0,2523,0). [certs/g160.json](certs/g160.json) proves at least 144 regular direct classes, including both mirrors. [check.py](check.py) recomputes every equation and Jacobian and checks disjointness. This is a reproduction, not a new G160 count.

Scale the original integer lengths by 5/3 and identify 1,2,3 with V,O,Q. The sides are exactly 200,145,145. A unique direct motion matches the triangles. Each of j disjoint copies outside the triangle has five new vertices, fifteen new bars and at least 144 independent choices, also when used **before** growing the chain. They contribute further invertible diagonal blocks. This verifies the formula of §1. With j=1 and k=0 the direct count is at least 576. No claim is made that all complex G160 branches are real.

For the older [132 witness](baseline.md) the lengths of that triangle differ. Attaching the same unscaled support as if the three lengths matched would be invalid. The independent replay and four-label obstruction apply directly to those data. More generally any regular seed with a common noncollinear triangle can support the chain after constant overhead. Place the five prescribed support points by one rigid motion off the seed triangle plane and attach each to all three triangle vertices instead of including the nine support edges. These five independent three-bar additions are regular. Use one prescribed support placement per normalized seed branch. This gives at least seed count times 64^k with fifteen support bars and five additional vertices, with the common perturbation argument above. This last existence variant does not underlie the sharper formula.
