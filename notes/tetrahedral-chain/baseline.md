# G160 audit and the four-vertex overlap obstruction

This research claim dated 2026-12-11 has an exact, independently written Python check. No formal proof assistant was used. We count labelled placements modulo translations and proper rotations. Full Euclidean congruence also identifies reflections. All distances below are between fixed labels.

## Reproduce

From the repository root, Python 3.10 or newer, standard library only, CPU only.

```sh
python3 -I notes/tetrahedral-chain/check_baseline.py
for defect in duplicate singular length pin stress
do
  if python3 -I notes/tetrahedral-chain/check_baseline.py --corrupt "$defect"
  then
    echo "unexpected acceptance of $defect"
    exit 1
  else
    test "$?" -eq 1 || exit 2
  fi
done
```

The checker reads the certificate as data. It imports no repository functions and was written without consulting the generator or previous verifier code. At [revision 1fedb11](https://github.com/Foundation-0/rigid-realizations/tree/1fedb11997c5ea7ce2df17a2fad9e4c40f7266a2) the SHA-256 digests are

```text
d6e4a7c54940045154eada12e275f40781ee34afa4692e30cce0f1bfbacd1f02  inputs/g160-published.json
6c9d72c926e88db1843f197c88af936f09628fd5002305a0eb8debc74e773ee3  rigid_realizations_l880_pr_bundle/results/g160-bartzos-132/g160_bartzos132_certificate.json
```

Both files agree, by edge, with the 18 decimal lengths I checked against [Bartzos, Emiris, Legerský and Tsigaridas, §4.2](https://arxiv.org/html/1811.12800v1#S4.SS2). These decimals specify lengths exactly, before squaring. The extra comma after 0.847 in the typeset list has no significance. The independent checker hardcodes the data as integer thousandths.

The expected success output follows.

```text
PASS orientation caps for K4-free blocks of sizes 1..4 [2, 4, 16, 48]
PASS pinned half-Jacobian determinant -55440 and 10 rank-four stresses
PASS 66 strict contractions, 132 pairwise disjoint boxes counting mirrors
max contraction + relative shift <= 498770 / 10^9
10 nonedges each separate 66 shapes, squared gap >= 1071943 / 10^12
70 tetrahedra per shape, min absolute determinant >= 392354182 / 10^12
```

All five controls failed with exit 1 as intended. Respectively they duplicated a center and matrix pair, zeroed a preconditioner row, changed one bar length, relocated the pin interval and changed one stress weight. Each change occurs in memory. The corresponding failures were overlapping boxes, failure of strict contraction, wrong edge lengths, a missed square root and failed equilibrium.

## Why 132 are certified

Fix vertex 1 at the origin, 2 on the positive x-axis and 3 in the xy-plane with positive y. The strict triangle inequalities and the positive square-root enclosure are checked by rational comparisons. This frame is unique modulo proper motions. Let F consist of the 15 remaining squared-distance residuals in the 15 coordinates of vertices 4 through 8, with Jacobian J. Use the true pinned height, enclosed throughout the computation. Write c for a certificate center, r = 2^(-24) for the infinity-norm radius and B for its supplied dyadic matrix. The script checks, row by row,

```text
|(B F(c))_i| / r + sup_{x in box} sum_j |(I - B J(x))_ij| < 1.
```

For a difference coordinate in [z−t, z+t], squaring moves the value by at most t(2|z|+t). At c only the pinned height contributes uncertainty. A derivative entry ±2z varies by at most 2t over the full box. The program first multiplies the midpoint terms, retaining cancellation, then adds error terms weighted by the absolute matrix entries. Integer arithmetic uses a common grid denominator covering all input rationals, box coordinates, pin midpoint and pin radius. The stated ceiling on the left side includes both error sources.

Thus x ↦ x−BF(x) maps the closed box strictly inside itself and has Lipschitz constant less than one. The product BJ is invertible everywhere there by the geometric series criterion, so B and J are both invertible. Banach's fixed point theorem gives a unique real root inside each box. Reflection through z=0 preserves the equations and rank. All 132 closed boxes including reflected copies are pairwise separated in a coordinate. They give at least 132 proper-motion classes or 66 full-congruence classes. This does not certify exhaustiveness or the stated complex degree.

Because every Jacobian is invertible and the pin depends smoothly on the lengths, the implicit function theorem supplies a length neighborhood for each root with that root continuing in its own disjoint neighborhood. The intersection of finitely many such open sets contains the initial lengths. Positive arbitrarily close lengths with algebraically independent squares exist there, since the countable union of zero sets of nonzero rational polynomials has measure zero. This is one common perturbation for every root of this finite instance. Strict separations also persist after shrinking that neighborhood.

## One more shared label destroys independent choice

**Certificate-specific fact.** On the 66 representatives, each of the ten missing edges taken individually has 66 different squared distances. The check encloses each squared coordinate difference in

```text
[max(0, |z|−t)^2, (|z|+t)^2]
```

and sums over axes. The smallest separation of consecutive sorted intervals over all ten lists is at least 1071943/10^12. Every four labels contain some missing edge. Further, every four are affinely independent on every certified box. For each signed triple product in a determinant expansion with factors z_i ± t_i, the error is bounded by ∏(|z_i|+t_i) − ∏|z_i|. Summing these errors and subtracting from the absolute midpoint determinant gives a positive bound in all 66 × 70 checks.

Fix positions of any ordered four labels. A missing-edge distance selects at most one full-congruence class among the certified representatives. The signed determinant then selects at most one mirror, and four affinely independent points leave no nontrivial isometry fixing them pointwise. Hence a second intact copy sharing these labels supplies **at most one** of the 132 placements for a given first copy. The claim concerns this certified set, with no assumption on other solutions at the same special lengths.

**Generic fact.** For G160 with algebraically independent squared edge lengths, every individual nonedge separates *all* full-congruence classes. Equivalently each of the ten one-edge completions is generically globally rigid in three dimensions. Here is a direct stress argument, following the general principle of [Connelly and Gortler–Healy–Thurston](https://arxiv.org/abs/0710.0926).

Use a coordinate chart with 18 free entries, retaining the x-coordinate of 2 and the x,y-coordinates of 3 in addition to the other 15 entries. In label order use the auxiliary test placement

```text
(0,0,0) (1,0,0) (0,1,0) (0,0,1) (2,3,1) (-2,1,4) (5,-3,1) (2,7,4).
```

Write R for the half-Jacobian of the 18 squared edge distances in lexicographic edge order. For each nonedge e write D_e for the analogous single row. Exact elimination gives det R = −55440. Solve Rᵀw = −D_eᵀ and append weight 1 on e. For these weights the matrix Ω has off-diagonal entries −w_ij on edges, zero on missing pairs, and diagonal entries making each row sum zero. The checker verifies full equilibrium Ωp = 0 and a nonsingular principal submatrix on indices 5 through 8 for every e. The first four positions affinely span space, so the all-ones column and three coordinate columns exhaust the kernel. This placement only certifies nonzero minors and need not realize the published lengths.

To see why this witness suffices, write f for the 18 squared edge polynomials in the chart. Their Jacobian determinant is nonzero somewhere, so their image contains a real open set and they are algebraically independent. Given algebraically independent squared lengths, any placement realizing them has a noncollinear pin, and its 18 chart entries must be algebraically independent as well, by transcendence degree. Thus R stays invertible, every quadruple spans space and the rational stress minor for each e stays nonzero by the test placement. For the quadruple assertion, each volume polynomial is nonzero in the chart, as can be seen by moving a configuration in general position to that chart.

Let g be the squared distance on e. It is algebraic over the field of rational functions in f, since f already has transcendence degree 18. Clear denominators in its minimal polynomial to obtain H(f,g)=0 with nonzero last partial derivative at the generic chart point, by separability in characteristic zero. The identity holds for unrestricted coordinates too, since every real placement with a noncollinear pin can be moved into the chart and this set is open. Differentiate the identity in the unrestricted coordinates. The gradient of H evaluated at (f,g), divided by its last entry, is a stress in full equilibrium with weight 1 on e. By the invertible restricted system it coincides with the weights just constructed.

Any other realization q of the same (f,g) therefore has the *same* stress in equilibrium. Rank four forces q_i = A p_i + b, since every coordinate column of q lies in the span of the three coordinate columns of p and the constant column. Put S = AᵀA−I. Preservation of the old bars gives (p_i−p_j)ᵀS(p_i−p_j)=0 on every edge. The velocity field S p_i is an infinitesimal motion, necessarily a translation plus a skew-symmetric linear map because R has rank 18. Affine spanning and symmetry imply S=0. Hence q is congruent to p, as claimed. The fixed ordered quadruple again excludes the reflected choice.

## Even deleting bars has a limit

Two isostatic copies sharing just four vertices and h common bars have 12 vertices and 36−h bars. Here h≤5, so there are at least 31 bars against a rank ceiling of 30. Generic independently assigned bar lengths are impossible. Keeping the host intact and deleting bars of the added copy to achieve the correct count can destroy the stress argument above. A different bound survives.

**Pinned bound.** Suppose a fixed old placement is extended by s≤4 new vertices and exactly 3s new bars incident to those vertices. If the graph on the new vertices contains no K4, its number of nonsingular completions is at most 2, 4, 16, 48 for s = 1, 2, 3, 4 respectively. This applies with any fixed host coordinates, including any choice of four shared G160 labels and any deletions in the added block that leave a square extension. Rigidity of an isostatic host makes nonsingularity of the enlarged pinned Jacobian imply nonsingularity of the extension by block triangularity.

Here is the [multihomogeneous Bézout orientation bound of Bartzos, Emiris and Schicho](https://arxiv.org/abs/2005.14485) specialized to arbitrary fixed anchors. For each new point x_i introduce a fourth variable w_i and equation w_i=x_i·x_i. This preserves nonsingularity by substitution. A bar to a fixed anchor gives a linear equation in group i. A new-new bar ij gives w_i+w_j−2x_i·x_j equal to its specified squared length. Homogenize in one projective four-space per group. With a_i anchor bars at i and internal edges E, the multidegree bound is

```text
[∏ t_i^4]  ∏(2 t_i) ∏ t_i^(a_i) ∏_{ij in E}(t_i+t_j)
 = 2^s × number of orientations with indegree 3−a_i at every i.
```

Indeed a generic system of these multidegrees has this intersection number, multiplying divisor classes in the ring with t_i^5=0. Any finite collection of simple affine roots persists under a common small generic coefficient perturbation, so special coefficients and components at infinity cannot increase this bound on simple roots. The checker enumerates every subgraph on s labels with at most five edges and every orientation, recording the largest multiplicity of any indegree vector. The maxima are 1, 1, 2, 3.

For four new vertices the resulting per-vertex factor is at most 48^(1/4), strictly below the known G160 triangle fan since 48^5 < 132^4. In particular, reusing a fourth G160 vertex while only deleting bars cannot improve that benchmark. The [tetrahedron construction](PROOF.md) attains the separate cap of 64 by using an internal K4. Operations removing host constraints or adding more than four free vertices are outside the 48 bound.
