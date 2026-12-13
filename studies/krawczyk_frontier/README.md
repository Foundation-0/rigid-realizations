# Real spatial placements from splitting a vertex

**Status — claimed, pending independent review.** For two graphs with open
real counts, rational bar lengths give at least **312** and **824** labelled
placements up to proper rigid motion. Each placement has its own disjoint
box and an invertible pinned Jacobian throughout that box. Reflections
count separately, as in [NOTE.md](../../NOTE.md). The tests check the
mirror pairing and separate all vertices within each placement. Identifying
reflections would give 72, at least 156 and at least 412 classes respectively.

| Graph | Vertices | Catalogue code | Published complex count | Previous real result | This study |
|---|---:|---:|---:|---|---|
| [G160](certificates/g160.json) | 8 | 49724126 | 160 | 132 in the [repository baseline](../../notes/g160-source.md), 144 in Besevic | exactly 144 at new lengths |
| [G640](certificates/g640.json) | 9 | 7345971057 | 640 | 292 numerical | ≥ 312 |
| [G2560](certificates/g2560.json) | 10 | 3559487592083 | 2560 | 364 numerical | ≥ 824 |

Graph identities and complex counts follow [Grasegger, Koutschan and
Tsigaridas, Table 16](https://arxiv.org/pdf/1710.08237#page=22). The real
comparisons use [Besevic, Table 4](https://hexagonmath.org/pdf/2612.00246v2#page=8),
which marks the last two figures as heuristic maxima. The comparisons
are graph-specific. For instance, [792 on G1664](https://hexagonmath.org/2612.00798v1)
uses a different ten-vertex graph and a different gluing subgraph. These
results leave the maxima and the possibility of full reality open.

## Check or regenerate

Run from this directory with Python 3.10 or newer. Proof checks use only
the standard library. Each real certificate lists **lengths** as rational
strings. Squaring them gives the exact coefficients. The centres, radii
and all arithmetic used to accept a box are rational.

```sh
python3 -I -B audit.py --check-counts
python3 -I -B nonreal.py
python3 -I -B folds.py
python3 -I -B -m unittest discover -s .
```

For a full replay, run `./check.sh` with GCC or a compatible C11 compiler
and the address and undefined behaviour sanitiser runtimes. It generates
all six JSON files in temporary storage, compares them byte for byte,
runs a sanitised parameter sweep, then repeats the tests and proofs
under `-I -B`, `-I -O -B` and `-I -B -W error`. The independent checks can
run without the compiler. Floating-point discovery may vary across systems.

To search nearby rational lengths and check the best candidates separately
from the committed instances, use a fresh output directory.

```sh
d=$(mktemp -d)
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic explore.c -lm -o "$d/explore"
"$d/explore" --sweep > "$d/starts"
python3 -IB generate.py "$d" < "$d/starts"
for graph in g160 g640 g2560
do
    python3 -IB verify.py "$d/$graph.json"
done
```

## How the search works

[explore.c](explore.c) starts from the integer lengths in
[Besevic, Table 1](https://hexagonmath.org/pdf/2612.00246v2#page=3) divided
by 100, changing bar 15 to 2.598. The frame is
$(0,0,0),(6/5,0,0),(3/5,63/100,0)$. Removing bar 58 lets vertex 7 run
around the circle fixed by 2 and 3. Intersect three spheres in succession
for 4, 5, 6 and 8, trying both sides each time. Filter on the residual of
58 and apply Newton to the full system. The search keeps the side with
positive $z_7$. [generate.py](generate.py) refines with decimal arithmetic,
adds the mirrors and proposes explicit boxes of half-width $10^{-14}$.

**G640.** Replace 27 with a vertex 9 incident to 2, 3, 7 and 8. At small
distance from 2, the two normals to plane 238 give initial directions
for 9. Starting at a second core with bar 15 equal to 2.597, take one
Newton predictor step for each of 25 trial lengths of the deleted bar
about 6.14, then correct the full nine-vertex equations. This can reach
more than two lifts per old root. Small simultaneous changes to the
remaining lengths improved the initial split. The program retains the
selected rational vector and scans the short bar 29 in sweep mode.

**G2560.** Split 5 into a small triangle with vertices 5, 9 and 10.
Remove 57 and 58. Keep 59, 5–10 and 9–10 at lengths $h,rh,ch$ with
$(h,r,c)=(1/20000,9.904,9.846)$. Attach 9 to 4, 7 and 8 with the old
distances from 5, and 10 to 6 and 8 with their old distances from 5.
Write $p_9=p_5+hu$ and $p_{10}=p_5+hrw$ with unit $u,w$.
The duplicated distances to 4, 6 and 8 imply, to first order,

$$
u\perp(p_4-p_5),\quad w\perp(p_6-p_5),\quad
(u-rw)\perp(p_8-p_5).
$$

Sample the common projection of $u,rw$ onto direction 58, with both
signs on each circle. The closing condition
$u\cdot w=(1+r^2-c^2)/(2r)$ suggests useful ratios by counting crossings.
The explorer samples all four sign combinations and solves the full
positive-length system. The optional sweep varies both ratios. The
committed replay starts at the selected parameters and needs no saved
roots from earlier searches. The sweep reproduces a local comparison,
without attempting to replay the exploratory tuning history.

## What the bounds say

The [Krawczyk proof](KRAWCZYK.md) supplies a simultaneous perturbation
radius in the unpinned **squared** lengths, holding the base fixed.
The [full stiffness audit](STIFFNESS.md) bounds the least positive
eigenvalue of the unnormalised $R^\top R$ across all certified boxes.
These are outward bounds from `audit.py --check-counts`.

| Graph | Preserved count for changes of sup norm ≤ | Minimum stiffness gap lies in | Upper bound on pinned condition number in infinity norm |
|---|---|---|---:|
| G160 | $2^{-27}$ | $[6571,7213] / 10^9$ | 39,688 |
| G640 | $2^{-40}$ | $[1100,1203] / 10^{13}$ | 5,685,148 |
| G2560 | $2^{-59}$ | $[1047,1150] / 10^{19}$ | 1,662,999,330 |

The G2560 split creates very soft placements. Its worst certified gap
is still strictly positive. Triangle upper endpoints give a global upper
bound on stiffness. The lower bound transfers in two planar examples.
On the spatial graphs every face can remain uniformly rigid while the
global gap tends to zero.

* For G160 the [nonreal boxes and degree argument](NONREAL.md) exclude
  more real solutions throughout the indicated cube.
* For G640 the [fold check](FOLDS.md) locates two ordinary folds on
  opposite sides of the chosen squared length of bar 29. It gives a local
  mechanism for losing roots. It proves neither a cusp nor a global cap.
* For G640 and G2560 more real roots may exist even at these lengths.
  Numerical sampling and deduplication can miss roots. Every accepted
  placement is rechecked independently of both discovery programs.
  The mathematical arguments and checker implementations still need review.
