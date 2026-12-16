# A tetrahedral extension with 64 real choices

**Research dossier for review, 11 December 2026.** Claimed result, supported by an analytic proof and separately written exact checkers. No public priority claim, peer review or formal proof assistant verification. The primary deliverable is [PROOF.md](PROOF.md). For the original issue see [baseline.md](baseline.md).

The construction chains tetrahedra using six new attachment bars per step, two of which reach the preceding tetrahedron. It preserves generic rigidity. At the prescribed compatible lengths every old branch extends at least 64 ways. With labelled vertices and mirrors separate this gives

    n = 5 + 4k + 5j + r,    R(n) ≥ 4 · 64^k · 144^j · 2^r.

Here k counts tetrahedra, j optional G160 copies and r optional three-bar vertices. Already j=0 gives an all-real family with exponential base 2√2 ≈ 2.828427. This is the maximum per-vertex multiplier for pinned isostatic additions of at most four vertices. No general sharp upper bound is claimed. In the full-isometry convention halve the whole expression.

**Claim classes.** The finite boxes (744 in the main certificates, 128 uniform limiting boxes) are `exact` per-input certificates replayed by separately written checkers in exact rational arithmetic. The G160 counts of 132 and 144 are `anchor` values tied to published lengths, not new computations. The step from the boxes to every k is a hand proof in [PROOF.md](PROOF.md) §§6–7, not machine-checked. Novelty is `N0` until the priority check named in the PR body is recorded.

## Reproduce the main result

From the pinned repository root, use Python 3.10 or newer, standard library only. Checked on Python 3.12.14. The following run is offline, CPU only. It regenerates the five main certificate files in a temporary directory, compares every byte and verifies the committed files by separate programs. It checks geometric metadata, orientation bounds, five generated graphs, both early checkpoints and rejection of corrupted inputs.

```sh
python3 -IB notes/tetrahedral-chain/audit.py
```

Success ends in `PASS complete dossier`. The expected rejections include a changed squared bar in the actual plus certificate, a duplicated box, a wrong square-root enclosure, a corrupted stress and an excessive parameter bound. Every injected failure must exit 1 with its specific diagnostic. [RUN.txt](RUN.txt) records those checks. The component checks below start at the repository root.

```sh
cd notes/tetrahedral-chain
python3 -IB check_chain.py
python3 -IB check.py certs/plus.json --expect 64
python3 -IB check.py certs/minus.json --expect 64
python3 -IB check.py certs/g160.json --expect 144
python3 -IB check_baseline.py
out=$(mktemp -d)
python3 -IB generate.py "$out"
python3 -IB family.py 2 --seeds 1 > "$out/chain-18.json"
python3 -IB family.py 3 --extra 2 > "$out/chain-19.json"
```

The first generated graph has 18 vertices, 48 bars and ≥2,359,296 direct classes. Labeling starts at zero. Lengths in those graph files are rational **lengths**, with many digits by design. They specify the special witness before the common generic perturbation. The files in certs/ use integer **squared** targets or scaled limit coordinates. All of the graph files can be generated from the formulas without a root search. Short scales are intentional, so parsing decimal strings into binary floats can collapse distinct constraints.

### How to audit the evidence

* [check_chain.py](check_chain.py) recomputes the limiting Jacobians and exact rational inverses for 128 boxes. The radius, scale and perturbation budget have their derivation in [§§6–7](PROOF.md). The mathematical argument connecting the bound to every block is a hand proof. The program verifies the numerical inequalities.
* [generate.py](generate.py) uses Decimal Newton iterations only to supply trial centers and preconditioners. For the 144 candidates it scans the circle of vertex 7, trilaterates vertices 4, 5, 6, 8 under all sixteen sign choices, brackets changes in the 5–8 residual and refines the resulting candidates. The scan is a heuristic and can miss roots. The primary chain argument needs neither that seed nor the moderate-scale Newton runs.
* [check.py](check.py) was written separately, imports no author code, and needs only the file to be checked. For a file of dimension 3m, anchors precede the free labels. The coordinates are consecutive xyz triples. Integer arrays centers and preconditioners are divided by 2^scale and 2^inverse. Cubes have max radius ρ=2^(−radius). For each squared-distance row e let t_e be the number of free endpoints. Its Jacobian row changes by at most 6t_e²ρ in 1-norm, since 3t_e entries each change by at most 2t_eρ. With A the trial inverse and c the center, the verified bound per row i is

      |(AF(c))_i|/ρ + rowSumAbs(I−AJ(c))_i + 6ρ Σ_e |A_ie| t_e² < 1.

  Thus the iteration x ↦ x−AF(x) is an interior self-map and strict contraction of the cube. AJ(x), hence A and J(x), are invertible throughout. Its fixed point is the unique zero in the cube. Comparing every pair of centers excludes duplicate solutions.
* [check_baseline.py](check_baseline.py) independently handles the repository's different spatial format, including the irrational height of the base triangle. The fixed-length results are lower bounds. Every missing distance separates all 66 certified full-congruence classes. The stress proof establishes the corresponding generic obstruction on all ten missing edges.
* [family.py](family.py) emits explicit rational data. [audit.py](audit.py) independently tests the bars and rounding brackets for several k,j,r, including the G160 similarity map. The proof for arbitrary parameters is in [PROOF.md](PROOF.md).

## Sources and scope

The starting point was [Foundation-0 issue 3](https://github.com/Foundation-0/rigid-realizations/issues/3) and its [November report](https://github.com/Foundation-0/rigid-realizations/issues/3#issuecomment-6800354880). The [base repository](https://github.com/Foundation-0/rigid-realizations/tree/1fedb11997c5ea7ce2df17a2fad9e4c40f7266a2) contains the published-length file and the 132 certificate. Its README treats 132 as a lower bound. This work leaves the base certificate and its published lengths unchanged.

| Source | What was used |
|---|---|
| [Bartzos, Emiris, Legerský and Tsigaridas, §4.2, Theorem 3 and Corollary 3](https://arxiv.org/pdf/1811.12800v1) | Source of the 132 lengths, real fan construction, rate 132^(1/5). |
| [Grasegger, Koutschan and Tsigaridas, §3.1 and Tables 5, 17, 18](https://arxiv.org/pdf/1710.08237v2) | Generalized fans, computational complex counts, including 256 on a nine-vertex block containing two tetrahedra sharing a face. Thus 256/4 per four vertices was already a complex benchmark. No identification of that block with this one is required. |
| [Dewar, Nixon and Smith, §4](https://arxiv.org/pdf/2602.20766v2) | Full-isometry conventions, real doubling with a 0-extension and regular perturbation arguments. |
| [Bartzos, Emiris and Schicho, sphere systems and orientations](https://arxiv.org/pdf/2005.14485v2) | Multihomogeneous upper bound, specialized here to arbitrary pinned steps. |
| [Innocenti 1995](https://iris.unimore.it/handle/11380/1247376) and [Lin, Crane and Duffy 1994](https://doi.org/10.1115/1.2919375) | Related parallel-platform closure problems with four moving attachment points. Innocenti obtains 32 complex configurations for a related six-point base. The five fixed labels here include an endpoint shared by two legs. Neither a complex degree nor a generic six-leg pose count certifies these real branches. |
| [Besevic, December 2 preprint](https://hexagonmath.org/2612.00246v2) | Prior 144 on G160 and 780 on G1664. The [G160 seed revision](https://github.com/ivan-fr/spatial-g160-records/tree/5aecbe3d1b11e19a6785766ae7b7f4d221b3c166) supplies the published integer lengths. No upstream boxes are needed for regeneration. |
| [Besevic, December 8 preprint](https://hexagonmath.org/2612.00798v1) | Prior 792 on G1664, 396 completions per fixed oriented support, giving 396^(1/6) ≈ 2.709875. Both G1664 files passed the optional independent exact check below. We did not rebuild upstream Lean proofs. |

The candidate contribution is the explicit **simultaneous real** saturation of this tetrahedral step, including the coupled chain, the uniform rational bounds and the resulting real growth rate. Gluing, sphere lifting, Henneberg moves, the prior G160 counts and the complex multiplier are background. A search of the accessible rigidity and parallel-platform literature found no earlier proof of this same real result. Search coverage is incomplete and priority remains unresolved. This does not settle whether the 8-vertex G160 can reach 160. No new higher G160 count is asserted.

### Optional comparison with primary G1664 data

These two additional upstream repositories are read-only references. The procedure uses fresh clones and checks their inputs by SHA-256 in [compare.py](compare.py). No separate redistribution license file was found at the pinned roots of the G160 and original G1664 repositories. The later G1664 repository contains an MIT license. No upstream source code or certificate files are bundled here. All included enclosures were computed for this work. The main proof and audit work offline without these clones. Run from the repository root.

```sh
refs=$(mktemp -d)
git clone --no-checkout https://github.com/ivan-fr/spatial-g1664-records.git "$refs/old"
git clone --no-checkout https://github.com/ivan-fr/spatial-g1664-records-v2.git "$refs/new"
git -C "$refs/old" show 82669180d5f0a0cf2253d27cf3c429dec3d9198b:witness_g1664_390.json > "$refs/390.json"
git -C "$refs/new" show e01464fc0f1f52947675737492c974c83873107a:witness_g1664_396.json > "$refs/396.json"
python3 -IB notes/tetrahedral-chain/compare.py "$refs/396.json" "$refs/390.json"
```

### Supplementary results

[408.json](408.json) proves 408 completions on six new vertices by giving each of the seven G1664 attachment bars its own old endpoint. This changes the graph, so **408 is not a G1664 count**. The first three anchors are the pinned triangle. Join each remaining anchor to all three using the indicated coordinates. [audit.py](audit.py) checks the required nonzero volumes. Retaining one support placement and its mirror gives at least 2·408^k on 7+6k vertices, weaker than the main result. Discovery used CPU-only complex Newton continuation from the 390 file, then small parameter steps decreasing the imaginary norm of one conjugate pair while penalizing changes to the log squared Jacobian determinants of existing real roots. The discovery trajectory was exploratory and is not a reproducible optimization benchmark. The exact squared lengths, centers and preconditioners are the complete verification input. No numerical count is used as a proof.

[64.json](64.json) retains the first tetrahedral witness, before the support was redesigned to accept both shapes and the G160 triangle. Its first three anchors similarly support the other two. Only the files in certs/ are used in the final construction. The archived checks can be run independently.

```sh
python3 -IB notes/tetrahedral-chain/check.py notes/tetrahedral-chain/408.json --expect 408
python3 -IB notes/tetrahedral-chain/check.py notes/tetrahedral-chain/64.json --expect 64
```

## Checkpoint status

| Task | Depends on | State and evidence |
|---|---|---|
| A. Original source and obstruction | Base revision | Done. [Exact replay and stress audit](baseline.md). |
| B. Find compatible high-multiplicity blocks | No upstream numerical assumption | Done. [Analytic proof and uniform check](PROOF.md). |
| C. Compare growth, reproduce witnesses, check negative controls | A and B | Done for the sources listed above. [Run transcript](RUN.txt). |
| D. Outside review and priority assessment | C | Open. Next useful check is a separate expert reading of the normalized row operations, the uniform error budget and the robotics literature. |

The analysis and software were prepared by Codex for @ahrazzle. The stated checks are computational evidence subject to mathematical and software review.
