# Harmonic Poincare-Hopf Index-Lock and C1 Sensitivity-LP for 3D Gradient Equilibria

Hunting for 3D degree-$6$ harmonic polynomials $h$ whose gradient equilibria $\nabla h = 0$ yield many index-$1$ saddles ($m_1 \ge 46$ for Maxwell's $n = 11$ positive-charge record, $m_1 \ge 56$ for $n = 12$) runs straight into a topological budget constraint before any optimisation starts. Because $\Delta h = 0$ forces $\operatorname{tr}(\nabla^2 h) = 0$, a non-degenerate critical point in $\mathbb{R}^3$ cannot be a local minimum or maximum; every real equilibrium is either an index-$1$ saddle ($\det \nabla^2 h < 0$) or an index-$2$ saddle ($\det \nabla^2 h > 0$). Summing local Poincaré–Hopf indices on a large sphere locks the two counts to the topological degree $d_{\mathrm{top}} = \deg(\nabla h_d / \|\nabla h_d\|)$ of the leading homogeneous harmonic $h_d$:

$$m_2 - m_1 = d_{\mathrm{top}}, \qquad m_1 + m_2 = N_{\mathrm{real}} \le (d - 1)^3.$$

Consequently $N_{\mathrm{real}} = 2 m_1 + d_{\mathrm{top}}$ and $2 m_2 = N_{\mathrm{real}} + d_{\mathrm{top}}$. At $d = 6$ (Bézout bound $N = 125$), an icosahedral leading sextic has $d_{\mathrm{top}} = +11$, so reaching $m_1 = 56$ forces $N_{\mathrm{real}} \ge 123$ — a margin of at most one complex-conjugate pair out of $125$. Switching to a generic leading sextic with $d_{\mathrm{top}} = +1$ lowers that threshold to $N_{\mathrm{real}} \ge 113$ ($10$ roots relaxed), and $d_{\mathrm{top}} = -1$ lowers it to $N_{\mathrm{real}} \ge 111$ ($12$ roots relaxed). At fixed $d_{\mathrm{top}}$, maximising $N_{\mathrm{real}}$ is strictly equivalent to maximising $m_1$.

This study packages three pieces addressing issue `#26`:

1. A pure-`Init` Lean `4.36.0` formalisation (`lean/`) proving the exact algebraic, topological-ledger, spherical-harmonic dimension, and rational Krawczyk certification theorems with zero Mathlib and zero axioms (`288` theorems, `AXIOMS=[]`, `leanchecker --fresh` exit `0`).
2. A 4-adaptation symmetry-broken $C_1$ sensitivity-LP solver (`python/harmonic_lp_solver.py`) operating directly in $\mathbb{C}^3$ over the full $(d^2 - 1)$-dimensional lower-degree solid spherical harmonic space (`24`-dim for $d=5$, `35`-dim for $d=6$), exporting exact integer-harmonic-basis rational polynomials and Krawczyk certificates (`certificates/`).
3. Two independent zero-floating-point exact rational Krawczyk certifiers — pure-stdlib Python (`python/verify_harmonic_krawczyk.py`) and strict ISO C11 with arbitrary-precision dynamic `BigInt`/interval arithmetic (`c/harmonic_cert.c`) — validated by a `44`-mutant single-site mutation test suite (`tests/test_mutations.py`).

## Formal Verification Scope (`lean/`)

All `288` theorems under `lean/HarmonicPoincareHopf/` compile in pure `Init` Lean `4.36.0` with no Mathlib, no `sorry`, no `native_decide`, no custom axioms, and empty `#print axioms` (`[]`) across every declaration, passing `leanchecker --fresh HarmonicPoincareHopf`:

| Module | Theorems | Proved Content |
|---|---:|---|
| `ExactArith.lean` | 204 | Constructive Grothendieck integer `Z` and rational `Q` arithmetic without `propext`/`Classical.choice`/`Quot.sound` |
| `PoincareHopf.lean` | 27 | Exact saddle index-lock identities ($N = 2m_1 + d_{\mathrm{top}}$, $2m_2 = N + d_{\mathrm{top}}$), sign-flip duality, monotone equivalence at fixed $d_{\mathrm{top}}$, exact $d = 6$ thresholds for $n \in \{10, 11, 12\}$ across $d_{\mathrm{top}} \in \{+11, +1, -1\}$, margin parity $125 - N \in \{0, 2\}$ for icosahedral $n = 12$ |
| `SphericalHarmonics.lean` | 21 | Cumulative $C_1$ perturbation count $\sum_{k=1}^{d-1}(2k+1) = d^2 - 1$ (`24` at $d=5$, `35` at $d=6$, `48` at $d=7$), traceless symmetric $3\times 3$ depressed cubic ($c_1 \le 0$), ordered-ring eigenvalue/Morse-index bridge from $\det H < 0$ (index $1$) and $\det H > 0$ (index $2$), and interval sign preservation |
| `Krawczyk.lean` | 36 | Exact rational `Vec3`/`Mat3` $\ell_\infty$ norm bounds, constructive $3\times 3$ adjugate identity $\operatorname{adj}(Y)(Yv) = \det(Y) v$ proving injectivity when $\det Y \ne 0$, Krawczyk fixed-point equivalence, contraction, box self-map, explicit geometric Cauchy decay $\le q^n r$, uniqueness, pairwise disjointness implying distinct roots, and combined Morse-index certification |

**External modelling hypotheses (not proved inside pure-`Init` Lean):** the Lean development takes as inputs the classical theorems that harmonicity rules out Morse indices $0$ and $3$ for non-degenerate critical points, that $\sum \operatorname{ind}_x(\nabla h) = d_{\mathrm{top}}$ on a large sphere (Poincaré–Hopf), that isolated critical points satisfy $N_{\mathrm{real}} \le (d-1)^3$ (Bézout), that real symmetric $3\times 3$ matrices split over $\mathbb{R}$ (spectral theorem), and that contractive self-maps on closed boxes in $\mathbb{R}^3$ admit a limit point (Banach completeness). It also treats $\dim \mathcal{H}_k(\mathbb{R}^3) = 2k + 1$ as a definition of the harmonic space (`harmonicDim`, `SphericalHarmonics.lean:35`), not a proved theorem about the kernel of the Laplacian. The Krawczyk results are stated over rational points, and reach the real roots only through the listed completeness hypothesis. Equally important: certifying $m_1$ index-$1$ saddles of a degree-$d$ harmonic polynomial establishes a local gradient-equilibrium configuration, not yet a global positive-charge Coulomb realisation.

## Empirical Results (`certificates/`)

All four runs below were executed on CPU in `157.48 s` total (`harmonic_lp_solver.py --budget-d5 16 --budget-d6 44`, fixed seeds) and exported into exact rational polynomials in the integer solid spherical harmonic basis (guaranteeing $\Delta h \equiv 0$ identically over $\mathbb{Q}$). Every single real root in every certificate was independently verified by both the Python `Fraction` certifier (`3x -I` parity) and the ISO C11 dynamic `BigInt` certifier (`-O3` and ASan/UBSan).

Only real roots are certified, so each count is a lower bound and the non-real roots are not excluded.

| Case (`certificates/*.json`) | Degree $d$ | Bézout $N$ | Index sum $m_2-m_1$ | Certified $N_{\mathrm{real}}$ (lower bound) | Certified $m_1$ | Certified $m_2$ | Python `max_q` | C11 `-O3` (`ms/pass`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `d5_deg0_c1.json` | 5 | 64 | $0$ | **≥ 34 / 64** | **17** | 17 | `4.27e-3` | `3.48` |
| `d6_deg_plus1_c1.json` | 6 | 125 | $+1$ | **≥ 35 / 125** | **17** | 18 | `2.29e-3` | `6.75` |
| `d6_deg_minus1_c1.json` | 6 | 125 | $-1$ | **≥ 35 / 125** | **18** | 17 | `1.07e-1` | `6.25` |
| `d6_ico_plus11_c1.json` | 6 | 125 | $+11$ | **≥ 37 / 125** | **13** | 24 | `3.02e-3` | `5.62` |

### Reading the numbers honestly

- **Index-lock trade-off observed in the certified sets (descriptive):** `d6_ico_plus11_c1` reached a higher total real root count (`37/125`, improving on the `33/125` icosahedral baseline) than `d6_deg_minus1_c1` (`35/125`), yet `d6_deg_minus1_c1` produced **5 more index-$1$ saddles** (`m_1 = 18` vs `13`, a `+38.5%` gain despite two fewer real roots), and `d6_deg_plus1_c1` produced **4 more** (`m_1 = 17` vs `13`). The index sum shown is $m_2-m_1$ of each certified set, not an independently computed topological degree, so this compares runs rather than confirming the index lock.
- **Remaining gap to literature records:** within a `< 3` minute single-CPU budget starting from generic/Cauchy–Kowalewski initialisers, the $C_1$ sensitivity-LP climbs rapidly from `13–17` to `35–37/125` (and `8` to `34/64` at $d=5$), then plateaus well short of Kintali's `83/125` (`m_1 = 41`), $n = 11$ (`m_1 = 46`, requiring $N_{\mathrm{real}} \ge 91$ at $d_{\mathrm{top}} = -1$), and $n = 12$ (`m_1 = 56`, requiring $N_{\mathrm{real}} \ge 111$ at $d_{\mathrm{top}} = -1$). Issue `#26` therefore remains open; the next natural step is seeding the same `35`-dimensional $C_1$ solver from a high-$N_{\mathrm{real}}$ warm start (such as Kintali's `83/125` polynomial or a structured multi-shell harmonic lift) rather than cold random starts.

## Dual Independent Certifiers and Mutation Suite

Both `python/verify_harmonic_krawczyk.py` and `c/harmonic_cert.c` check all ten exact conditions from scratch with zero floating-point arithmetic in verification logic:

1. Schema, degree bounds, Bézout count $(d-1)^3$, and positive denominators.
2. Exact harmonicity $\Delta h \equiv 0$ identically over $\mathbb{Z}/\mathbb{Q}$ and nonzero leading degree-$d$ homogeneous part.
3. Non-singularity of each preconditioner ($\det Y \ne 0$).
4. Exact residual $\|Y F(x_0)\|_\infty$ at each rational centre $x_0$.
5. Exact Hessian tracelessness $\operatorname{tr}(\nabla^2 h(x_0)) = 0$.
6. Exact rational interval enclosure of $\nabla^2 h(B_\infty(x_0, r))$.
7. Exact induced $\ell_\infty$ contraction bound $q = \|I - Y \nabla^2 h(B)\|_\infty < 1$.
8. Exact Krawczyk box self-map $\|Y F(x_0)\|_\infty + q r < r$.
9. Exact interval determinant sign enclosure ($\det \nabla^2 h(B) < 0$ for index $1$, $\det \nabla^2 h(B) > 0$ for index $2$).
10. Pairwise strict box disjointness $\|x_{0,i} - x_{0,j}\|_\infty > r_i + r_j$ and exact Poincaré–Hopf ledger $m_2 - m_1 = d_{\mathrm{top}}$.

Across all four certificates (`141` certified harmonic saddle boxes), the C11 certifier completes a full verification pass in `22.1 ms` (`~37x` faster than Python `Fraction` at `0.82 s`) with zero warnings under `-std=c11 -Wall -Wextra -Werror -Wpedantic` and zero memory or undefined-behaviour findings under `-fsanitize=address,undefined`.

`tests/test_mutations.py` exercises `44` single-site mutants across three layers (`19` surgical certificate tampering cases checked for 100% agreement between Python and C11, `14` single-line code mutations of `verify_harmonic_krawczyk.py`, and `11` single-line code mutations of `c/harmonic_cert.c`), killing `44/44` under `-I -B`, `-I -O -B`, and `-I -B -W error`.

## Reproduction

Run from `studies/harmonic-poincare-hopf-lp/`:

```bash
# 1. Pure-Init Lean build and fresh kernel check
(cd lean && lake build && leanchecker --fresh HarmonicPoincareHopf)

# 2. Exact Python Krawczyk verification (3x -I parity, pure stdlib)
python3 -I -B python/verify_harmonic_krawczyk.py certificates/d*.json
python3 -I -O -B python/verify_harmonic_krawczyk.py certificates/d*.json
python3 -I -B -W error python/verify_harmonic_krawczyk.py certificates/d*.json

# 3. Independent ISO C11 exact certifier (-O3 benchmark and ASan/UBSan)
cc -std=c11 -Wall -Wextra -Werror -Wpedantic -O3 c/harmonic_cert.c -o /tmp/harmonic_cert_o3
/tmp/harmonic_cert_o3 --bench 5 certificates/d*.json
cc -std=c11 -Wall -Wextra -Werror -Wpedantic -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer c/harmonic_cert.c -o /tmp/harmonic_cert_asan
/tmp/harmonic_cert_asan certificates/d*.json

# 4. Strict mutation suite (44 single-site mutants, 3x -I parity)
python3 -I -B tests/test_mutations.py
python3 -I -O -B tests/test_mutations.py
python3 -I -B -W error tests/test_mutations.py

# 5. Re-run the C1 sensitivity-LP solver (requires numpy and scipy, ~160s CPU)
python3 -I -B python/harmonic_lp_solver.py --budget-d5 16 --budget-d6 44
```
