# Adaptive Wilkinson-Tube Rigidity & Stress-Matrix Guard

**Claimed, pending independent review.** Near an algebraic singularity, whether a bar-and-joint framework is infinitesimally rigid, whether a six-leg parallel robot is architecturally safe, or whether a Connelly equilibrium stress matrix certifies universal rigidity comes down to the sign of a determinant or the Sylvester inertia of a symmetric block. In IEEE-754 `binary64`, that sign flips silently while residuals and standard rank heuristics stay plausible; even enabling or disabling fused multiply-add (`-ffp-contract=fast` vs `-ffp-contract=off`) changes which configurations fail.

Rather than paying arbitrary-precision cost on every query or trusting floating-point thresholds near a cliff, this study pairs a fast `binary64` tier carrying an explicit perturbation bound (the Wilkinson tube) with a zero-float, zero-heap exact integer Bareiss and Sylvester oracle that fires strictly when the floating-point margin cannot separate the answer from zero.

## Attribution & Scope

- **Classical foundations (established prior work):** Maxwell (1864) equilibrium counting, Bolker–Roth (1980) bipartite $K_{m,n}$ conic flexes, White–Whiteley (1983) pure conditions, Hunt (1983) and Merlet (1989) Stewart–Gough Plücker-line singularities, Connelly (1982, 2005) equilibrium stress matrices and universal rigidity, Bareiss (1968) fraction-free integer elimination, and Higham (2002) / Rump (2006) perturbation and floating-point error bounds.
- **Contributions of this study:**
  1. A zero-shared-code dual exact oracle: pure-stdlib Python (`int` / `fractions.Fraction`) and zero-float, zero-heap ISO C11 multi-word stack integer Bareiss determinant and Sylvester inertia routines (`exact_rigidity_oracle.o` imports only `memcpy`, `memset`, and `__stack_chk_fail`).
  2. A Two-Tier Adaptive Wilkinson-Tube Guard (`Tier 0` `binary64` with explicit Weyl/Gershgorin/perturbation radius bound escalating to `Tier 1` exact integer arithmetic only inside the tube).
  3. A deterministic `N = 4,000` benchmark (`3,000` planted singularities/near-singular cliffs and `1,000` matched well-conditioned controls across three rigidity families), an unconditioned `100,000`-framework C11 `-O2` throughput benchmark, five-way parity verification, and `22/22` strict mutation tests.
  4. `107` Pure-`Init` Lean `4.36.0` theorems (`17` zero-axiom, `90` `{propext}`-only; `axioms ⊆ {propext}`, verified by `leanchecker --fresh`).

## Empirical Results (`N = 4,000` Suite)

Deterministic suite SHA-256: `a1ae272ee9e8831e6907ae5e9b21376586cb0cff3bb7c8eebc4b2a8bf385af71` (`seed = 20261214`). Across all `4,000` frameworks (`222,012` bit-exact integer matrix entries), the Python exact oracle, C11 `-O2` strict (`-ffp-contract=off`), C11 `-O2` FMA (`-mfma -ffp-contract=fast`), and C11 ASan/UBSan builds agree on `4,000/4,000` exact classifications, with `0/4,000` Adaptive Guard errors and `0/1,000` escalations on matched controls.

### Family 1 — 2D Bipartite $K_{3,3}$ Conic Singularities (`1,000` cliffs + `334` controls)

White–Whiteley pure condition: the $9\times 9$ pinned rigidity determinant vanishes iff the six vertices lie on a conic ($\det C(p) = 0$).

| Mode | Method | Rank errors (`/1,000` cliffs) | False-Rigid | False-Flexible | Det sign flips | Control errors (`/334`) | Escalations (cliffs / controls) | Holm-adjusted exact McNemar $p$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Strict (`-ffp-contract=off`) | `binary64` LU | 161 | 18 | 143 | 196 | 0 | — | `6.842e-49` |
| Strict (`-ffp-contract=off`) | `binary64` SVD | 332 | 0 | 332 | — | 0 | — | `9.144e-100` |
| FMA (`-mfma -ffp-contract=fast`) | `binary64` LU | 167 | 22 | 145 | 200 | 0 | — | `1.069e-50` |
| FMA (`-mfma -ffp-contract=fast`) | `binary64` SVD | 332 | 0 | 332 | — | 0 | — | `9.144e-100` |
| Both strict & FMA | **Adaptive Guard** | **0** | **0** | **0** | **0** | **0** | `994 / 0` | baseline (`0` errors) |

### Family 2 — 3D Stewart–Gough Plücker-Line Singularities (`1,000` cliffs + `333` controls)

Six-leg Gough–Stewart platform Plücker-line Jacobian $J(p) \in \mathbb{Z}^{6\times 6}$ near Hunt/Merlet architectural singularities where the platform gains an infinitesimal screw motion.

| Mode | Method | Rank errors (`/1,000` cliffs) | False-Safe / False-Rigid | False-Flexible | Det sign flips | Control errors (`/333`) | Escalations (cliffs / controls) | Holm-adjusted exact McNemar $p$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Strict (`-ffp-contract=off`) | `binary64` LU | 396 | 298 | 98 | 397 | 0 | — | `6.196e-119` |
| Strict (`-ffp-contract=off`) | `binary64` SVD | 299 | 0 | 299 | — | 0 | — | `5.891e-90` |
| FMA (`-mfma -ffp-contract=fast`) | `binary64` LU | 422 | 324 | 98 | 423 | 0 | — | `9.233e-127` |
| FMA (`-mfma -ffp-contract=fast`) | `binary64` SVD | 299 | 0 | 299 | — | 0 | — | `5.891e-90` |
| Both strict & FMA | **Adaptive Guard** | **0** | **0** | **0** | **0** | **0** | `833 / 0` | baseline (`0` errors) |

### Family 3 — Connelly Equilibrium Stress-Matrix PSD & Universal Rigidity (`1,000` cliffs + `333` controls)

Equilibrium stress matrix $\Omega(\omega) = V S V^\top$ on an affine-spanning framework ($\Omega \mathbf{1} = 0$, $\Omega P = 0$), classified into universally rigid ($\Omega \succeq 0$, exact nullity $d+1$), PSD rank-deficient ($\Omega \succeq 0$, nullity $> d+1$), or strictly indefinite. Results match identically across strict and FMA modes.

| Method | Total errors (`/1,000` cliffs) | False-PSD (indefinite called PSD) | False-Universally-Rigid (indef / rank-def) | False-Unstable | Control errors (`/333`) | Escalations (cliffs / controls) | Holm-adjusted exact McNemar $p$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `binary64` Jacobi `eigvalsh` (ternary) | 667 | 334 | 0 (`0 / 0`) | 333 | 0 | — | `1.960e-200` |
| `binary64` Cholesky (binary UR) | 180 | — | 149 (`21 / 128`) | 31 | 0 | — | `2.610e-54` |
| **Adaptive Guard** | **0** | **0** | **0 (`0 / 0`)** | **0** | **0** | `992 / 0` | baseline (`0` errors) |

### Well-Conditioned Throughput (`N = 100,000`, C11 `-O2`)

Measured on `100,000` well-conditioned integer frameworks (`33,334` $K_{3,3}$, `33,333` Stewart–Gough, `33,333` Connelly) generated without conditioning on the guard verdict. Escalation rate: **`0 / 100,000` (`0.0000%`)**.

| Family | Bare LU / Cholesky (ns) | Bare SVD / `eigvalsh` (ns) | Adaptive Guard (ns) | Overhead vs LU / Cholesky | Speedup vs SVD / `eigvalsh` |
|---|---:|---:|---:|---:|---:|
| F1 ($K_{3,3}$ $9\times 9$) | 278.98 | 7,817.22 | 444.10 | `+59.19%` | `17.60x` |
| F2 (Stewart–Gough $6\times 6$) | 127.57 | 2,243.54 | 217.29 | `+70.33%` | `10.32x` |
| F3 (Connelly stress block) | 30.54 | 3,201.77 | 48.11 (`134.84` w/ eq check) | `+57.52%` | `66.55x` |
| **Combined (`100,000`)** | **146.29** | **4,431.65** | **236.81** | **`+61.87%`** | **`18.71x`** |

## Pure-`Init` Lean `4.36.0` Formal Certificates

The `lean/` library compiles with Pure-`Init` Lean `4.36.0` (zero Mathlib, zero external packages, zero `sorry`/`axiom`/`native_decide`/`omega`/`grind`/`funext`), passes `lake env leanchecker --fresh WilkinsonRigidityGuard`, and satisfies **`axioms ⊆ {propext}` across all `107` public theorems** (`17` zero-axiom, `90` `{propext}`-only):

| Module | Public theorems | Core formalised results |
|---|---:|---|
| `IntRing.lean` | 37 | Pure-`Init` `[propext]`-only polynomial reflection normaliser (`List.rec`/`PExpr.rec`, zero `brecOn`) and `Int`/`Nat` order helpers |
| `WilkinsonTubeGuard.lean` | 31 | Integer/rational Wilkinson-tube margin sufficiency (`|approx| > err_bound → sign(approx) = sign(exact)`), exact $2\times 2$ and $3\times 3$ Bareiss/Sylvester PSD & indefiniteness criteria, exact adjugate kernel triviality |
| `ExactDet.lean` | 11 | Universal $n\times n$ exact integer Laplace determinant, column-swap skew-symmetry, elementary column invariance, universal null-vector singularity (`A q = 0, q k ≠ 0 → det n A = 0`) |
| `K33ConicPureCondition.lean` | 11 | Universal Bolker–Roth conic flex annihilation, universal $6\times 6$ conic determinant vanishing (parabola, circle, hyperbola, general conic), non-triviality of the parabola flex, concrete off-conic $9\times 9$ adjugate rigidity certificate (`det = -12`) |
| `StewartGoughPlucker.lean` | 7 | Plücker-line orthogonality (`d · m = 0`), Merlet $6$-$6$ linear-complex screw singularity (`det 6 J = 0`), universal Hunt $3$-$3$ median-dual octahedral singularity (`det 6 J = 0`), concrete off-singularity $6\times 6$ adjugate certificate (`det = -5`) |
| `ConnellyStressMatrix.lean` | 10 | Exact trivial-kernel invariance in 2D and 3D ($\Omega \mathbf{1} = 0$, $\Omega P = 0$, every affine motion lies in $\ker \Omega$), exact singularity $\det \Omega = 0$, congruence quadratic-form reduction $x^\top (V S V^\top) x = (V^\top x)^\top S (V^\top x)$, PSD sufficiency and negative-witness inheritance |

## Scope Limits & Caveats

- **Exact input domain:** The Tier-0 cast assumes integer or cleared-denominator rational entries with `|entry| ≤ 2^53` so `binary64` represents the input matrix without rounding. Irrational realisations require validated rational intervals before applying these guards.
- **Connelly stress preconditions:** The reduced block $\Omega = V S V^\top$ certifies $\Omega \succeq 0$ and exact nullity $d+1$ given an affine-spanning base simplex and exact equilibrium ($\Omega \mathbf{1} = 0$, $\Omega P = 0$); it does not test global congruence classes or unilateral cable/strut sign constraints beyond the given stress weights.
- **Tier-1 cost and fixed limb ceiling:** Inside the Wilkinson tube, exact multi-word Bareiss elimination is substantially slower than bare `binary64`; the `0.00%` escalation figure holds on well-conditioned frameworks, not on workloads concentrated near singularities. The stack-allocated C11 `bigint_t` uses a fixed limb ceiling (`BIGINT_MAX_WORDS`) and fails closed with an explicit overflow error rather than wrapping if exceeded.
- **Planted-cliff benchmark design:** The `3,000` cliff cases are intentionally constructed near algebraic singularities to expose silent floating-point flips; empirical flip rates quantify vulnerability near cliffs rather than an average over arbitrary industrial scenes.
- **Boundary between machine-checked and empirically validated layers:** The Lean `4.36.0` library machine-checks the abstract Wilkinson-tube sign-preservation sufficiency (`wilkinson_tube_sign_int`/`_rat`), exact $2\times 2$/$3\times 3$ Bareiss/Sylvester PSD criteria, universal $K_{3,3}$ conic and Stewart–Gough Plücker singularities, and Connelly affine-kernel invariance. The C11 IEEE-754 Higham–Neumann backward-error recurrence and Rump shifted-Cholesky fast path (`c/wilkinson_guard.c`) are validated by five-way dual-oracle parity (`4,000/4,000`) and single-site mutation testing (`22/22`) rather than formalised at the IEEE-754 rounding level.

## Reproduce

From the repository root, on Linux with Python 3.10+, GCC (with ASan/UBSan), and Lean `4.36.0` (with `leanchecker`):

```sh
# 1. Zero-float/zero-heap check on standalone C11 exact oracle
gcc -std=c11 -O2 -Wall -Wextra -Werror -c \
  studies/wilkinson_tube_rigidity_guard/c/exact_rigidity_oracle.c -o /var/tmp/exact_rigidity_oracle.o
nm -u /var/tmp/exact_rigidity_oracle.o

# 2. Five-way Python + C11 parity across N = 4,000 frameworks + 100,000 throughput benchmark
PYTHONDONTWRITEBYTECODE=1 python3 -I -B studies/wilkinson_tube_rigidity_guard/python/generate_and_verify.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B studies/wilkinson_tube_rigidity_guard/python/generate_and_verify.py --skip-throughput
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error studies/wilkinson_tube_rigidity_guard/python/generate_and_verify.py --skip-throughput

# 3. 22 strict mutation tests (three Python modes)
PYTHONDONTWRITEBYTECODE=1 python3 -I -B studies/wilkinson_tube_rigidity_guard/python/test_mutations.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B studies/wilkinson_tube_rigidity_guard/python/test_mutations.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error studies/wilkinson_tube_rigidity_guard/python/test_mutations.py

# 4. Pure-Init Lean 4.36.0 build, fresh kernel check, and exhaustive 107-theorem axiom audit
(cd studies/wilkinson_tube_rigidity_guard/lean && lake build && lake env leanchecker --fresh WilkinsonRigidityGuard)
PYTHONDONTWRITEBYTECODE=1 python3 -I -B studies/wilkinson_tube_rigidity_guard/python/verify_lean_axioms.py

# 5. Artifact integrity check
(cd studies/wilkinson_tube_rigidity_guard && sha256sum -c SHA256SUMS)
```
