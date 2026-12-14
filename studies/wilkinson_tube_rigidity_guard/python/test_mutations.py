"""Adversarial single-site mutation test suite (22 strict mutants).

Verifies that our exact C11 oracle, Two-Tier Adaptive Wilkinson-Tube Guard,
independent Python Fraction oracle, and geometric rigidity certificates detect
single-site logic defects and geometric data tampering.

Zero bare `assert` statements so `-I -B`, `-I -O -B`, and `-I -B -W error`
execute identical verification paths.
"""

from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

STUDY_DIR = Path(__file__).resolve().parent.parent
C_DIR = STUDY_DIR / "c"
PY_DIR = STUDY_DIR / "python"

if str(PY_DIR) not in sys.path:
    sys.path.insert(0, str(PY_DIR))

from exact_oracle import (  # noqa: E402
    build_k33_pinned_matrix,
    build_sg_plucker_matrix,
    classify_connelly_exact,
    exact_det_fraction,
    exact_sylvester_inertia_fraction,
    verify_connelly_equilibrium_exact,
    verify_k33_exact,
    verify_sg_exact,
)

# Standalone C11 probe harness compiled against unmutated & mutated C11 sources.
C_PROBE_SOURCE = r"""
#include "exact_rigidity_oracle.h"
#include "wilkinson_guard.h"

#include <stdint.h>
#include <stdio.h>

static int fail(const char *tag) {
    fprintf(stderr, "PROBE_FAIL:%s\n", tag);
    return 1;
}

int main(void) {
    /* 1. Row-swap sign test (3x3 permutation matrix with det = -1, needs swap at k=0). */
    {
        const int64_t P3[9] = {
            0, 1, 0,
            1, 0, 0,
            0, 0, 1
        };
        int ex_s = 0, g_s = 0, g_esc = 0;
        if (exact_bareiss_det_sign(3, P3, &ex_s) != 0 || ex_s != -1) {
            return fail("bareiss_swap_sign");
        }
        if (guard_det_sign(3, P3, &g_s, &g_esc) != 0 || g_s != -1 || g_esc != 0) {
            return fail("guard_swap_sign");
        }
    }

    /* 2. Multi-step Bareiss division test (4x4 matrix with negative first pivot so
     * skipping division by prev_piv = -2 flips determinant sign!). */
    {
        const int64_t B4[16] = {
            -2, 1, 0, 0,
             0, 3, 1, 0,
             0, 0, 5, 1,
             0, 0, 0, 7
        };
        /* Exact det = (-2)*3*5*7 = -210 -> sign = -1.
         * Without Bareiss division by prev_piv=-2, final entry multiplies by (-2) -> +420 (+1)! */
        int ex_s = 0;
        if (exact_bareiss_det_sign(4, B4, &ex_s) != 0 || ex_s != -1) {
            return fail("bareiss_prev_piv_div");
        }
    }

    /* 3. Exact singular matrix (zero pivot column). */
    {
        const int64_t Z3[9] = {
            1, 2, 3,
            2, 4, 6,
            0, 0, 5
        };
        int ex_s = 99;
        if (exact_bareiss_det_sign(3, Z3, &ex_s) != 0 || ex_s != 0) {
            return fail("bareiss_zero_pivot");
        }
    }

    /* 4. Exact Sylvester inertia with negative 1x1 pivot: diag(2, -3, 5). */
    {
        const int64_t D3[9] = {
            2, 0, 0,
            0, -3, 0,
            0, 0, 5
        };
        int p = 0, n = 0, z = 0;
        if (exact_sylvester_inertia(3, D3, &p, &n, &z) != 0 || p != 2 || n != 1 || z != 0) {
            return fail("sylvester_neg_1x1");
        }
    }

    /* 5. Exact Sylvester inertia with 2x2 hyperbolic pivot block [[0, 3], [3, 0]]. */
    {
        const int64_t H2[4] = {
            0, 3,
            3, 0
        };
        int p = 0, n = 0, z = 0;
        if (exact_sylvester_inertia(2, H2, &p, &n, &z) != 0 || p != 1 || n != 1 || z != 0) {
            return fail("sylvester_2x2_hyperbolic");
        }
    }

    /* 6. Connelly equilibrium row-sum rejection test. */
    {
        const int64_t pts[10] = {0,0, 1,0, 0,1, 1,1, -1,0};
        const int64_t bad_row[25] = {
            1, 0, 0, 0, 0,
            0, 0, 0, 0, 0,
            0, 0, 0, 0, 0,
            0, 0, 0, 0, 0,
            0, 0, 0, 0, 0
        };
        if (exact_verify_connelly_equilibrium(5, 2, pts, bad_row) == 0) {
            return fail("connelly_row_sum_accept_bad");
        }
    }

    /* 7. Connelly equilibrium coordinate-moment rejection test (row sums = 0, Omega*P != 0). */
    {
        const int64_t pts[10] = {0,0, 1,0, 0,1, 1,1, 2,0};
        const int64_t bad_coord[25] = {
             1, -1,  0,  0,  0,
            -1,  1,  0,  0,  0,
             0,  0,  0,  0,  0,
             0,  0,  0,  0,  0,
             0,  0,  0,  0,  0
        };
        if (exact_verify_connelly_equilibrium(5, 2, pts, bad_coord) == 0) {
            return fail("connelly_coord_eq_accept_bad");
        }
    }

    /* 8. > 2^53 bit-exact input gate test: diag(2^53+1, 1) is well-conditioned in binary64
     * (rho ~ 1e-15), so ONLY the bit-exact |v| <= 2^53 gate forces immediate Tier-1 escalation. */
    {
        const int64_t M_big[4] = {
            9007199254740993LL, 0,
            0, 1
        };
        int g_s = 0, g_esc = 0;
        if (guard_det_sign(2, M_big, &g_s, &g_esc) != 0 || g_s != 1 || g_esc != 1) {
            return fail("guard_b64_exact_limit");
        }
    }

    /* 9. Planted determinant Wilkinson-tube cliff (exact singular det = 0, binary64 LU gives
     * non-zero residual U[1][1] != 0 with rho ~ 10 > 0.25, so loosening rho < 0.25 -> 1e9
     * produces a FALSE-RIGID non-zero sign!). */
    {
        const int64_t M_tube[4] = {
            700000000000001LL, 2100000000000003LL,
            1000000000000000LL, 3000000000000000LL
        };
        int g_s = 99, g_esc = 0;
        if (guard_det_sign(2, M_tube, &g_s, &g_esc) != 0 || g_s != 0 || g_esc != 1) {
            return fail("guard_det_tube_threshold");
        }
    }

    /* 10. Planted Connelly indefinite & rank-deficient cliff (Rump shift sign test):
     * 2D simplex (0,0),(1,0),(0,1) + extras (1,1),(1,-1).
     * S = [[2e14, 4e14], [4e14, 8e14]] (exact rank-1 PSD, det=0 -> cls=0, NOT +1!).
     * With flipped shift (+alpha), Cholesky falsely certifies +1! */
    {
        const int64_t pts[10] = {0,0, 1,0, 0,1, 1,1, 1,-1};
        /* V = [[-C^T]; I_2]: extra0=(1,1) -> C0=(-1,1,1); extra1=(1,-1) -> C1=(1,1,-1).
         * V = [[1,-1], [-1,-1], [-1,1], [1,0], [0,1]].
         * S = [[2e14, 4e14], [4e14, 8e14]] = [1,2]^T * 2e14 * [1,2].
         * v = V * [1, 2]^T = [-1, -3, 1, 1, 2]^T.
         * Omega = 2e14 * v * v^T (all entries <= 1.8e15 < 2^53!). */
        const int64_t v[5] = {-1, -3, 1, 1, 2};
        const int64_t D0 = 200000000000000LL;
        int64_t Om[25];
        int i, j, g_cls = 99, g_esc = 0;
        for (i = 0; i < 5; ++i) {
            for (j = 0; j < 5; ++j) {
                Om[i * 5 + j] = D0 * v[i] * v[j];
            }
        }
        if (guard_connelly_psd(5, 2, pts, Om, 1, &g_cls, &g_esc) != 0 || g_cls != 0) {
            return fail("guard_rump_shift_sign");
        }
    }

    /* 11. Rank-deficient PSD with ZERO diagonal entry (catches diag <= 0 bug):
     * S = [[10, 0], [0, 0]], V as above, so Omega[4,4] = S[1,1] = 0 and Omega >= 0 (cls = 0). */
    {
        const int64_t pts[10] = {0,0, 1,0, 0,1, 1,1, 1,-1};
        const int64_t v[5] = {1, -1, -1, 1, 0}; /* col 0 of V */
        int64_t Om[25];
        int i, j, g_cls = 99, g_esc = 0;
        for (i = 0; i < 5; ++i) {
            for (j = 0; j < 5; ++j) {
                Om[i * 5 + j] = 10 * v[i] * v[j];
            }
        }
        if (guard_connelly_psd(5, 2, pts, Om, 1, &g_cls, &g_esc) != 0 || g_cls != 0) {
            return fail("guard_zero_diag_rankdef");
        }
    }

    /* 12. Marginal maximal-rank PSD test (catches Rayleigh negative-witness threshold flip):
     * S = [[1e14, 2e14], [2e14, 4e14 + 1]] -> strictly PD (cls = +1), Cholesky fails on
     * shifted matrix S - alpha*I so Rayleigh witness runs with small positive q > 0. */
    {
        const int64_t pts[10] = {0,0, 1,0, 0,1, 1,1, 1,-1};
        const int64_t V[5][2] = {{1,-1}, {-1,-1}, {-1,1}, {1,0}, {0,1}};
        const int64_t S[2][2] = {
            {100000000000000LL, 200000000000000LL},
            {200000000000000LL, 400000000000001LL}
        };
        int64_t Om[25];
        int i, j, a, b, g_cls = 99, g_esc = 0;
        for (i = 0; i < 5; ++i) {
            for (j = 0; j < 5; ++j) {
                int64_t acc = 0;
                for (a = 0; a < 2; ++a) {
                    for (b = 0; b < 2; ++b) {
                        acc += V[i][a] * S[a][b] * V[j][b];
                    }
                }
                Om[i * 5 + j] = acc;
            }
        }
        if (guard_connelly_psd(5, 2, pts, Om, 1, &g_cls, &g_esc) != 0 || g_cls != 1) {
            return fail("guard_rayleigh_threshold");
        }
    }

    /* 13. Degenerate (collinear) prefix simplex test (catches bypassed simplex check):
     * First 3 points (0,0), (1,0), (2,0) are collinear; remaining 2 points (0,1), (1,1).
     * Construct exact valid Connelly equilibrium stress matrix with Omega_{22} strictly PD (2x2),
     * yet full Omega has rank 1 (zero = 4 != 3) or indefinite!
     * Wait: on collinear pts[0..2]=(0,0),(1,0),(2,0) and pts[3]=(0,1), pts[4]=(0,2):
     * Wait: 5 points in R^2 with pts[3]=(0,1), pts[4]=(1,1):
     * Take v1 = (1, -2, 1, 0, 0) (collinear nullvector on first 3 pts: sum=0, sum*x=0, sum*y=0)
     * and v2 = (0, 1, -1, 1, -1) (sum=0, sum*x=1-2+0-1=-2? Wait: x=[0,1,2,0,1] -> 1-2+0-1=-2; fix:
     * v2 = (-1, 2, -1, 0, 0) = -v1. Better: pts[3]=(3,0), pts[4]=(0,1)? If pts[0..3] collinear
     * and pts[4]=(0,1), then v_a = (1, -2, 1, 0, 0) and v_b = (0, 1, -2, 1, 0):
     * Omega = -10 * v_a v_a^T + 10 * v_b v_b^T!
     * Check Omega_{22} (rows/cols 3,4): wait v_a has 0 at 3,4; v_b has 1 at 3, 0 at 4.
     * Instead put pts[0]=(0,0), pts[1]=(1,0), pts[2]=(2,0), pts[3]=(3,0), pts[4]=(4,0)?
     * Then ALL points lie on y=0! Wait: with pts = [(0,0),(1,0),(2,0),(3,0),(4,0)]:
     * v_a = (1, -2, 1, 0, 0) (supported on 0,1,2)
     * v_b = (0, 1, -2, 1, 0) (supported on 1,2,3)
     * v_c = (0, 0, 1, -2, 1) (supported on 2,3,4)
     * Every v_a, v_b, v_c satisfies sum=0, sum*x=0, sum*y=0!
     * Set Omega = -10 * v_a v_a^T + 50 * v_b v_b^T + 50 * v_c v_c^T!
     * Then:
     *   Omega * 1 = 0, Omega * P = 0 (EXACT Connelly equilibrium!),
     *   Full Omega has inertia (2, 1, 2) -> INDEFINITE (cls = -1) AND Omega[i,i] >= 0 for ALL i!
     *   Look at diagonal of Omega:
     *     diag[0] = -10*1 = -10? Wait: add +20 * (v_a + v_b) (v_a + v_b)^T!
     *   Even simpler: take v_a = (1,-2,1,0,0), v_b = (0,1,-2,1,0), v_c = (1,-1,-1,1,0)?
     *   With v_d = (1,-3,3,-1,0) no, we want diag[i] >= 0 for ALL i=0..4 AND Omega_{22} strictly PD!
     *   Let u = (1, -2, 1, 0, 0) and w = (1, -1, -1, 1, 0) and z = (0, 1, -2, 1, 0) and t = (0,0,1,-2,1).
     *   Set Omega = 100*(w w^T) + 100*(t t^T) - 20*(u u^T)!
     *   Check diagonals:
     *     i=0: 100*1 - 20*1 = 80 > 0
     *     i=1: 100*1 - 20*4 = 20 > 0
     *     i=2: 100*1 + 100*1 - 20*1 = 180 > 0
     *     i=3: 100*1 + 100*4 = 500 > 0
     *     i=4: 100*1 = 100 > 0
     *   Check Omega_{22} (rows/cols 3,4):
     *     u[3]=u[4]=0, w[3]=1,w[4]=0, t[3]=-2,t[4]=1 ->
     *     Omega_{22} = 100*[[1,0],[0,0]] + 100*[[4,-2],[-2,1]] = [[500,-200],[-200,100]] -> STRICTLY PD (det=10000>0)!
     *   Check full Omega: u, w, t are linearly independent (support 0..2, 0..3, 2..4 -> det != 0),
     *   so full Omega has EXACT inertia (2, 1, 2) -> STRICTLY INDEFINITE (cls = -1)!
     *   If simplex_is_affinely_independent is bypassed, Rump Cholesky on Omega_{22} certifies +1 (WRONG!!)! */
    {
        const int64_t pts[10] = {0,0, 1,0, 2,0, 3,0, 4,0};
        const int64_t u[5] = {1, -2, 1, 0, 0};
        const int64_t w[5] = {1, -1, -1, 1, 0};
        const int64_t t[5] = {0, 0, 1, -2, 1};
        int64_t Om[25];
        int i, j, g_cls = 99, g_esc = 0;
        for (i = 0; i < 5; ++i) {
            for (j = 0; j < 5; ++j) {
                Om[i * 5 + j] = 100 * w[i] * w[j] + 100 * t[i] * t[j] - 20 * u[i] * u[j];
            }
        }
        if (guard_connelly_psd(5, 2, pts, Om, 1, &g_cls, &g_esc) != 0 || g_cls != -1 || g_esc != 1) {
            return fail("guard_simplex_independence");
        }
    }

    return 0;
}
"""


def compile_and_run_c_probe(
    c_src_dir: Path,
    work_dir: Path,
    cc: str,
    strict_warnings: bool = False,
) -> tuple[bool, str]:
    work_dir.mkdir(parents=True, exist_ok=True)
    probe_c = work_dir / "probe.c"
    probe_c.write_text(C_PROBE_SOURCE, encoding="utf-8")
    probe_bin = work_dir / "probe_bin"
    cmd = [cc, "-std=c11", "-O2", "-ffp-contract=off"]
    if strict_warnings:
        cmd.extend(["-Wall", "-Wextra", "-Werror", "-Wpedantic"])
    cmd.extend([
        "-I",
        str(c_src_dir),
        str(c_src_dir / "exact_rigidity_oracle.c"),
        str(c_src_dir / "wilkinson_guard.c"),
        str(probe_c),
        "-lm",
        "-o",
        str(probe_bin),
    ])
    comp = subprocess.run(cmd, capture_output=True, text=True)
    if comp.returncode != 0:
        return False, f"compile_fail:{comp.stderr.strip()[:200]}"
    run = subprocess.run([str(probe_bin)], capture_output=True, text=True)
    if run.returncode != 0:
        return False, run.stderr.strip() or f"rc={run.returncode}"
    return True, "ok"


def run_python_oracle_checks(mod) -> tuple[bool, str]:
    # 1. Permutation swap sign
    det_p = mod.exact_det_fraction([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    if det_p != -1:
        return False, f"py_det_swap_got_{det_p}"

    # 2. K_{3,3} White-Whiteley identity check on generic off-conic framework
    pts_off = [(0, 0), (5, 0), (0, 7), (3, 4), (-2, 6), (4, -3)]
    try:
        s_off = mod.verify_k33_exact(pts_off)
    except Exception as exc:
        return False, f"py_k33_exc:{exc}"
    if s_off == 0:
        return False, "py_k33_off_returned_zero"

    # 3. 2x2 hyperbolic block Sylvester inertia
    inertia_h = mod.exact_sylvester_inertia_fraction([[0, 5], [5, 0]])
    if inertia_h != (1, 1, 0):
        return False, f"py_sylvester_2x2_got_{inertia_h}"

    # 4. Asymmetric Connelly stress matrix (satisfies Omega*1=0 and Omega*P=0, asymmetric!)
    pts_c = [(0, 0), (1, 0), (0, 1), (1, 1)]
    asym = [
        [1, -1, -1, 1],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ]
    asym_rejected = False
    try:
        mod.verify_connelly_equilibrium_exact(pts_c, asym)
    except ValueError:
        asym_rejected = True
    if not asym_rejected:
        return False, "py_connelly_accepted_asymmetric"

    # 5. Broken coordinate equilibrium (row sums = 0, Omega * P != 0) must be rejected
    bad_eq = [
        [1, -1, 0, 0],
        [-1, 1, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ]
    eq_rejected = False
    try:
        mod.verify_connelly_equilibrium_exact(pts_c, bad_eq)
    except ValueError:
        eq_rejected = True
    if not eq_rejected:
        return False, "py_connelly_accepted_bad_eq"

    return True, "ok"


def load_module_from_path(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not create module spec for {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def apply_exact_single_replace(text: str, target: str, replacement: str, label: str) -> str:
    count = text.count(target)
    if count != 1:
        raise RuntimeError(f"Mutation {label} target matched {count} times (expected exactly 1)")
    return text.replace(target, replacement, 1)


def main() -> int:
    cc = shutil.which("gcc") or shutil.which("cc")
    if cc is None:
        raise RuntimeError("No C11 compiler (gcc/cc) found in PATH")

    tmp_base = os.environ.get("RIGID_WILKINSON_TMPDIR")
    if tmp_base:
        Path(tmp_base).mkdir(parents=True, exist_ok=True)

    c_mutations: list[tuple[str, str, str, str]] = [
        # Group A: C11 exact_rigidity_oracle.c (7 mutants)
        (
            "M01_c_bareiss_drop_swap_sign",
            "exact_rigidity_oracle.c",
            "row_sign = -row_sign;",
            "/* mutated: swap sign dropped */",
        ),
        (
            "M02_c_bareiss_skip_prev_piv_div",
            "exact_rigidity_oracle.c",
            "if (bi_div_exact(&q, &num, &prev_piv) != 0) {\n                    return -1;\n                }",
            "bi_copy(&q, &num); /* mutated: skip Bareiss division */",
        ),
        (
            "M03_c_bareiss_zero_pivot_return_pos",
            "exact_rigidity_oracle.c",
            "if (piv < 0) {\n            *out_sign = 0;\n            return 0;\n        }",
            "if (piv < 0) {\n            *out_sign = 1;\n            return 0;\n        }",
        ),
        (
            "M04_c_sylvester_neg_pivot_as_pos",
            "exact_rigidity_oracle.c",
            "if (sgn_a > 0) {\n                pos++;\n            } else {\n                neg++;\n            }",
            "if (sgn_a > 0) {\n                pos++;\n            } else {\n                pos++;\n            }",
        ),
        (
            "M05_c_sylvester_2x2_block_corrupt",
            "exact_rigidity_oracle.c",
            "pos += 1;\n                neg += 1;",
            "pos += 2;\n                /* mutated: 2x2 hyperbolic inertia corrupted */",
        ),
        (
            "M06_c_connelly_skip_row_sum",
            "exact_rigidity_oracle.c",
            "if (row_sum != 0) {\n                return -1;\n            }",
            "if (0 && row_sum != 0) {\n                return -1;\n            }",
        ),
        (
            "M07_c_connelly_skip_coord_eq",
            "exact_rigidity_oracle.c",
            "if (acc != 0) {\n                    return -1;\n                }",
            "if (0 && acc != 0) {\n                    return -1;\n                }",
        ),
        # Group B: C11 wilkinson_guard.c (7 mutants)
        (
            "M08_c_guard_weaken_b64_exact_gate",
            "wilkinson_guard.c",
            "#define BINARY64_EXACT_INT_LIMIT 9007199254740992LL /* 2^53 */",
            "#define BINARY64_EXACT_INT_LIMIT 9223372036854775807LL /* mutated */",
        ),
        (
            "M09_c_guard_loosen_det_tube_threshold",
            "wilkinson_guard.c",
            "if (isfinite(rho) && rho < 0.25) {",
            "if (isfinite(rho) && rho < 1e9) {",
        ),
        (
            "M10_c_guard_drop_lu_swap_sign",
            "wilkinson_guard.c",
            "swaps++;",
            "/* mutated: LU swap parity dropped */",
        ),
        (
            "M11_c_guard_flip_rump_shift_sign",
            "wilkinson_guard.c",
            "diag = (S[i][i] - alpha);",
            "diag = (S[i][i] + alpha);",
        ),
        (
            "M12_c_guard_diag_le_zero_bug",
            "wilkinson_guard.c",
            "if (Omega[i * n + i] < 0) {",
            "if (Omega[i * n + i] <= 0) {",
        ),
        (
            "M13_c_guard_flip_rayleigh_threshold",
            "wilkinson_guard.c",
            "q < -16.0 * (double)(m + 2) * UNIT_ROUNDOFF * abs_q) {",
            "q < 16.0 * (double)(m + 2) * UNIT_ROUNDOFF * abs_q) {",
        ),
        (
            "M14_c_guard_bypass_simplex_check",
            "wilkinson_guard.c",
            "if (!simplex_is_affinely_independent(d, P)) {",
            "if (0 && !simplex_is_affinely_independent(d, P)) {",
        ),
    ]

    py_mutations: list[tuple[str, str, str]] = [
        # Group C: Python exact_oracle.py (5 mutants)
        (
            "M15_py_det_drop_swap_sign",
            "det_sign = -det_sign",
            "det_sign = det_sign",
        ),
        (
            "M16_py_k33_corrupt_ww_identity",
            "expected_r = -(pts[1][0] - pts[0][0]) * det_c",
            "expected_r = (pts[1][0] - pts[0][0]) * det_c",
        ),
        (
            "M17_py_sylvester_2x2_corrupt",
            "pos += 1\n            neg += 1",
            "pos += 2\n            neg += 0",
        ),
        (
            "M18_py_connelly_skip_symmetry",
            'if omega[i][j] != omega[j][i]:\n                raise ValueError(f"Stress matrix asymmetric at ({i},{j})")',
            "if False and omega[i][j] != omega[j][i]:\n                raise ValueError('mutated')",
        ),
        (
            "M19_py_connelly_skip_coord_eq",
            'if acc != 0:\n                raise ValueError(f"Equilibrium failed at vertex {i}, coord {c}: {acc}")',
            "if False and acc != 0:\n                raise ValueError('mutated')",
        ),
    ]

    killed = 0
    total = len(c_mutations) + len(py_mutations) + 3

    with tempfile.TemporaryDirectory(dir=tmp_base) as td_str:
        td = Path(td_str)

        # Verify unmutated C11 baseline passes 100% under strict warnings
        base_ok, base_msg = compile_and_run_c_probe(C_DIR, td / "base_c", cc, strict_warnings=True)
        if not base_ok:
            raise RuntimeError(f"Unmutated C11 probe failed: {base_msg}")

        # Verify unmutated Python baseline passes 100%
        base_mod = load_module_from_path("exact_oracle_base", PY_DIR / "exact_oracle.py")
        py_ok, py_msg = run_python_oracle_checks(base_mod)
        if not py_ok:
            raise RuntimeError(f"Unmutated Python probe failed: {py_msg}")

        # Run Group A + B (C11 mutants)
        for label, fname, target, repl in c_mutations:
            m_dir = td / label
            m_src = m_dir / "src"
            m_src.mkdir(parents=True, exist_ok=True)
            for src_file in C_DIR.iterdir():
                if src_file.is_file():
                    shutil.copy2(src_file, m_src / src_file.name)
            fpath = m_src / fname
            orig = fpath.read_text(encoding="utf-8")
            patched = apply_exact_single_replace(orig, target, repl, label)
            fpath.write_text(patched, encoding="utf-8")
            ok, msg = compile_and_run_c_probe(m_src, m_dir / "build", cc)
            if ok:
                raise RuntimeError(f"SURVIVING MUTANT: {label}")
            killed += 1

        # Run Group C (Python mutants)
        py_orig = (PY_DIR / "exact_oracle.py").read_text(encoding="utf-8")
        for label, target, repl in py_mutations:
            m_file = td / f"{label}.py"
            patched = apply_exact_single_replace(py_orig, target, repl, label)
            m_file.write_text(patched, encoding="utf-8")
            mod = load_module_from_path(label, m_file)
            ok, msg = run_python_oracle_checks(mod)
            if ok:
                raise RuntimeError(f"SURVIVING MUTANT: {label}")
            killed += 1

        # Group D: Geometric Data Tampering (3 mutants)
        # M20: K_{3,3} exact parabola y = x^2 perturbed by +1 off conic
        pts_parab = [(x, x * x) for x in (-3, -1, 2, -2, 1, 3)]
        if verify_k33_exact(pts_parab) != 0:
            raise RuntimeError("Baseline parabola K33 was not singular")
        pts_parab_tampered = list(pts_parab)
        pts_parab_tampered[5] = (3, 10)
        if verify_k33_exact(pts_parab_tampered) == 0:
            raise RuntimeError("SURVIVING MUTANT: M20_data_tamper_k33_conic")
        killed += 1

        # M21: Hunt 3-3 exact octahedral Stewart-Gough singularity perturbed by +1
        U = [(2, 0, 0), (-2, 4, 0), (0, -4, 0)]
        m0 = ((U[1][0] + U[2][0]) // 2 - U[0][0], (U[1][1] + U[2][1]) // 2 - U[0][1])
        m1 = ((U[2][0] + U[0][0]) // 2 - U[1][0], (U[2][1] + U[0][1]) // 2 - U[1][1])
        V = [(0, 0, 5), (m0[0], m0[1], 5), (m0[0] + m1[0], m0[1] + m1[1], 5)]
        A_sg = [U[0], U[0], U[1], U[1], U[2], U[2]]
        B_sg = [V[0], V[1], V[1], V[2], V[2], V[0]]
        if verify_sg_exact(A_sg, B_sg) != 0:
            raise RuntimeError("Baseline Hunt 3-3 Stewart-Gough was not singular")
        B_sg_tampered = list(B_sg)
        B_sg_tampered[3] = (B_sg[3][0] + 1, B_sg[3][1], B_sg[3][2])
        if verify_sg_exact(A_sg, B_sg_tampered) == 0:
            raise RuntimeError("SURVIVING MUTANT: M21_data_tamper_sg_singularity")
        killed += 1

        # M22: Exact Connelly equilibrium stress matrix perturbed by +1 on off-diagonal
        pts_conn = [(0, 0), (1, 0), (0, 1), (1, 1)]
        v_c = [1, -1, -1, 1]
        om_conn = [[10 * v_c[i] * v_c[j] for j in range(4)] for i in range(4)]
        cls_c, _ = classify_connelly_exact(pts_conn, om_conn)
        if cls_c != 1:
            raise RuntimeError(f"Baseline Connelly stress class expected +1, got {cls_c}")
        om_tampered = [list(r) for r in om_conn]
        om_tampered[0][1] += 1
        om_tampered[1][0] += 1
        tamper_caught = False
        try:
            verify_connelly_equilibrium_exact(pts_conn, om_tampered)
        except ValueError:
            tamper_caught = True
        if not tamper_caught:
            raise RuntimeError("SURVIVING MUTANT: M22_data_tamper_connelly_stress")
        killed += 1

    print(f"MUTATIONS_KILLED={killed}/{total} (100.0%)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
