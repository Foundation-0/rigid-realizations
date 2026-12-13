"""Strict single-site mutation test suite for the independent Python and ISO C11
exact rational Krawczyk & Poincare-Hopf certifiers.

Zero bare `assert`s. Pure Python stdlib + system C11 compiler (`cc`).
Verifies 100% parity under `-I -B`, `-I -O -B`, and `-I -B -W error`.

Mutation layers (47 single-site mutants total):
  - Layer A (20 mutants): Surgical certificate tampering tested against BOTH
    `python/verify_harmonic_krawczyk.py` and compiled `c/harmonic_cert.c`.
  - Layer B (15 mutants): Single-line code mutations of `verify_harmonic_krawczyk.py`.
  - Layer C (12 mutants): Single-line code mutations of `c/harmonic_cert.c`.
"""
from __future__ import annotations

import copy
import importlib.util
import json
import pathlib
import subprocess
import sys
import tempfile
import time
from typing import Callable, Dict, List, Tuple


STUDY_DIR = pathlib.Path(__file__).resolve().parent.parent
PY_VERIFIER_PATH = STUDY_DIR / "python" / "verify_harmonic_krawczyk.py"
C_VERIFIER_PATH = STUDY_DIR / "c" / "harmonic_cert.c"
CERT_DIR = STUDY_DIR / "certificates"


def _load_py_module(path: pathlib.Path, mod_name: str):
    spec = importlib.util.spec_from_file_location(mod_name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load Python module from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def _compile_c(src: pathlib.Path, out_bin: pathlib.Path, opt: str = "-O2", extra_flags: Tuple[str, ...] = ()) -> None:
    cmd = ["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", opt, *extra_flags, str(src), "-o", str(out_bin)]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"C11 compile failed ({' '.join(cmd)}):\n{proc.stderr}")


def _run_c_verifier(bin_path: pathlib.Path, cert_path: pathlib.Path) -> bool:
    proc = subprocess.run([str(bin_path), str(cert_path)], capture_output=True, text=True)
    return proc.returncode == 0


def _build_tampered_certs(base_cert: dict) -> Dict[str, dict]:
    """Construct 20 surgical single-site tampered certificates targeting distinct invariants."""
    muts: Dict[str, dict] = {}

    # Find indices of an index-1 root and an index-2 root
    idx_m1 = next((i for i, r in enumerate(base_cert["roots"]) if r["morse_index"] == 1), None)
    idx_m2 = next((i for i, r in enumerate(base_cert["roots"]) if r["morse_index"] == 2), None)
    if idx_m1 is None or idx_m2 is None:
        raise RuntimeError("Base certificate must contain both index-1 and index-2 roots")

    # M01: Non-harmonic perturbation (0-root d=5 cert so ONLY harmonicity check catches it!)
    c = {
        "schema": "harmonic_krawczyk_cert_v1",
        "case_id": "m01_non_harmonic_zero_roots",
        "degree": 5,
        "bezout_bound": 64,
        "d_top": 0,
        "n_real_claimed": 0,
        "m1_claimed": 0,
        "m2_claimed": 0,
        "common_coeff_den": "1",
        "monomials": [[5, 0, 0, "1"], [3, 2, 0, "-10"], [1, 4, 0, "5"], [2, 0, 0, "1"]],
        "roots": [],
    }
    muts["M01_non_harmonic"] = c

    # M02: Vanishing degree-d leading part (0-root d=5 cert with valid deg-3 harmonic so ONLY has_top_degree catches it!)
    c = {
        "schema": "harmonic_krawczyk_cert_v1",
        "case_id": "m02_zero_leading_part",
        "degree": 5,
        "bezout_bound": 64,
        "d_top": 0,
        "n_real_claimed": 0,
        "m1_claimed": 0,
        "m2_claimed": 0,
        "common_coeff_den": "1",
        "monomials": [[3, 0, 0, "1"], [1, 2, 0, "-3"]],
        "roots": [],
    }
    muts["M02_zero_leading_part"] = c

    # M03: Duplicate zero-coeff monomial (polynomial unchanged, so ONLY duplicate check catches it!)
    c = copy.deepcopy(base_cert)
    c["monomials"].append([1, 0, 0, "0"])
    c["monomials"].append([1, 0, 0, "0"])
    # Ensure [1,0,0] wasn't already duplicated differently: remove existing [1,0,0] first
    c["monomials"] = [m for m in base_cert["monomials"] if not (m[0] == 1 and m[1] == 0 and m[2] == 0)]
    orig_100 = next((m for m in base_cert["monomials"] if m[0] == 1 and m[1] == 0 and m[2] == 0), None)
    if orig_100 is not None:
        c["monomials"].append(copy.deepcopy(orig_100))
        c["monomials"].append([1, 0, 0, "0"])
    else:
        c["monomials"].append([1, 0, 0, "0"])
        c["monomials"].append([1, 0, 0, "0"])
    muts["M03_duplicate_monomial"] = c

    # M04: Exponent sum exceeds degree (zero coeff so ONLY exponent bound catches it!)
    c = copy.deepcopy(base_cert)
    deg = int(c["degree"])
    c["monomials"].append([deg + 1, 0, 0, "0"])
    muts["M04_exponent_exceeds_degree"] = c

    # M05: Wrong bezout_bound
    c = copy.deepcopy(base_cert)
    c["bezout_bound"] = int(c["bezout_bound"]) + 1
    muts["M05_wrong_bezout_bound"] = c

    # M06: Wrong schema
    c = copy.deepcopy(base_cert)
    c["schema"] = "harmonic_krawczyk_cert_v0"
    muts["M06_wrong_schema"] = c

    # M07: Non-positive common_coeff_den
    c = copy.deepcopy(base_cert)
    c["common_coeff_den"] = "0"
    muts["M07_zero_common_den"] = c

    # M08: Wrong d_top (Poincare-Hopf ledger mismatch; m1/m2/n_real still match!)
    c = copy.deepcopy(base_cert)
    c["d_top"] = int(c["d_top"]) + 2
    muts["M08_wrong_d_top"] = c

    # M09: Wrong m1_claimed/m2_claimed while d_top stays equal to certified m2-m1 (ONLY m1/m2 claim check catches it!)
    c = copy.deepcopy(base_cert)
    c["m1_claimed"] = int(c["m1_claimed"]) + 1
    c["m2_claimed"] = int(c["m2_claimed"]) - 1
    muts["M09_wrong_m1_m2_claim"] = c

    # M10: Forbidden harmonic local minimum (morse_index = 0)
    c = copy.deepcopy(base_cert)
    c["roots"][idx_m1]["morse_index"] = 0
    muts["M10_morse_index_0"] = c

    # M11: Forbidden harmonic local maximum (morse_index = 3)
    c = copy.deepcopy(base_cert)
    c["roots"][idx_m2]["morse_index"] = 3
    muts["M11_morse_index_3"] = c

    # M12: Flipped index-1 -> index-2 with ledger adjusted so ONLY det > 0 check catches it
    c = copy.deepcopy(base_cert)
    c["roots"][idx_m1]["morse_index"] = 2
    c["m1_claimed"] = int(c["m1_claimed"]) - 1
    c["m2_claimed"] = int(c["m2_claimed"]) + 1
    c["d_top"] = int(c["m2_claimed"]) - int(c["m1_claimed"])
    muts["M12_flipped_idx1_to_idx2"] = c

    # M13: Flipped index-2 -> index-1 with ledger adjusted so ONLY det < 0 check catches it
    c = copy.deepcopy(base_cert)
    c["roots"][idx_m2]["morse_index"] = 1
    c["m1_claimed"] = int(c["m1_claimed"]) + 1
    c["m2_claimed"] = int(c["m2_claimed"]) - 1
    c["d_top"] = int(c["m2_claimed"]) - int(c["m1_claimed"])
    muts["M13_flipped_idx2_to_idx1"] = c

    # M14: Singular preconditioner Y (zero row 0 -> det Y == 0)
    c = copy.deepcopy(base_cert)
    c["roots"][0]["Y"][0] = ["0", "1"]
    c["roots"][0]["Y"][1] = ["0", "1"]
    c["roots"][0]["Y"][2] = ["0", "1"]
    muts["M14_singular_Y"] = c

    # M15: Bad preconditioner Y (scale Y by 10 -> q >= 1, still nonsingular!)
    c = copy.deepcopy(base_cert)
    for pair in c["roots"][0]["Y"]:
        pair[0] = str(int(pair[0]) * 10)
    muts["M15_non_contractive_Y"] = c

    # M16: Zero radius
    c = copy.deepcopy(base_cert)
    c["roots"][0]["radius"] = ["0", "1"]
    muts["M16_zero_radius"] = c

    # M17: Negative denominator in x0 (flip BOTH num and den so rational value is IDENTICAL; ONLY den <= 0 guard catches it!)
    c = copy.deepcopy(base_cert)
    c["roots"][0]["x0"][0] = str(-int(c["roots"][0]["x0"][0]))
    c["roots"][0]["x0"][1] = str(-int(c["roots"][0]["x0"][1]))
    muts["M17_negative_den"] = c

    # M18: Shifted center x0 by 2*radius so q < 1 still holds but ||Y F(x0)|| + q*r >= r!
    c = copy.deepcopy(base_cert)
    r0 = c["roots"][0]
    xn = int(r0["x0"][0])
    xd = int(r0["x0"][1])
    rn = int(r0["radius"][0])
    rd = int(r0["radius"][1])
    # x0_new = xn/xd + 2 * rn/rd = (xn*rd + 2*rn*xd) / (xd*rd)
    r0["x0"][0] = str(xn * rd + 2 * rn * xd)
    r0["x0"][1] = str(xd * rd)
    muts["M18_shifted_x0_breaks_self_map"] = c

    # M19: Duplicate root box (replaces root 1 with root 0 and adjusts ledger so ONLY disjointness catches it!)
    c = copy.deepcopy(base_cert)
    old_m1 = c["roots"][1]["morse_index"]
    new_m1 = c["roots"][0]["morse_index"]
    c["roots"][1] = copy.deepcopy(c["roots"][0])
    if old_m1 != new_m1:
        if new_m1 == 1:
            c["m1_claimed"] = int(c["m1_claimed"]) + 1
            c["m2_claimed"] = int(c["m2_claimed"]) - 1
        else:
            c["m1_claimed"] = int(c["m1_claimed"]) - 1
            c["m2_claimed"] = int(c["m2_claimed"]) + 1
        c["d_top"] = int(c["m2_claimed"]) - int(c["m1_claimed"])
    muts["M19_overlapping_boxes"] = c

    # M20: Missing root (length mismatch with n_real_claimed)
    c = copy.deepcopy(base_cert)
    c["roots"] = c["roots"][:-1]
    muts["M20_missing_root"] = c

    return muts


def _single_replace(src: str, target: str, replacement: str, label: str) -> str:
    cnt = src.count(target)
    if cnt != 1:
        raise RuntimeError(f"Mutant {label}: expected 1 occurrence of target, found {cnt}")
    return src.replace(target, replacement, 1)


def main() -> int:
    t0 = time.perf_counter()
    cert_files = sorted(CERT_DIR.glob("d*.json"))
    if not cert_files:
        raise RuntimeError(f"No certificate JSON files found in {CERT_DIR}")

    py_mod = _load_py_module(PY_VERIFIER_PATH, "verify_harmonic_krawczyk_orig")

    with tempfile.TemporaryDirectory(prefix="harmonic_mut_") as tmp_str:
        tmp_dir = pathlib.Path(tmp_str)
        c_bin = tmp_dir / "harmonic_cert_o2"
        _compile_c(C_VERIFIER_PATH, c_bin, opt="-O2")

        # 0. Positive baseline: BOTH Python and C11 must PASS every certificate in certificates/
        for cf in cert_files:
            py_mod.verify_certificate_file(cf)
            if not _run_c_verifier(c_bin, cf):
                raise RuntimeError(f"C11 verifier rejected valid certificate {cf.name}")
        print(f"[BASELINE] Positive parity PASS across {len(cert_files)} certificates (Python + C11)")

        # Pick fastest valid cert (d5_deg0_c1.json) as base for surgical mutation killing
        base_path = CERT_DIR / "d5_deg0_c1.json"
        if not base_path.exists():
            base_path = cert_files[0]
        base_cert = json.loads(base_path.read_text(encoding="utf-8"))

        # =====================================================================
        # Layer A: 20 surgical certificate tampering mutants (Python AND C11!)
        # =====================================================================
        tampered = _build_tampered_certs(base_cert)
        tampered_paths: Dict[str, pathlib.Path] = {}
        layer_a_killed = 0
        for name, mcert in tampered.items():
            mp = tmp_dir / f"{name}.json"
            mp.write_text(json.dumps(mcert), encoding="utf-8")
            tampered_paths[name] = mp

            py_rejected = False
            try:
                py_mod.verify_certificate_dict(mcert)
            except py_mod.VerificationError:
                py_rejected = True
            if not py_rejected:
                raise RuntimeError(f"Layer A SURVIVOR (Python): {name} was accepted!")

            c_accepted = _run_c_verifier(c_bin, mp)
            if c_accepted:
                raise RuntimeError(f"Layer A SURVIVOR (C11): {name} was accepted!")
            layer_a_killed += 1
        print(f"[LAYER A] Certificate tampering mutants killed: {layer_a_killed}/{len(tampered)} (Python + C11 100% parity)")

        # =====================================================================
        # Layer B: 15 non-equivalent single-site Python verifier code mutants
        # =====================================================================
        py_src = PY_VERIFIER_PATH.read_text(encoding="utf-8")
        py_mutants: List[Tuple[str, str, str, str]] = [
            ("P01_skip_harmonic_check", "if val != 0:", "if False:", "M01_non_harmonic"),
            ("P02_skip_top_degree", "if not has_top_degree:", "if False:", "M02_zero_leading_part"),
            ("P03_skip_dup_monom", "if key in monom_map:", "if False:", "M03_duplicate_monomial"),
            ("P04_skip_bezout_check", "if bezout_claimed != bezout_expected:", "if False:", "M05_wrong_bezout_bound"),
            ("P05_skip_schema_check", 'if data.get("schema") != "harmonic_krawczyk_cert_v1":', "if False:", "M06_wrong_schema"),
            ("P06_skip_m1_m2_claim", "if m1_cert != m1_claimed or m2_cert != m2_claimed:", "if False:", "M09_wrong_m1_m2_claim"),
            ("P07_skip_self_map", "if lhs >= rad:", "if False:", "M18_shifted_x0_breaks_self_map"),
            ("P08_skip_idx1_det_neg", "if det_iv.hi >= 0:", "if False:", "M13_flipped_idx2_to_idx1"),
            ("P09_skip_idx2_det_pos", "if det_iv.lo <= 0:", "if False:", "M12_flipped_idx1_to_idx2"),
            ("P10_skip_box_disjoint", "if dist_inf <= ri + radii[j]:", "if False:", "M19_overlapping_boxes"),
            ("P11_skip_ph_ledger", "if m2_cert - m1_cert != d_top:", "if False:", "M08_wrong_d_top"),
            ("P12_skip_exp_bound", "if a < 0 or b < 0 or c < 0 or tot == 0 or tot > degree:", "if False:", "M04_exponent_exceeds_degree"),
            ("P13_broken_grad_mult", "fx += coeff * a * xp[a - 1] * yp[b] * zp[c]", "fx += coeff * (a + 1) * xp[a - 1] * yp[b] * zp[c]", "__POSITIVE__"),
            ("P14_broken_interval_sub", "return QInterval(self.lo - other.hi, self.hi - other.lo)", "return QInterval(self.lo - other.lo, self.hi - other.hi)", "__POSITIVE__"),
            ("P15_allow_neg_den", "if den <= 0:", "if den == 0:", "M17_negative_den"),
        ]
        layer_b_killed = 0
        for mname, target, repl, disc in py_mutants:
            msrc = _single_replace(py_src, target, repl, mname)
            mfile = tmp_dir / f"{mname}.py"
            mfile.write_text(msrc, encoding="utf-8")
            mmod = _load_py_module(mfile, f"mut_{mname}")

            killed = False
            if disc == "__POSITIVE__":
                try:
                    mmod.verify_certificate_dict(base_cert)
                except Exception:
                    killed = True
            else:
                try:
                    mmod.verify_certificate_dict(tampered[disc])
                    # Tampered cert snuck through -> mutant changed semantics -> killed by discriminator!
                    killed = True
                except mmod.VerificationError:
                    killed = False
            if not killed:
                raise RuntimeError(f"Layer B SURVIVOR: {mname} was not killed by {disc}!")
            layer_b_killed += 1
        print(f"[LAYER B] Python verifier single-site code mutants killed: {layer_b_killed}/{len(py_mutants)}")

        # =====================================================================
        # Layer C: 12 non-equivalent single-site ISO C11 verifier code mutants
        # =====================================================================
        c_src = C_VERIFIER_PATH.read_text(encoding="utf-8")
        c_mutants: List[Tuple[str, str, str, str]] = [
            ("C01_skip_harmonic_check", "if (!bi_is_zero(&lap[i])) {", "if (false) {", "M01_non_harmonic"),
            ("C02_skip_top_degree", "if (ok && !has_top) {", "if (false) {", "M02_zero_leading_part"),
            ("C03_skip_dup_monom", "if (seen[idx]) {", "if (false) {", "M03_duplicate_monomial"),
            ("C04_skip_bezout_check", "if (cert->bezout_bound != bezout_exp) {", "if (false) {", "M05_wrong_bezout_bound"),
            ("C05_skip_schema_check", 'if (!cert->has_schema || strcmp(cert->schema, "harmonic_krawczyk_cert_v1") != 0) {', "if (false) {", "M06_wrong_schema"),
            ("C06_skip_m1_m2_claim", "if (m1_cert != cert->m1_claimed || m2_cert != cert->m2_claimed) {", "if (false) {", "M09_wrong_m1_m2_claim"),
            ("C07_skip_self_map", "self_map_ok = (bi_cmp(&lhs, &rhs) < 0);", "self_map_ok = true;", "M18_shifted_x0_breaks_self_map"),
            ("C08_skip_idx1_det_neg", "det_ok = (det_iv.hi.sign < 0);", "det_ok = true;", "M13_flipped_idx2_to_idx1"),
            ("C09_skip_idx2_det_pos", "det_ok = (det_iv.lo.sign > 0);", "det_ok = true;", "M12_flipped_idx1_to_idx2"),
            ("C10_skip_box_disjoint", "if (!separated) {", "if (false) {", "M19_overlapping_boxes"),
            ("C11_skip_ph_ledger", "if (m2_cert - m1_cert != cert->d_top) {", "if (false) {", "M08_wrong_d_top"),
            ("C12_broken_grad_mult", "bi_set_i64(&mult_bi, (int64_t)m->a);", "bi_set_i64(&mult_bi, (int64_t)(m->a + 1));", "__POSITIVE__"),
        ]
        layer_c_killed = 0
        for mname, target, repl, disc in c_mutants:
            msrc = _single_replace(c_src, target, repl, mname)
            mfile = tmp_dir / f"{mname}.c"
            mbin = tmp_dir / mname
            mfile.write_text(msrc, encoding="utf-8")
            proc = subprocess.run(["cc", "-std=c11", "-O2", str(mfile), "-o", str(mbin)], capture_output=True, text=True)
            if proc.returncode != 0:
                raise RuntimeError(f"C11 mutant {mname} failed to compile:\n{proc.stderr}")

            if disc == "__POSITIVE__":
                accepted = _run_c_verifier(mbin, base_path)
                if accepted:
                    raise RuntimeError(f"Layer C SURVIVOR: {mname} still accepted valid baseline!")
            else:
                accepted = _run_c_verifier(mbin, tampered_paths[disc])
                if not accepted:
                    raise RuntimeError(f"Layer C SURVIVOR: {mname} still rejected {disc}!")
            layer_c_killed += 1
        print(f"[LAYER C] C11 verifier single-site code mutants killed: {layer_c_killed}/{len(c_mutants)}")

    total_killed = layer_a_killed + layer_b_killed + layer_c_killed
    total_muts = len(tampered) + len(py_mutants) + len(c_mutants)
    print(
        f"MUTATION_SUITE_PASS killed={total_killed}/{total_muts} "
        f"(A={layer_a_killed}, B={layer_b_killed}, C={layer_c_killed}) elapsed={time.perf_counter() - t0:.2f}s"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
