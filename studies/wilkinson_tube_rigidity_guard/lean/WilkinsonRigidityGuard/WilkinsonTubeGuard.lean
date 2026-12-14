/-
  WilkinsonTubeGuard.lean
  Pure-Init Lean 4.36.0 formalization (`axioms ⊆ {propext}`) of:
    1. Exact Wilkinson-tube sign preservation (integer & exact-rational forms).
    2. Positive-homotopy determinant sign preservation.
    3. Exact Bareiss fraction-free Desnanot-Jacobi identity (3x3 over Int).
    4. Exact 2x2 and 3x3 symmetric Bareiss / Sylvester SPD, PSD, and indefiniteness criteria.
    5. Exact positive congruence scaling & 2x2 hyperbolic pivot inertia soundness.
    6. Rump shifted-Cholesky PSD soundness & certified Rayleigh negative-witness soundness.
    7. Exact finite-sum linear algebra & adjugate-rigidity kernel injectivity.
-/

import WilkinsonRigidityGuard.IntRing

namespace WilkinsonRigidityGuard

/-- Exact three-valued integer sign function (`-1`, `0`, `+1`). -/
def intSign (x : Int) : Int :=
  if x > 0 then 1 else if x < 0 then -1 else 0

theorem intSign_pos {x : Int} (h : x > 0) : intSign x = 1 := by
  unfold intSign
  simp [h]

theorem intSign_neg {x : Int} (h : x < 0) : intSign x = -1 := by
  unfold intSign
  have hnotpos : ¬ x > 0 := int_not_lt_of_le (Int.le_of_lt h)
  simp [hnotpos, h]

theorem intSign_zero : intSign 0 = 0 := rfl

theorem intSign_eq_zero_iff (x : Int) : intSign x = 0 ↔ x = 0 := by
  constructor
  · intro h
    match Int.lt_trichotomy x 0 with
    | Or.inl hlt =>
      rw [intSign_neg hlt] at h
      exact absurd h (by decide)
    | Or.inr (Or.inl heq) => exact heq
    | Or.inr (Or.inr hgt) =>
      rw [intSign_pos hgt] at h
      exact absurd h (by decide)
  · intro h
    subst h
    rfl

theorem intSign_neg_arg (x : Int) : intSign (-x) = -intSign x := by
  match Int.lt_trichotomy x 0 with
  | Or.inl hlt =>
    rw [intSign_neg hlt, intSign_pos (int_neg_pos_of_neg hlt)]
    rfl
  | Or.inr (Or.inl heq) =>
    subst heq; rfl
  | Or.inr (Or.inr hgt) =>
    rw [intSign_pos hgt, intSign_neg (int_neg_neg_of_pos hgt)]

/-- Universal Wilkinson-tube sign preservation over `Int`:
    if `|exact - approx| ≤ err` and `|approx| > err`, then `exact ≠ 0`
    and `intSign approx = intSign exact`. -/
theorem wilkinson_tube_sign_int
    (exact approx err : Int)
    (hlo : -err ≤ exact - approx)
    (hhi : exact - approx ≤ err)
    (hmargin : approx > err ∨ approx < -err) :
    exact ≠ 0 ∧ intSign approx = intSign exact := by
  have herr_nonneg : err ≥ 0 := int_nonneg_of_neg_le_self (Int.le_trans hlo hhi)
  rcases hmargin with hpos | hneg
  · have hex : exact > 0 := int_pos_of_sub_ge_neg_of_gt hlo hpos
    have hap : approx > 0 := Int.lt_of_le_of_lt herr_nonneg hpos
    exact ⟨int_ne_of_gt hex, by rw [intSign_pos hap, intSign_pos hex]⟩
  · have hex : exact < 0 := int_neg_of_sub_le_of_lt_neg hhi hneg
    have hneg_le : -err ≤ 0 := int_neg_le_neg herr_nonneg
    have hap : approx < 0 := Int.lt_of_lt_of_le hneg hneg_le
    exact ⟨int_ne_of_lt hex, by rw [intSign_neg hap, intSign_neg hex]⟩

/-- Universal Wilkinson-tube sign preservation for exact rationals (including all
    finite IEEE-754 binary64 dyadic rationals `apN / apD` with `apD > 0`):
    if `|exN/exD - apN/apD| ≤ ebN/ebD` (in cleared denominators) and
    `|apN/apD| > ebN/ebD`, then `exN ≠ 0` and `intSign exN = intSign apN`. -/
theorem wilkinson_tube_sign_rat
    (exN exD apN apD ebN ebD : Int)
    (hexD : exD > 0) (hapD : apD > 0) (hebD : ebD > 0)
    (hlo : -ebN * exD * apD ≤ (exN * apD - apN * exD) * ebD)
    (hhi : (exN * apD - apN * exD) * ebD ≤ ebN * exD * apD)
    (hmargin : apN * ebD > ebN * apD ∨ apN * ebD < -ebN * apD) :
    exN ≠ 0 ∧ intSign apN = intSign exN := by
  have hden_pos : apD * ebD > 0 := Int.mul_pos hapD hebD
  have hden2 : exD * apD > 0 := Int.mul_pos hexD hapD
  have hbound_le : -ebN * exD * apD ≤ ebN * exD * apD := Int.le_trans hlo hhi
  have hneg_rew : -ebN * exD * apD = -(ebN * exD * apD) := by
    simp only [Int.neg_mul]
  rw [hneg_rew] at hbound_le
  have h0 : ebN * exD * apD ≥ 0 := int_nonneg_of_neg_le_self hbound_le
  have hebN : ebN ≥ 0 := by
    match int_lt_or_ge ebN 0 with
    | Or.inr hge => exact hge
    | Or.inl hblt =>
      have hnegp : ebN * (exD * apD) < 0 := Int.mul_neg_of_neg_of_pos hblt hden2
      rw [← Int.mul_assoc] at hnegp
      exact absurd h0 (int_not_le_of_lt hnegp)
  have hdiff : (exN * apD - apN * exD) * ebD = exN * (apD * ebD) - (apN * ebD) * exD := by
    rw [Int.sub_mul, Int.mul_assoc exN apD ebD, Int.mul_right_comm apN exD ebD]
  rcases hmargin with hpos | hneg
  · have h1 : (apN * ebD) * exD > (ebN * apD) * exD := Int.mul_lt_mul_of_pos_right hpos hexD
    have hlo' : -((ebN * apD) * exD) ≤ exN * (apD * ebD) - (apN * ebD) * exD := by
      have hb : -ebN * exD * apD = -((ebN * apD) * exD) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_right_comm ebN exD apD]
      rw [← hb, ← hdiff]
      exact hlo
    have hprod_pos : exN * (apD * ebD) > 0 := int_pos_of_sub_ge_neg_of_gt hlo' h1
    have hex_pos : exN > 0 := by
      match int_lt_or_ge 0 exN with
      | Or.inl hlt => exact hlt
      | Or.inr hxle =>
        have hnp : exN * (apD * ebD) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hxle (Int.le_of_lt hden_pos)
        exact absurd hnp (int_not_le_of_lt hprod_pos)
    have hrhs : ebN * apD ≥ 0 := Int.mul_nonneg hebN (Int.le_of_lt hapD)
    have hap_eb : apN * ebD > 0 := Int.lt_of_le_of_lt hrhs hpos
    have hap_pos : apN > 0 := by
      match int_lt_or_ge 0 apN with
      | Or.inl hlt => exact hlt
      | Or.inr hale =>
        have hnp : apN * ebD ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hale (Int.le_of_lt hebD)
        exact absurd hnp (int_not_le_of_lt hap_eb)
    exact ⟨int_ne_of_gt hex_pos, by rw [intSign_pos hap_pos, intSign_pos hex_pos]⟩
  · have h1 : (apN * ebD) * exD < -((ebN * apD) * exD) := by
      have h1' : (apN * ebD) * exD < (-ebN * apD) * exD := Int.mul_lt_mul_of_pos_right hneg hexD
      have hnb : (-ebN * apD) * exD = -((ebN * apD) * exD) := by
        simp only [Int.neg_mul, Int.mul_assoc]
      rw [← hnb]
      exact h1'
    have hhi' : exN * (apD * ebD) - (apN * ebD) * exD ≤ (ebN * apD) * exD := by
      have hb : ebN * exD * apD = (ebN * apD) * exD := Int.mul_right_comm ebN exD apD
      rw [← hb, ← hdiff]
      exact hhi
    have hprod_neg : exN * (apD * ebD) < 0 := int_neg_of_sub_le_of_lt_neg hhi' h1
    have hex_neg : exN < 0 := by
      match int_lt_or_ge exN 0 with
      | Or.inl hlt => exact hlt
      | Or.inr hxge =>
        have hnn : exN * (apD * ebD) ≥ 0 := Int.mul_nonneg hxge (Int.le_of_lt hden_pos)
        exact absurd hnn (int_not_le_of_lt hprod_neg)
    have hrhs : -ebN * apD ≤ 0 := by
      rw [Int.neg_mul]
      exact int_neg_le_neg (Int.mul_nonneg hebN (Int.le_of_lt hapD))
    have hap_eb : apN * ebD < 0 := Int.lt_of_lt_of_le hneg hrhs
    have hap_neg : apN < 0 := by
      match int_lt_or_ge apN 0 with
      | Or.inl hlt => exact hlt
      | Or.inr hage =>
        have hnn : apN * ebD ≥ 0 := Int.mul_nonneg hage (Int.le_of_lt hebD)
        exact absurd hnn (int_not_le_of_lt hap_eb)
    exact ⟨int_ne_of_lt hex_neg, by rw [intSign_neg hap_neg, intSign_neg hex_neg]⟩

/-- Positive-homotopy determinant sign preservation:
    if `d1 * d2 > 0` (matching non-zero sign, as guaranteed when `||U^{-1}L^{-1}(PA - LU)|| < 1`),
    then `d1 ≠ 0` and `intSign d1 = intSign d2`. -/
theorem positive_homotopy_det_sign (d1 d2 : Int) (h : d1 * d2 > 0) :
    d1 ≠ 0 ∧ intSign d1 = intSign d2 := by
  match Int.lt_trichotomy d1 0 with
  | Or.inr (Or.inr h1p) =>
    have h2p : d2 > 0 := by
      match int_lt_or_ge 0 d2 with
      | Or.inl h2 => exact h2
      | Or.inr hle =>
        have hnp : d1 * d2 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt h1p) hle
        exact absurd hnp (int_not_le_of_lt h)
    exact ⟨int_ne_of_gt h1p, by rw [intSign_pos h1p, intSign_pos h2p]⟩
  | Or.inr (Or.inl h1z) =>
    subst h1z
    rw [Int.zero_mul] at h
    exact absurd h (Int.lt_irrefl 0)
  | Or.inl h1n =>
    have h2n : d2 < 0 := by
      match int_lt_or_ge d2 0 with
      | Or.inl h2 => exact h2
      | Or.inr hge =>
        have hnp : d1 * d2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt h1n) hge
        exact absurd hnp (int_not_le_of_lt h)
    exact ⟨int_ne_of_lt h1n, by rw [intSign_neg h1n, intSign_neg h2n]⟩

/-- Positive congruence scaling preserves quadratic-form sign (soundness of positive GCD
    reduction and positive-pivot congruence scaling in exact Sylvester inertia). -/
theorem congruence_scaling_preserves_sign (k q : Int) (hk : k > 0) :
    intSign (k * q) = intSign q := by
  match Int.lt_trichotomy q 0 with
  | Or.inr (Or.inr hq) =>
    rw [intSign_pos (Int.mul_pos hk hq), intSign_pos hq]
  | Or.inr (Or.inl hqz) =>
    subst hqz; rw [Int.mul_zero]
  | Or.inl hqn =>
    rw [intSign_neg (Int.mul_neg_of_pos_of_neg hk hqn), intSign_neg hqn]

/-- Rump shifted-Cholesky PSD soundness:
    if `q - α * normSq > 0` with `α ≥ 0` and `normSq ≥ 0`, then `q > 0`. -/
theorem rump_shifted_psd_sound (q alpha normSq : Int)
    (halpha : alpha ≥ 0) (hnorm : normSq ≥ 0) (hshift : q - alpha * normSq > 0) :
    q > 0 :=
  int_pos_of_sub_pos (Int.mul_nonneg halpha hnorm) hshift

/-- Certified Rayleigh negative-witness soundness:
    if `|qExact - qApprox| ≤ err` and `qApprox < -err`, then `qExact < 0`. -/
theorem rayleigh_negative_witness_sound (qExact qApprox err : Int)
    (hhi : qExact - qApprox ≤ err) (hwit : qApprox < -err) :
    qExact < 0 :=
  int_neg_of_sub_le_of_lt_neg hhi hwit

/-! ### Exact 2x2 and 3x3 Bareiss Determinants & Sylvester PSD/SPD Criteria -/

/-- Exact 2x2 integer determinant. -/
def det2 (a b c d : Int) : Int := a * d - b * c

/-- Exact 3x3 integer determinant. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21)
  - a01 * (a10 * a22 - a12 * a20)
  + a02 * (a10 * a21 - a11 * a20)

/-- Exact Desnanot-Jacobi / Bareiss fraction-free elimination identity for 3x3 matrices:
    the 2x2 determinant of first-step Bareiss minors equals `a00 * det3 A`,
    proving exact divisibility by `prev_piv = a00` over `Int` with zero remainder. -/
theorem bareiss_3x3_exact_identity
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    det2 (det2 a00 a01 a10 a11) (det2 a00 a02 a10 a12)
         (det2 a00 a01 a20 a21) (det2 a00 a02 a20 a22)
    = a00 * det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => a00 | 1 => a01 | 2 => a02
    | 3 => a10 | 4 => a11 | 5 => a12
    | 6 => a20 | 7 => a21 | _ => a22
  let v0 := PExpr.var 0; let v1 := PExpr.var 1; let v2 := PExpr.var 2
  let v3 := PExpr.var 3; let v4 := PExpr.var 4; let v5 := PExpr.var 5
  let v6 := PExpr.var 6; let v7 := PExpr.var 7; let v8 := PExpr.var 8
  let lhs : PExpr :=
    (v0 * v4 - v1 * v3) * (v0 * v8 - v2 * v6)
    - (v0 * v5 - v2 * v3) * (v0 * v7 - v1 * v6)
  let rhs : PExpr :=
    v0 * (v0 * (v4 * v8 - v5 * v7) - v1 * (v3 * v8 - v5 * v6) + v2 * (v3 * v7 - v4 * v6))
  exact evalExpr_eq_of_normExpr_eq env lhs rhs rfl

/-- Exact symmetric 2x2 quadratic form `[x, y] * [[a, b], [b, c]] * [x, y]^T`. -/
def quad2 (a b c x y : Int) : Int :=
  a * x * x + 2 * b * x * y + c * y * y

/-- Exact completed-square identity for symmetric 2x2 forms over `Int`. -/
theorem quad2_complete_square (a b c x y : Int) :
    a * quad2 a b c x y =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => a | 1 => b | 2 => c | 3 => x | _ => y
  let va := PExpr.var 0; let vb := PExpr.var 1; let vc := PExpr.var 2
  let vx := PExpr.var 3; let vy := PExpr.var 4
  let lhs : PExpr := va * (va * vx * vx + 2 * vb * vx * vy + vc * vy * vy)
  let rhs : PExpr := (va * vx + vb * vy) * (va * vx + vb * vy) + (va * vc - vb * vb) * (vy * vy)
  exact evalExpr_eq_of_normExpr_eq env lhs rhs rfl

private theorem sq_nonneg (t : Int) : t * t ≥ 0 := by
  match int_lt_or_ge t 0 with
  | Or.inr hge => exact Int.mul_nonneg hge hge
  | Or.inl hlt =>
    have hpos : -t ≥ 0 := Int.le_of_lt (int_neg_pos_of_neg hlt)
    have hsq : (-t) * (-t) ≥ 0 := Int.mul_nonneg hpos hpos
    have heq : (-t) * (-t) = t * t := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hsq

private theorem sq_pos_of_ne_zero {t : Int} (ht : t ≠ 0) : t * t > 0 := by
  match Int.lt_trichotomy t 0 with
  | Or.inr (Or.inr hgt) => exact Int.mul_pos hgt hgt
  | Or.inr (Or.inl heq) => exact absurd heq ht
  | Or.inl hlt =>
    have hpos : -t > 0 := int_neg_pos_of_neg hlt
    have hsq : (-t) * (-t) > 0 := Int.mul_pos hpos hpos
    have heq : (-t) * (-t) = t * t := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hsq

/-- Exact 2x2 Bareiss/Sylvester PSD criterion over `Int`. -/
theorem sym2_psd_of_bareiss_nonneg (a b c x y : Int)
    (ha : a > 0) (hd : a * c - b * b ≥ 0) :
    quad2 a b c x y ≥ 0 := by
  have hsq := quad2_complete_square a b c x y
  have h1 : (a * x + b * y) * (a * x + b * y) ≥ 0 := sq_nonneg _
  have h2 : (a * c - b * b) * (y * y) ≥ 0 := Int.mul_nonneg hd (sq_nonneg y)
  have hprod : a * quad2 a b c x y ≥ 0 := by
    rw [hsq]; exact int_add_nonneg h1 h2
  match int_lt_or_ge (quad2 a b c x y) 0 with
  | Or.inr hge => exact hge
  | Or.inl hqneg =>
    have hneg : a * quad2 a b c x y < 0 := Int.mul_neg_of_pos_of_neg ha hqneg
    exact absurd hprod (int_not_le_of_lt hneg)

/-- Exact 2x2 Bareiss/Sylvester SPD criterion over `Int`. -/
theorem sym2_spd_of_bareiss_pos (a b c x y : Int)
    (ha : a > 0) (hd : a * c - b * b > 0) (hnz : x ≠ 0 ∨ y ≠ 0) :
    quad2 a b c x y > 0 := by
  have hsq := quad2_complete_square a b c x y
  have h1 : (a * x + b * y) * (a * x + b * y) ≥ 0 := sq_nonneg _
  have h2 : (a * c - b * b) * (y * y) ≥ 0 := Int.mul_nonneg (Int.le_of_lt hd) (sq_nonneg y)
  have hprod : a * quad2 a b c x y > 0 := by
    rw [hsq]
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by rcases hnz with h | h; exact h; exact absurd rfl h
      have hax : a * x ≠ 0 := by
        intro hzero
        rcases Int.mul_eq_zero.mp hzero with h0 | h0
        · exact int_ne_of_gt ha h0
        · exact hx h0
      have hpos : (a * x + b * 0) * (a * x + b * 0) > 0 := by
        simp only [Int.mul_zero, Int.add_zero]
        exact sq_pos_of_ne_zero hax
      exact int_add_pos_of_pos_of_nonneg hpos h2
    · have hy2 : y * y > 0 := sq_pos_of_ne_zero hy
      have hpos : (a * c - b * b) * (y * y) > 0 := Int.mul_pos hd hy2
      exact int_add_pos_of_nonneg_of_pos h1 hpos
  match int_lt_or_ge 0 (quad2 a b c x y) with
  | Or.inl hgt => exact hgt
  | Or.inr hqle =>
    have hnp : a * quad2 a b c x y ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) hqle
    exact absurd hnp (int_not_le_of_lt hprod)

/-- Exact 2x2 negative-determinant indefiniteness witness (`x = -b, y = a`). -/
theorem sym2_indef_of_det_neg (a b c : Int) (ha : a > 0) (hd : a * c - b * b < 0) :
    quad2 a b c (-b) a < 0 := by
  have hsq := quad2_complete_square a b c (-b) a
  have hzero : a * (-b) + b * a = 0 := by
    rw [Int.mul_neg, Int.mul_comm b a, Int.add_left_neg]
  have ha2 : a * a > 0 := Int.mul_pos ha ha
  have hrhs : (a * c - b * b) * (a * a) < 0 := Int.mul_neg_of_neg_of_pos hd ha2
  have hprod : a * quad2 a b c (-b) a < 0 := by
    rw [hzero] at hsq
    simp only [Int.zero_mul, Int.zero_add] at hsq
    rw [hsq]
    exact hrhs
  match int_lt_or_ge (quad2 a b c (-b) a) 0 with
  | Or.inl hlt => exact hlt
  | Or.inr hqge =>
    have hnn : a * quad2 a b c (-b) a ≥ 0 := Int.mul_nonneg (Int.le_of_lt ha) hqge
    exact absurd hnn (int_not_le_of_lt hprod)

/-- Exact 2x2 hyperbolic pivot block `[[0, b], [b, 0]]` with `b ≠ 0` is strictly indefinite
    (attains both strictly positive and strictly negative values, inertia `(1, 1, 0)`). -/
theorem hyperbolic_2x2_indefinite (b : Int) (hb : b ≠ 0) :
    quad2 0 b 0 1 b > 0 ∧ quad2 0 b 0 1 (-b) < 0 := by
  have hb2 : b * b > 0 := sq_pos_of_ne_zero hb
  have htwo : (2 : Int) > 0 := by decide
  unfold quad2
  constructor
  · have h : 0 * 1 * 1 + 2 * b * 1 * b + 0 * b * b = 2 * (b * b) := by
      simp only [Int.zero_mul, Int.zero_add, Int.add_zero, Int.mul_one, Int.mul_assoc]
    rw [h]
    exact Int.mul_pos htwo hb2
  · have h : 0 * 1 * 1 + 2 * b * 1 * (-b) + 0 * (-b) * (-b) = -(2 * (b * b)) := by
      simp only [Int.zero_mul, Int.zero_add, Int.add_zero, Int.mul_one, Int.mul_neg, Int.mul_assoc, Int.neg_zero]
    rw [h]
    exact int_neg_neg_of_pos (Int.mul_pos htwo hb2)

/-- Exact symmetric 3x3 quadratic form `[x, y, z] * [[a,b,d],[b,c,e],[d,e,f]] * [x,y,z]^T`. -/
def quad3 (a b c d e f x y z : Int) : Int :=
  a * x * x + c * y * y + f * z * z + 2 * b * x * y + 2 * d * x * z + 2 * e * y * z

/-- Exact symmetric 3x3 determinant `det3([[a,b,d],[b,c,e],[d,e,f]])`. -/
def symDet3 (a b c d e f : Int) : Int :=
  det3 a b d b c e d e f

/-- Exact completed-square identity for symmetric 3x3 forms over `Int` using Bareiss minors
    `m1 = a`, `m2 = a*c - b*b`, `m3 = symDet3 a b c d e f`. -/
theorem quad3_complete_square (a b c d e f x y z : Int) :
    a * (a * c - b * b) * quad3 a b c d e f x y z =
      (a * c - b * b) * ((a * x + b * y + d * z) * (a * x + b * y + d * z))
      + (((a * c - b * b) * y + (a * e - b * d) * z) *
         ((a * c - b * b) * y + (a * e - b * d) * z))
      + a * symDet3 a b c d e f * (z * z) := by
  let env : Nat → Int := fun i =>
    match i with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
    | 6 => x | 7 => y | _ => z
  let va := PExpr.var 0; let vb := PExpr.var 1; let vc := PExpr.var 2
  let vd := PExpr.var 3; let ve := PExpr.var 4; let vf := PExpr.var 5
  let vx := PExpr.var 6; let vy := PExpr.var 7; let vz := PExpr.var 8
  let m2 := va * vc - vb * vb
  let sd3 := va * (vc * vf - ve * ve) - vb * (vb * vf - ve * vd) + vd * (vb * ve - vc * vd)
  let lhs : PExpr :=
    va * m2 * (va * vx * vx + vc * vy * vy + vf * vz * vz
               + 2 * vb * vx * vy + 2 * vd * vx * vz + 2 * ve * vy * vz)
  let t1 := va * vx + vb * vy + vd * vz
  let t2 := m2 * vy + (va * ve - vb * vd) * vz
  let rhs : PExpr := m2 * (t1 * t1) + (t2 * t2) + va * sd3 * (vz * vz)
  exact evalExpr_eq_of_normExpr_eq env lhs rhs rfl

/-- Exact 3x3 Bareiss/Sylvester PSD criterion over `Int`. -/
theorem sym3_psd_of_bareiss_nonneg (a b c d e f x y z : Int)
    (ha : a > 0) (hm2 : a * c - b * b > 0) (hm3 : symDet3 a b c d e f ≥ 0) :
    quad3 a b c d e f x y z ≥ 0 := by
  have hsq := quad3_complete_square a b c d e f x y z
  have h1 : (a * c - b * b) * ((a * x + b * y + d * z) * (a * x + b * y + d * z)) ≥ 0 :=
    Int.mul_nonneg (Int.le_of_lt hm2) (sq_nonneg _)
  have h2 : (((a * c - b * b) * y + (a * e - b * d) * z) *
             ((a * c - b * b) * y + (a * e - b * d) * z)) ≥ 0 := sq_nonneg _
  have h3 : a * symDet3 a b c d e f * (z * z) ≥ 0 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt ha) hm3) (sq_nonneg z)
  have hlead : a * (a * c - b * b) > 0 := Int.mul_pos ha hm2
  have hprod : a * (a * c - b * b) * quad3 a b c d e f x y z ≥ 0 := by
    rw [hsq]; exact int_add_nonneg (int_add_nonneg h1 h2) h3
  match int_lt_or_ge (quad3 a b c d e f x y z) 0 with
  | Or.inr hge => exact hge
  | Or.inl hqneg =>
    have hneg : a * (a * c - b * b) * quad3 a b c d e f x y z < 0 :=
      Int.mul_neg_of_pos_of_neg hlead hqneg
    exact absurd hprod (int_not_le_of_lt hneg)

/-- Exact 3x3 Bareiss/Sylvester SPD criterion over `Int`. -/
theorem sym3_spd_of_bareiss_pos (a b c d e f x y z : Int)
    (ha : a > 0) (hm2 : a * c - b * b > 0) (hm3 : symDet3 a b c d e f > 0)
    (hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    quad3 a b c d e f x y z > 0 := by
  have hsq := quad3_complete_square a b c d e f x y z
  have h1 : (a * c - b * b) * ((a * x + b * y + d * z) * (a * x + b * y + d * z)) ≥ 0 :=
    Int.mul_nonneg (Int.le_of_lt hm2) (sq_nonneg _)
  have h2 : (((a * c - b * b) * y + (a * e - b * d) * z) *
             ((a * c - b * b) * y + (a * e - b * d) * z)) ≥ 0 := sq_nonneg _
  have h3 : a * symDet3 a b c d e f * (z * z) ≥ 0 :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt ha) (Int.le_of_lt hm3)) (sq_nonneg z)
  have hlead : a * (a * c - b * b) > 0 := Int.mul_pos ha hm2
  have hprod : a * (a * c - b * b) * quad3 a b c d e f x y z > 0 := by
    rw [hsq]
    by_cases hz : z = 0
    · subst hz
      by_cases hy : y = 0
      · subst hy
        have hx : x ≠ 0 := by
          rcases hnz with h | h | h
          · exact h
          · exact absurd rfl h
          · exact absurd rfl h
        have hax : a * x ≠ 0 := by
          intro hzero
          rcases Int.mul_eq_zero.mp hzero with h0 | h0
          · exact int_ne_of_gt ha h0
          · exact hx h0
        have hpos : (a * c - b * b) *
            ((a * x + b * 0 + d * 0) * (a * x + b * 0 + d * 0)) > 0 := by
          simp only [Int.mul_zero, Int.add_zero]
          exact Int.mul_pos hm2 (sq_pos_of_ne_zero hax)
        exact int_add_pos_of_pos_of_nonneg (int_add_pos_of_pos_of_nonneg hpos h2) h3
      · have hm2y : (a * c - b * b) * y ≠ 0 := by
          intro hzero
          rcases Int.mul_eq_zero.mp hzero with h0 | h0
          · exact int_ne_of_gt hm2 h0
          · exact hy h0
        have hpos : ((a * c - b * b) * y + (a * e - b * d) * 0) *
                    ((a * c - b * b) * y + (a * e - b * d) * 0) > 0 := by
          simp only [Int.mul_zero, Int.add_zero]
          exact sq_pos_of_ne_zero hm2y
        exact int_add_pos_of_pos_of_nonneg (int_add_pos_of_nonneg_of_pos h1 hpos) h3
    · have hz2 : z * z > 0 := sq_pos_of_ne_zero hz
      have hpos : a * symDet3 a b c d e f * (z * z) > 0 :=
        Int.mul_pos (Int.mul_pos ha hm3) hz2
      exact int_add_pos_of_nonneg_of_pos (int_add_nonneg h1 h2) hpos
  match int_lt_or_ge 0 (quad3 a b c d e f x y z) with
  | Or.inl hgt => exact hgt
  | Or.inr hqle =>
    have hnp : a * (a * c - b * b) * quad3 a b c d e f x y z ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hlead) hqle
    exact absurd hnp (int_not_le_of_lt hprod)

/-- Exact 3x3 negative-determinant indefiniteness witness over `Int`. -/
theorem sym3_indef_of_det3_neg (a b c d e f : Int)
    (ha : a > 0) (hm2 : a * c - b * b > 0) (hm3 : symDet3 a b c d e f < 0) :
    let m2 := a * c - b * b
    let x := b * (a * e - b * d) - d * m2
    let y := -a * (a * e - b * d)
    let z := a * m2
    quad3 a b c d e f x y z < 0 := by
  intro m2 x y z
  have hsq := quad3_complete_square a b c d e f x y z
  have hz1 : a * x + b * y + d * z = 0 := by
    let env : Nat → Int := fun i =>
      match i with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
    let va := PExpr.var 0; let vb := PExpr.var 1; let vc := PExpr.var 2
    let vd := PExpr.var 3; let ve := PExpr.var 4
    let lhs : PExpr :=
      va * (vb * (va * ve - vb * vd) - vd * (va * vc - vb * vb))
      + vb * ((-va) * (va * ve - vb * vd))
      + vd * (va * (va * vc - vb * vb))
    exact evalExpr_eq_of_normExpr_eq env lhs 0 rfl
  have hz2 : (a * c - b * b) * y + (a * e - b * d) * z = 0 := by
    let env : Nat → Int := fun i =>
      match i with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
    let va := PExpr.var 0; let vb := PExpr.var 1; let vc := PExpr.var 2
    let vd := PExpr.var 3; let ve := PExpr.var 4
    let lhs : PExpr :=
      (va * vc - vb * vb) * ((-va) * (va * ve - vb * vd))
      + (va * ve - vb * vd) * (va * (va * vc - vb * vb))
    exact evalExpr_eq_of_normExpr_eq env lhs 0 rfl
  have hlead : a * (a * c - b * b) > 0 := Int.mul_pos ha hm2
  have hz_pos : z > 0 := Int.mul_pos ha hm2
  have hz2_pos : z * z > 0 := Int.mul_pos hz_pos hz_pos
  have hneg_term : a * symDet3 a b c d e f * (z * z) < 0 :=
    Int.mul_neg_of_neg_of_pos (Int.mul_neg_of_pos_of_neg ha hm3) hz2_pos
  have hprod : a * (a * c - b * b) * quad3 a b c d e f x y z < 0 := by
    rw [hz1, hz2] at hsq
    simp only [Int.mul_zero, Int.zero_add] at hsq
    rw [hsq]
    exact hneg_term
  match int_lt_or_ge (quad3 a b c d e f x y z) 0 with
  | Or.inl hlt => exact hlt
  | Or.inr hqge =>
    have hnn : a * (a * c - b * b) * quad3 a b c d e f x y z ≥ 0 :=
      Int.mul_nonneg (Int.le_of_lt hlead) hqge
    exact absurd hnn (int_not_le_of_lt hprod)

/-! ### Pure-Init Finite Sums, Matrix-Vector Products & Exact Adjugate Rigidity -/

/-- Exact integer sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ)

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, h ⟨0, Nat.zero_lt_succ n⟩]
    rw [ih (fun i => h i.succ)]

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.succ) (fun i => g i.succ)]
    exact int_add_four_swap (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩)
      (finSum n (fun i => f i.succ)) (finSum n (fun i => g i.succ))

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.succ), Int.mul_add]

theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.succ), Int.add_mul]

theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.succ j)]
    rw [← finSum_add]

theorem finSum_six (f : Fin 6 → Int) :
    finSum 6 f = f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ +
      (f ⟨3, by decide⟩ + (f ⟨4, by decide⟩ + f ⟨5, by decide⟩)))) := by
  simp only [finSum, Int.add_zero]
  rfl

theorem finSum_delta {n : Nat} (k : Fin n) (v : Fin n → Int) :
    finSum n (fun j => (if k = j then (1 : Int) else 0) * v j) = v k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [finSum]
      have h0eq : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
      rw [h0eq]
      simp only [↓reduceIte, Int.one_mul]
      have hrest : finSum n (fun i : Fin n =>
          (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i.succ then (1 : Int) else 0) * v i.succ) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero n
        · intro i
          have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
          simp only [hne, ↓reduceIte, Int.zero_mul]
      rw [hrest, Int.add_zero]
    | succ k' =>
      simp only [finSum]
      have hfst : (if k'.succ = (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) then (1 : Int) else 0) *
                  v ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
        have hne : k'.succ ≠ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) := Fin.succ_ne_zero k'
        simp only [hne, ↓reduceIte, Int.zero_mul]
      rw [hfst, Int.zero_add]
      have htail :
          finSum n (fun i : Fin n => (if k'.succ = i.succ then (1 : Int) else 0) * v i.succ) =
          finSum n (fun i : Fin n => (if k' = i then (1 : Int) else 0) * v i.succ) := by
        apply finSum_congr
        intro i
        by_cases heq : k' = i
        · subst heq; simp
        · have hne : k'.succ ≠ i.succ := fun h => heq (Fin.succ_inj.mp h)
          simp [heq, hne]
      rw [htail]
      exact ih k' (fun i => v i.succ)

/-- Exact matrix-vector product `A * v`. -/
def matVec {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int) : Fin m → Int :=
  fun i => finSum n (fun j => A i j * v j)

/-- Exact matrix-matrix product `B * A`. -/
def matMul {m k n : Nat} (B : Fin m → Fin k → Int) (A : Fin k → Fin n → Int) :
    Fin m → Fin n → Int :=
  fun i j => finSum k (fun r => B i r * A r j)

/-- Pointwise associativity of matrix-vector multiplication `((B * A) * v) i = (B * (A * v)) i`.
    Stated pointwise so the proof requires zero `funext` / `Quot.sound` axioms. -/
theorem matVec_matMul {m k n : Nat}
    (B : Fin m → Fin k → Int) (A : Fin k → Fin n → Int) (v : Fin n → Int) (i : Fin m) :
    matVec (matMul B A) v i = matVec B (matVec A v) i := by
  unfold matVec matMul
  have h1 : finSum n (fun j => finSum k (fun r => B i r * A r j) * v j) =
            finSum n (fun j => finSum k (fun r => B i r * (A r j * v j))) := by
    apply finSum_congr
    intro j
    rw [← finSum_mul_right]
    apply finSum_congr
    intro r
    exact Int.mul_assoc (B i r) (A r j) (v j)
  rw [h1, finSum_comm]
  apply finSum_congr
  intro r
  exact finSum_mul_left n (B i r) (fun j => A r j * v j)

/-- Exact integer adjugate rigidity certificate:
    if `B * A = d * I_n` with `d ≠ 0`, then `A` is strictly injective (`ker A = {0}`),
    proving exact infinitesimal rigidity without any floating-point arithmetic. -/
theorem kernel_trivial_of_adjugate {n : Nat}
    (A B : Fin n → Fin n → Int) (d : Int) (hd : d ≠ 0)
    (hBA : ∀ i j : Fin n, matMul B A i j = if i = j then d else 0) :
    ∀ v : Fin n → Int, (∀ i, matVec A v i = 0) → (∀ j, v j = 0) := by
  intro v hv j
  have h0 : matVec B (matVec A v) j = 0 := by
    change finSum n (fun r => B j r * matVec A v r) = 0
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero n
    · intro r; simp [hv r]
  have h1 : matVec (matMul B A) v j = 0 := by
    rw [matVec_matMul]; exact h0
  have h2 : matVec (matMul B A) v j = d * v j := by
    unfold matVec
    have hrw : finSum n (fun c => matMul B A j c * v c) =
               finSum n (fun c => d * ((if j = c then (1 : Int) else 0) * v c)) := by
      apply finSum_congr
      intro c
      rw [hBA j c]
      by_cases hEq : j = c
      · simp [hEq]
      · simp [hEq]
    rw [hrw, finSum_mul_left, finSum_delta]
  have hdv : d * v j = 0 := h2.symm.trans h1
  rcases Int.mul_eq_zero.mp hdv with hdz | hvz
  · exact absurd hdz hd
  · exact hvz

end WilkinsonRigidityGuard
