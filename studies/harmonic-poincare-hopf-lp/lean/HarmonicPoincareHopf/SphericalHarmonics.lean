/-
  SphericalHarmonics.lean
  Exact 3D solid spherical harmonic dimension (`dim H_k = 2k + 1`),
  C1 lower-degree parameter count (`∑_{k=1}^{d-1} (2k + 1) = d^2 - 1`, giving 35 for d = 6),
  3×3 traceless symmetric Hessian characteristic polynomial & `c1 ≤ 0`,
  abstract ordered-field Morse index ↔ determinant sign theorem (applicable to `ℝ` and `ℚ`),
  and determinant sign preservation under bounded interval perturbation.

  Pure Lean 4 `Init`, zero Mathlib, zero axioms (`AXIOMS = []`).
-/

import HarmonicPoincareHopf.ExactArith

namespace HarmonicPoincareHopf

/-! ## Section 1: 3D Solid Spherical Harmonic Dimension & `C1` Parameter Count -/

/-- Dimension of homogeneous polynomials of degree `k` in 3 variables: `C(k + 2, 2)`. -/
def poly3HomogDim : Nat → Nat
  | 0 => 1
  | Nat.succ k => poly3HomogDim k + (k + 2)

/-- Exact closed form `2 * poly3HomogDim k = (k + 2) * (k + 1)`. -/
theorem two_mul_poly3HomogDim (k : Nat) : 2 * poly3HomogDim k = (k + 2) * (k + 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold poly3HomogDim
    rw [Nat.left_distrib, ih]
    have hL : (m + 2) * (m + 1) + 2 * (m + 2) = (m + 2) * (m + 3) := by
      rw [Nat.mul_comm 2 (m + 2), ← Nat.left_distrib]
    rw [hL, Nat.mul_comm (m + 2) (m + 3)]

/-- Dimension of the degree-`k` solid spherical harmonic subspace `H_k(ℝ³) = ker(Δ : P_k → P_{k-2})`. -/
def harmonicDim (k : Nat) : Nat := 2 * k + 1

/-- Exact surjectivity-rank dimension identity for `k ≥ 2`:
    `dim P_k(ℝ³) = dim P_{k-2}(ℝ³) + dim H_k(ℝ³)`. -/
theorem harmonic_dim_eq_laplacian_kernel (k : Nat) :
    poly3HomogDim (k + 2) = poly3HomogDim k + harmonicDim (k + 2) := by
  change (poly3HomogDim k + (k + 2)) + (k + 3) = poly3HomogDim k + (2 * (k + 2) + 1)
  have h1 : (poly3HomogDim k + (k + 2)) + (k + 3) = poly3HomogDim k + ((k + 2) + (k + 3)) :=
    Nat.add_assoc _ _ _
  have h2 : (k + 2) + (k + 3) = 2 * (k + 2) + 1 := by
    rw [Nat.succ_mul, Nat.one_mul, Nat.add_assoc (k + 2) (k + 2) 1]
  rw [h1, h2]

/-- Total dimension of lower-degree (`1 ≤ k ≤ d - 1`) solid spherical harmonics
    controlling `∇h_p` for fixed leading form `H_d`: `∑_{k=1}^{d-1} (2k + 1)`. -/
def lowerHarmonicParams : Nat → Nat
  | 0 => 0
  | 1 => 0
  | Nat.succ (Nat.succ m) => lowerHarmonicParams (Nat.succ m) + harmonicDim (Nat.succ m)

/-- Exact closed form: for every `d ≥ 1`, `lowerHarmonicParams d + 1 = d * d` (i.e., `d^2 - 1`). -/
theorem lowerHarmonicParams_add_one (d : Nat) (hd : 1 ≤ d) :
    lowerHarmonicParams d + 1 = d * d := by
  cases d with
  | zero => exact False.elim (Nat.not_lt_zero 0 hd)
  | succ m =>
    induction m with
    | zero => rfl
    | succ k ih =>
      unfold lowerHarmonicParams harmonicDim
      have hstep : (lowerHarmonicParams (Nat.succ k) + (2 * Nat.succ k + 1)) + 1 =
                   (lowerHarmonicParams (Nat.succ k) + 1) + (2 * Nat.succ k + 1) := by
        rw [Nat.add_assoc, Nat.add_comm (2 * Nat.succ k + 1) 1, ← Nat.add_assoc]
      rw [hstep, ih (Nat.zero_lt_succ k)]
      have hsq : Nat.succ (Nat.succ k) * Nat.succ (Nat.succ k) =
                 Nat.succ k * Nat.succ k + (2 * Nat.succ k + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ]
        rw [Nat.add_assoc (Nat.succ k * Nat.succ k) (Nat.succ k) (Nat.succ (Nat.succ k))]
        have h2 : Nat.succ k + Nat.succ (Nat.succ k) = 2 * Nat.succ k + 1 := by
          rw [Nat.succ_mul, Nat.one_mul, Nat.add_succ]
        rw [h2]
      exact Eq.symm hsq

/-- Exact `C1` parameter counts for quintic (`d = 5`) and sextic (`d = 6`) harmonic families. -/
theorem d5_c1_params_eq_24 : lowerHarmonicParams 5 = 24 := rfl
theorem d6_c1_params_eq_35 : lowerHarmonicParams 6 = 35 := rfl
theorem d6_total_nonconst_harmonic_params_eq_48 :
    lowerHarmonicParams 6 + harmonicDim 6 = 48 := rfl

/-! ## Section 2: Abstract Strictly Ordered Commutative Ring (covers `ℝ` and `ℚ`) -/

/-- Pure-`Init` algebraic signature of an ordered commutative ring (no `Quot`, no `Classical`). -/
structure OrderedCommRing (R : Type) where
  zero : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add : ∀ {a b c d}, lt a b → lt c d → lt (add a c) (add b d)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  mul_neg_of_pos_neg : ∀ {a b}, lt zero a → lt b zero → lt (mul a b) zero
  mul_neg_of_neg_pos : ∀ {a b}, lt a zero → lt zero b → lt (mul a b) zero
  mul_pos_of_neg_neg : ∀ {a b}, lt a zero → lt b zero → lt zero (mul a b)
  mul_zero_left : ∀ a, mul zero a = zero
  mul_zero_right : ∀ a, mul a zero = zero

namespace OrderedCommRing

variable {R : Type} (O : OrderedCommRing R)

theorem sum3_pos {a b c : R} (ha : O.lt O.zero a) (hb : O.lt O.zero b) (hc : O.lt O.zero c) :
    O.lt O.zero (O.add (O.add a b) c) := by
  have hab : O.lt (O.add O.zero O.zero) (O.add a b) := O.add_lt_add ha hb
  rw [O.add_zero] at hab
  have habc : O.lt (O.add O.zero O.zero) (O.add (O.add a b) c) := O.add_lt_add hab hc
  rw [O.add_zero] at habc
  exact habc

theorem sum3_neg {a b c : R} (ha : O.lt a O.zero) (hb : O.lt b O.zero) (hc : O.lt c O.zero) :
    O.lt (O.add (O.add a b) c) O.zero := by
  have hab : O.lt (O.add a b) (O.add O.zero O.zero) := O.add_lt_add ha hb
  rw [O.add_zero] at hab
  have habc : O.lt (O.add (O.add a b) c) (O.add O.zero O.zero) := O.add_lt_add hab hc
  rw [O.add_zero] at habc
  exact habc

/-- Exact Morse index-1 predicate on 3 eigenvalues: strictly 1 negative and 2 positive. -/
def isIndex1 (l1 l2 l3 : R) : Prop :=
  (O.lt l1 O.zero ∧ O.lt O.zero l2 ∧ O.lt O.zero l3) ∨
  (O.lt O.zero l1 ∧ O.lt l2 O.zero ∧ O.lt O.zero l3) ∨
  (O.lt O.zero l1 ∧ O.lt O.zero l2 ∧ O.lt l3 O.zero)

/-- Exact Morse index-2 predicate on 3 eigenvalues: strictly 2 negative and 1 positive. -/
def isIndex2 (l1 l2 l3 : R) : Prop :=
  (O.lt l1 O.zero ∧ O.lt l2 O.zero ∧ O.lt O.zero l3) ∨
  (O.lt l1 O.zero ∧ O.lt O.zero l2 ∧ O.lt l3 O.zero) ∨
  (O.lt O.zero l1 ∧ O.lt l2 O.zero ∧ O.lt l3 O.zero)

theorem nonzero_eigs_of_det_ne_zero {l1 l2 l3 : R}
    (hdet : O.mul (O.mul l1 l2) l3 ≠ O.zero) :
    l1 ≠ O.zero ∧ l2 ≠ O.zero ∧ l3 ≠ O.zero := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1; rw [h1, O.mul_zero_left, O.mul_zero_left] at hdet; exact hdet rfl
  · intro h2; rw [h2, O.mul_zero_right, O.mul_zero_left] at hdet; exact hdet rfl
  · intro h3; rw [h3, O.mul_zero_right] at hdet; exact hdet rfl

/-- **No Local Minimum (`index 0` impossible)**:
    If `l1 + l2 + l3 = 0`, the eigenvalues cannot all be strictly positive. -/
theorem traceless_no_index0 {l1 l2 l3 : R}
    (htr : O.add (O.add l1 l2) l3 = O.zero) :
    ¬ (O.lt O.zero l1 ∧ O.lt O.zero l2 ∧ O.lt O.zero l3) := by
  intro ⟨h1, h2, h3⟩
  have hs := O.sum3_pos h1 h2 h3
  rw [htr] at hs
  exact O.lt_irrefl O.zero hs

/-- **No Local Maximum (`index 3` impossible)**:
    If `l1 + l2 + l3 = 0`, the eigenvalues cannot all be strictly negative. -/
theorem traceless_no_index3 {l1 l2 l3 : R}
    (htr : O.add (O.add l1 l2) l3 = O.zero) :
    ¬ (O.lt l1 O.zero ∧ O.lt l2 O.zero ∧ O.lt l3 O.zero) := by
  intro ⟨h1, h2, h3⟩
  have hs := O.sum3_neg h1 h2 h3
  rw [htr] at hs
  exact O.lt_irrefl O.zero hs

/-- **Traceless Morse Index ↔ Determinant Sign Theorem (in any ordered commutative ring, incl. `ℝ`)**:
    For a non-degenerate traceless `3×3` Hessian with real eigenvalues `l1, l2, l3`:
    - `det < 0 ↔` Morse index `1` (1 negative, 2 positive eigenvalues)
    - `det > 0 ↔` Morse index `2` (2 negative, 1 positive eigenvalues). -/
theorem traceless_det_neg_iff_index1 {l1 l2 l3 : R}
    (htr : O.add (O.add l1 l2) l3 = O.zero)
    (hdet : O.mul (O.mul l1 l2) l3 ≠ O.zero) :
    O.lt (O.mul (O.mul l1 l2) l3) O.zero ↔ O.isIndex1 l1 l2 l3 := by
  have ⟨h1nz, h2nz, h3nz⟩ := O.nonzero_eigs_of_det_ne_zero hdet
  constructor
  · intro hlt
    cases O.lt_trichotomy l1 O.zero with
    | inl h1n =>
      cases O.lt_trichotomy l2 O.zero with
      | inl h2n =>
        have h12p := O.mul_pos_of_neg_neg h1n h2n
        cases O.lt_trichotomy l3 O.zero with
        | inl h3n => exact False.elim (O.traceless_no_index3 htr ⟨h1n, h2n, h3n⟩)
        | inr h3r =>
          cases h3r with
          | inl h3z => exact False.elim (h3nz h3z)
          | inr h3p =>
            exact False.elim (O.lt_irrefl O.zero (O.lt_trans (O.mul_pos h12p h3p) hlt))
      | inr h2r =>
        cases h2r with
        | inl h2z => exact False.elim (h2nz h2z)
        | inr h2p =>
          have h12n := O.mul_neg_of_neg_pos h1n h2p
          cases O.lt_trichotomy l3 O.zero with
          | inl h3n =>
            exact False.elim (O.lt_irrefl O.zero (O.lt_trans (O.mul_pos_of_neg_neg h12n h3n) hlt))
          | inr h3r =>
            cases h3r with
            | inl h3z => exact False.elim (h3nz h3z)
            | inr h3p => exact Or.inl ⟨h1n, h2p, h3p⟩
    | inr h1r =>
      cases h1r with
      | inl h1z => exact False.elim (h1nz h1z)
      | inr h1p =>
        cases O.lt_trichotomy l2 O.zero with
        | inl h2n =>
          have h12n := O.mul_neg_of_pos_neg h1p h2n
          cases O.lt_trichotomy l3 O.zero with
          | inl h3n =>
            exact False.elim (O.lt_irrefl O.zero (O.lt_trans (O.mul_pos_of_neg_neg h12n h3n) hlt))
          | inr h3r =>
            cases h3r with
            | inl h3z => exact False.elim (h3nz h3z)
            | inr h3p => exact Or.inr (Or.inl ⟨h1p, h2n, h3p⟩)
        | inr h2r =>
          cases h2r with
          | inl h2z => exact False.elim (h2nz h2z)
          | inr h2p =>
            have h12p := O.mul_pos h1p h2p
            cases O.lt_trichotomy l3 O.zero with
            | inl h3n => exact Or.inr (Or.inr ⟨h1p, h2p, h3n⟩)
            | inr h3r =>
              cases h3r with
              | inl h3z => exact False.elim (h3nz h3z)
              | inr h3p => exact False.elim (O.traceless_no_index0 htr ⟨h1p, h2p, h3p⟩)
  · intro hi1
    cases hi1 with
    | inl c1 => exact O.mul_neg_of_neg_pos (O.mul_neg_of_neg_pos c1.1 c1.2.1) c1.2.2
    | inr cr =>
      cases cr with
      | inl c2 => exact O.mul_neg_of_neg_pos (O.mul_neg_of_pos_neg c2.1 c2.2.1) c2.2.2
      | inr c3 => exact O.mul_neg_of_pos_neg (O.mul_pos c3.1 c3.2.1) c3.2.2

theorem traceless_det_pos_iff_index2 {l1 l2 l3 : R}
    (htr : O.add (O.add l1 l2) l3 = O.zero)
    (hdet : O.mul (O.mul l1 l2) l3 ≠ O.zero) :
    O.lt O.zero (O.mul (O.mul l1 l2) l3) ↔ O.isIndex2 l1 l2 l3 := by
  have ⟨h1nz, h2nz, h3nz⟩ := O.nonzero_eigs_of_det_ne_zero hdet
  constructor
  · intro hgt
    cases O.lt_trichotomy l1 O.zero with
    | inl h1n =>
      cases O.lt_trichotomy l2 O.zero with
      | inl h2n =>
        cases O.lt_trichotomy l3 O.zero with
        | inl h3n => exact False.elim (O.traceless_no_index3 htr ⟨h1n, h2n, h3n⟩)
        | inr h3r =>
          cases h3r with
          | inl h3z => exact False.elim (h3nz h3z)
          | inr h3p => exact Or.inl ⟨h1n, h2n, h3p⟩
      | inr h2r =>
        cases h2r with
        | inl h2z => exact False.elim (h2nz h2z)
        | inr h2p =>
          have h12n := O.mul_neg_of_neg_pos h1n h2p
          cases O.lt_trichotomy l3 O.zero with
          | inl h3n => exact Or.inr (Or.inl ⟨h1n, h2p, h3n⟩)
          | inr h3r =>
            cases h3r with
            | inl h3z => exact False.elim (h3nz h3z)
            | inr h3p =>
              exact False.elim (O.lt_irrefl O.zero (O.lt_trans hgt (O.mul_neg_of_neg_pos h12n h3p)))
    | inr h1r =>
      cases h1r with
      | inl h1z => exact False.elim (h1nz h1z)
      | inr h1p =>
        cases O.lt_trichotomy l2 O.zero with
        | inl h2n =>
          have h12n := O.mul_neg_of_pos_neg h1p h2n
          cases O.lt_trichotomy l3 O.zero with
          | inl h3n => exact Or.inr (Or.inr ⟨h1p, h2n, h3n⟩)
          | inr h3r =>
            cases h3r with
            | inl h3z => exact False.elim (h3nz h3z)
            | inr h3p =>
              exact False.elim (O.lt_irrefl O.zero (O.lt_trans hgt (O.mul_neg_of_neg_pos h12n h3p)))
        | inr h2r =>
          cases h2r with
          | inl h2z => exact False.elim (h2nz h2z)
          | inr h2p =>
            have h12p := O.mul_pos h1p h2p
            cases O.lt_trichotomy l3 O.zero with
            | inl h3n =>
              exact False.elim (O.lt_irrefl O.zero (O.lt_trans hgt (O.mul_neg_of_pos_neg h12p h3n)))
            | inr h3r =>
              cases h3r with
              | inl h3z => exact False.elim (h3nz h3z)
              | inr h3p => exact False.elim (O.traceless_no_index0 htr ⟨h1p, h2p, h3p⟩)
  · intro hi2
    cases hi2 with
    | inl c1 => exact O.mul_pos (O.mul_pos_of_neg_neg c1.1 c1.2.1) c1.2.2
    | inr cr =>
      cases cr with
      | inl c2 => exact O.mul_pos_of_neg_neg (O.mul_neg_of_neg_pos c2.1 c2.2.1) c2.2.2
      | inr c3 => exact O.mul_pos_of_neg_neg (O.mul_neg_of_pos_neg c3.1 c3.2.1) c3.2.2

/-- Every non-degenerate traceless `3×3` symmetric Hessian has strictly index `1` or index `2`. -/
theorem traceless_nondegenerate_is_index1_or_index2 {l1 l2 l3 : R}
    (htr : O.add (O.add l1 l2) l3 = O.zero)
    (hdet : O.mul (O.mul l1 l2) l3 ≠ O.zero) :
    O.isIndex1 l1 l2 l3 ∨ O.isIndex2 l1 l2 l3 := by
  cases O.lt_trichotomy (O.mul (O.mul l1 l2) l3) O.zero with
  | inl hneg => exact Or.inl ((O.traceless_det_neg_iff_index1 htr hdet).mp hneg)
  | inr hge =>
    cases hge with
    | inl hz => exact False.elim (hdet hz)
    | inr hpos => exact Or.inr ((O.traceless_det_pos_iff_index2 htr hdet).mp hpos)

end OrderedCommRing

/-! ## Section 3: Explicit `3×3` Traceless Symmetric Hessian Algebra over `Q` -/

/-- Exact rational `3×3` symmetric matrix `[[a, d, e], [d, b, f], [e, f, c]]`. -/
structure SymMat3 where
  a : Q
  b : Q
  c : Q
  d : Q
  e : Q
  f : Q

namespace SymMat3

def trace (H : SymMat3) : Q := Q.add (Q.add H.a H.b) H.c

def isTraceless (H : SymMat3) : Prop := Q.eq H.trace Q.zero

/-- Second characteristic invariant `c1 = ab + bc + ca - d^2 - e^2 - f^2`. -/
def c1 (H : SymMat3) : Q :=
  Q.sub
    (Q.add (Q.add (Q.mul H.a H.b) (Q.mul H.b H.c)) (Q.mul H.c H.a))
    (Q.add (Q.add (Q.mul H.d H.d) (Q.mul H.e H.e)) (Q.mul H.f H.f))

/-- Exact `3×3` symmetric determinant `abc + 2def - af^2 - be^2 - cd^2`. -/
def det (H : SymMat3) : Q :=
  let t1 := Q.mul (Q.mul H.a H.b) H.c
  let t2 := Q.mul (Q.ofNat 2) (Q.mul (Q.mul H.d H.e) H.f)
  let s1 := Q.mul H.a (Q.mul H.f H.f)
  let s2 := Q.mul H.b (Q.mul H.e H.e)
  let s3 := Q.mul H.c (Q.mul H.d H.d)
  Q.sub (Q.add t1 t2) (Q.add (Q.add s1 s2) s3)

/-- Characteristic polynomial `p(λ) = λ^3 - tr(H) λ^2 + c1(H) λ - det(H)`. -/
def charPoly (H : SymMat3) (lam : Q) : Q :=
  let l2 := Q.mul lam lam
  let l3 := Q.mul l2 lam
  Q.sub (Q.add (Q.sub l3 (Q.mul H.trace l2)) (Q.mul H.c1 lam)) H.det

/-- For any traceless `3×3` symmetric matrix, `charPoly H lam = lam^3 + c1(H) * lam - det(H)`. -/
theorem traceless_charPoly_depressed (H : SymMat3) (htr : H.isTraceless) (lam : Q) :
    Q.eq (H.charPoly lam)
      (Q.sub (Q.add (Q.mul (Q.mul lam lam) lam) (Q.mul H.c1 lam)) H.det) := by
  unfold charPoly
  apply Q.sub_congr _ (Q.eq_refl _)
  apply Q.add_congr _ (Q.eq_refl _)
  have hz : Q.eq (Q.mul H.trace (Q.mul lam lam)) Q.zero :=
    Q.eq_trans (Q.mul_congr htr (Q.eq_refl _)) (Q.zero_mul _)
  have hnegz : Q.eq (Q.neg (Q.mul H.trace (Q.mul lam lam))) Q.zero :=
    Q.eq_trans (Q.neg_congr hz) (Q.eq_refl Q.zero)
  exact Q.eq_trans (Q.add_congr (Q.eq_refl _) hnegz) (Q.add_zero _)

private theorem q_add_cancel_mid (x y : Q) :
    Q.eq (Q.add x (Q.add y (Q.neg y))) x :=
  Q.eq_trans (Q.add_congr (Q.eq_refl x) (Q.add_neg y)) (Q.add_zero x)

private theorem q_two_eq_one_add_one : Q.eq (Q.ofNat 2) (Q.add Q.one Q.one) := by
  unfold Q.eq Q.ofNat Q.ofZ Q.add Q.one Z.eq Z.ofNat Z.add Z.mul Z.one; dsimp only
  rfl

private theorem q_mul_two (x : Q) : Q.eq (Q.mul (Q.ofNat 2) x) (Q.add x x) :=
  Q.eq_trans (Q.mul_congr q_two_eq_one_add_one (Q.eq_refl x))
    (Q.eq_trans (Q.right_distrib Q.one Q.one x) (Q.add_congr (Q.one_mul x) (Q.one_mul x)))

/-- Exact algebraic identity:
    `2 * (ab + bc + ca) + (a^2 + b^2 + c^2) = (a + b + c)^2`. -/
theorem diag_sum_sq_identity (a b c : Q) :
    Q.eq
      (Q.add (Q.mul (Q.ofNat 2) (Q.add (Q.add (Q.mul a b) (Q.mul b c)) (Q.mul c a)))
             (Q.add (Q.add (Q.mul a a) (Q.mul b b)) (Q.mul c c)))
      (Q.mul (Q.add (Q.add a b) c) (Q.add (Q.add a b) c)) := by
  -- Expand `(a + b + c)^2` directly into `a^2 + b^2 + c^2 + 2(ab + bc + ca)` using Q ring axioms.
  let ab := Q.mul a b
  let bc := Q.mul b c
  let ca := Q.mul c a
  let a2 := Q.mul a a
  let b2 := Q.mul b b
  let c2 := Q.mul c c
  have h1 : Q.eq (Q.mul (Q.add a b) (Q.add a b)) (Q.add (Q.add a2 b2) (Q.add ab ab)) := by
    apply Q.eq_trans (Q.left_distrib (Q.add a b) a b)
    apply Q.eq_trans (Q.add_congr (Q.right_distrib a b a) (Q.right_distrib a b b))
    have hba : Q.eq (Q.mul b a) ab := Q.mul_comm b a
    apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.eq_refl a2) hba) (Q.eq_refl _))
    -- (a2 + ab) + (ab + b2) = (a2 + b2) + (ab + ab)
    apply Q.eq_trans (Q.add_assoc a2 ab (Q.add ab b2))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl a2) (Q.eq_symm (Q.add_assoc ab ab b2)))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl a2) (Q.add_comm (Q.add ab ab) b2))
    exact Q.eq_symm (Q.add_assoc a2 b2 (Q.add ab ab))
  have h2 : Q.eq (Q.mul (Q.add (Q.add a b) c) (Q.add (Q.add a b) c))
                 (Q.add (Q.add (Q.add a2 b2) c2) (Q.add (Q.add (Q.add ab bc) ca) (Q.add (Q.add ab bc) ca))) := by
    apply Q.eq_trans (Q.left_distrib (Q.add (Q.add a b) c) (Q.add a b) c)
    apply Q.eq_trans (Q.add_congr (Q.right_distrib (Q.add a b) c (Q.add a b))
                                  (Q.right_distrib (Q.add a b) c c))
    have hc1 : Q.eq (Q.mul c (Q.add a b)) (Q.add ca bc) :=
      Q.eq_trans (Q.left_distrib c a b) (Q.add_congr (Q.eq_refl ca) (Q.mul_comm c b))
    have hc2 : Q.eq (Q.mul (Q.add a b) c) (Q.add ca bc) :=
      Q.eq_trans (Q.mul_comm (Q.add a b) c) hc1
    apply Q.eq_trans (Q.add_congr (Q.add_congr h1 hc1) (Q.add_congr hc2 (Q.eq_refl c2)))
    -- Rearrange `(((a2+b2)+(ab+ab)) + (ca+bc)) + ((ca+bc) + c2)`
    let S := Q.add (Q.add a2 b2) c2
    let P := Q.add (Q.add ab bc) ca
    have hP : Q.eq (Q.add (Q.add (Q.add ab ab) (Q.add ca bc)) (Q.add ca bc)) (Q.add P P) := by
      -- ((ab+ab) + (ca+bc)) + (ca+bc) = ((ab+bc)+ca) + ((ab+bc)+ca)
      have hcb : Q.eq (Q.add ca bc) (Q.add bc ca) := Q.add_comm ca bc
      apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.eq_refl _) hcb) hcb)
      -- ((ab+ab)+(bc+ca))+(bc+ca)
      have hstep1 : Q.eq (Q.add (Q.add ab ab) (Q.add bc ca))
                         (Q.add ab (Q.add ab (Q.add bc ca))) :=
        Q.add_assoc ab ab (Q.add bc ca)
      have hstep2 : Q.eq (Q.add ab (Q.add bc ca)) P := Q.eq_symm (Q.add_assoc ab bc ca)
      apply Q.eq_trans (Q.add_congr (Q.eq_trans hstep1 (Q.add_congr (Q.eq_refl ab) hstep2)) (Q.eq_refl _))
      -- (ab + P) + (bc + ca) = (P + ab) + (bc + ca) = P + (ab + (bc + ca)) = P + P
      apply Q.eq_trans (Q.add_congr (Q.add_comm ab P) (Q.eq_refl _))
      apply Q.eq_trans (Q.add_assoc P ab (Q.add bc ca))
      exact Q.add_congr (Q.eq_refl P) hstep2
    -- Now combine with a2+b2 and c2
    let A := Q.add a2 b2
    let X := Q.add ab ab
    let Y := Q.add ca bc
    have hr1 : Q.eq (Q.add (Q.add (Q.add A X) Y) (Q.add Y c2))
                    (Q.add (Q.add A c2) (Q.add (Q.add X Y) Y)) := by
      apply Q.eq_trans (Q.add_congr (Q.add_assoc A X Y) (Q.add_comm Y c2))
      apply Q.eq_trans (Q.add_assoc A (Q.add X Y) (Q.add c2 Y))
      apply Q.eq_trans (Q.add_congr (Q.eq_refl A) (Q.eq_symm (Q.add_assoc (Q.add X Y) c2 Y)))
      apply Q.eq_trans (Q.add_congr (Q.eq_refl A) (Q.add_congr (Q.add_comm (Q.add X Y) c2) (Q.eq_refl Y)))
      apply Q.eq_trans (Q.add_congr (Q.eq_refl A) (Q.add_assoc c2 (Q.add X Y) Y))
      exact Q.eq_symm (Q.add_assoc A c2 (Q.add (Q.add X Y) Y))
    exact Q.eq_trans hr1 (Q.add_congr (Q.eq_refl S) hP)
  have hLHS : Q.eq
      (Q.add (Q.mul (Q.ofNat 2) (Q.add (Q.add ab bc) ca)) (Q.add (Q.add a2 b2) c2))
      (Q.add (Q.add (Q.add a2 b2) c2) (Q.add (Q.add (Q.add ab bc) ca) (Q.add (Q.add ab bc) ca))) :=
    Q.eq_trans (Q.add_comm _ _) (Q.add_congr (Q.eq_refl _) (q_mul_two _))
  exact Q.eq_trans hLHS (Q.eq_symm h2)

/-- **Traceless Symmetric Hessian `c1 ≤ 0` Theorem**:
    When `tr(H) = a + b + c = 0`, `2 * c1(H) ≤ 0` and hence `c1(H) ≤ 0`
    (its eigenvalues cannot all share a sign and satisfy `λ1^2 + λ2^2 + λ3^2 = -2 c1 ≥ 0`). -/
theorem traceless_c1_nonpos (H : SymMat3) (htr : H.isTraceless) :
    Q.le H.c1 Q.zero := by
  let S2 := Q.add (Q.add (Q.mul H.a H.a) (Q.mul H.b H.b)) (Q.mul H.c H.c)
  let O2 := Q.add (Q.add (Q.mul H.d H.d) (Q.mul H.e H.e)) (Q.mul H.f H.f)
  let P  := Q.add (Q.add (Q.mul H.a H.b) (Q.mul H.b H.c)) (Q.mul H.c H.a)
  have hS2_nn : Q.le Q.zero S2 :=
    Q.le_congr (Q.eq_symm (Q.add_zero Q.zero)) (Q.eq_refl _)
      (Q.add_le_add
        (Q.le_congr (Q.eq_symm (Q.add_zero Q.zero)) (Q.eq_refl _)
          (Q.add_le_add (Q.sq_nonneg H.a) (Q.sq_nonneg H.b)))
        (Q.sq_nonneg H.c))
  have hO2_nn : Q.le Q.zero O2 :=
    Q.le_congr (Q.eq_symm (Q.add_zero Q.zero)) (Q.eq_refl _)
      (Q.add_le_add
        (Q.le_congr (Q.eq_symm (Q.add_zero Q.zero)) (Q.eq_refl _)
          (Q.add_le_add (Q.sq_nonneg H.d) (Q.sq_nonneg H.e)))
        (Q.sq_nonneg H.f))
  have htr2 : Q.eq (Q.mul H.trace H.trace) Q.zero :=
    Q.eq_trans (Q.mul_congr htr (Q.eq_refl _)) (Q.zero_mul _)
  have hid := Q.eq_trans (diag_sum_sq_identity H.a H.b H.c) htr2
  -- So `2*P + S2 = 0`, which gives `2*P ≤ 0`.
  have h2P_le : Q.le (Q.mul (Q.ofNat 2) P) Q.zero := by
    have h1 := Q.add_le_add_left hS2_nn (Q.mul (Q.ofNat 2) P)
    exact Q.le_congr (Q.add_zero _) hid h1
  have h2c1 : Q.eq (Q.mul (Q.ofNat 2) H.c1) (Q.sub (Q.mul (Q.ofNat 2) P) (Q.mul (Q.ofNat 2) O2)) :=
    Q.mul_sub (Q.ofNat 2) P O2
  have h2O2_nn : Q.le Q.zero (Q.mul (Q.ofNat 2) O2) :=
    Q.mul_nonneg (Q.le_of_lt (Q.pos_iff_num_pos.mpr (Q.ofNat_pos (Nat.zero_lt_succ 1)))) hO2_nn
  have h2c1_le : Q.le (Q.mul (Q.ofNat 2) H.c1) Q.zero := by
    have hsub := Q.add_le_add h2P_le (Q.neg_le_neg h2O2_nn)
    exact Q.le_congr (Q.eq_symm h2c1) (Q.add_zero Q.zero) hsub
  -- Divide out the strictly positive factor `2`.
  cases Q.lt_trichotomy H.c1 Q.zero with
  | inl hlt => exact Q.le_of_lt hlt
  | inr hge =>
    cases hge with
    | inl heq => exact Q.le_of_eq heq
    | inr hpos =>
      have h2pos : Q.lt Q.zero (Q.ofNat 2) := Q.pos_iff_num_pos.mpr (Q.ofNat_pos (Nat.zero_lt_succ 1))
      have hbad : Q.lt Q.zero (Q.mul (Q.ofNat 2) H.c1) := Q.mul_pos h2pos hpos
      exact False.elim (Q.not_lt_of_le h2c1_le hbad)

end SymMat3

/-! ## Section 4: Determinant Sign Preservation under Bounded Interval Enclosure -/

/-- If `|det_x - det_0| < |det_0|` and `det_0 < 0`, then strictly `det_x < 0`
    (exact Morse index-1 preservation across an interval box). -/
theorem det_neg_preserved {det_0 det_x : Q}
    (h0 : Q.lt det_0 Q.zero)
    (hbound : Q.lt (Q.abs (Q.sub det_x det_0)) (Q.abs det_0)) :
    Q.lt det_x Q.zero := by
  have habs0 : Q.eq (Q.abs det_0) (Q.neg det_0) := Q.abs_eq_neg_of_le_zero (Q.le_of_lt h0)
  have h1 : Q.lt (Q.sub det_x det_0) (Q.neg det_0) :=
    Q.lt_of_le_of_lt (Q.le_abs (Q.sub det_x det_0))
      (Q.lt_congr (Q.eq_refl _) habs0 hbound)
  have h2 := Q.add_lt_add_right h1 det_0
  have hL : Q.eq (Q.add (Q.sub det_x det_0) det_0) det_x := by
    apply Q.eq_trans (Q.add_assoc det_x (Q.neg det_0) det_0)
    apply Q.eq_trans (Q.add_congr (Q.eq_refl det_x) (Q.add_comm (Q.neg det_0) det_0))
    exact Q.eq_trans (Q.add_congr (Q.eq_refl det_x) (Q.add_neg det_0)) (Q.add_zero det_x)
  have hR : Q.eq (Q.add (Q.neg det_0) det_0) Q.zero :=
    Q.eq_trans (Q.add_comm (Q.neg det_0) det_0) (Q.add_neg det_0)
  exact Q.lt_congr hL hR h2

/-- If `|det_x - det_0| < |det_0|` and `det_0 > 0`, then strictly `det_x > 0`
    (exact Morse index-2 preservation across an interval box). -/
theorem det_pos_preserved {det_0 det_x : Q}
    (h0 : Q.lt Q.zero det_0)
    (hbound : Q.lt (Q.abs (Q.sub det_x det_0)) (Q.abs det_0)) :
    Q.lt Q.zero det_x := by
  have habs0 : Q.eq (Q.abs det_0) det_0 := Q.abs_eq_self_of_nonneg (Q.le_of_lt h0)
  have h1 : Q.lt (Q.neg (Q.sub det_x det_0)) det_0 :=
    Q.lt_of_le_of_lt (Q.neg_le_abs (Q.sub det_x det_0))
      (Q.lt_congr (Q.eq_refl _) habs0 hbound)
  have hneg : Q.eq (Q.neg (Q.sub det_x det_0)) (Q.sub det_0 det_x) := by
    apply Q.eq_trans (Q.neg_add det_x (Q.neg det_0))
    apply Q.eq_trans (Q.add_comm (Q.neg det_x) (Q.neg (Q.neg det_0)))
    exact Q.add_congr (Q.neg_neg det_0) (Q.eq_refl _)
  have h2 : Q.lt (Q.sub det_0 det_x) det_0 := Q.lt_congr hneg (Q.eq_refl det_0) h1
  have h3 := Q.add_lt_add_right h2 det_x
  have hL : Q.eq (Q.add (Q.sub det_0 det_x) det_x) det_0 := by
    apply Q.eq_trans (Q.add_assoc det_0 (Q.neg det_x) det_x)
    apply Q.eq_trans (Q.add_congr (Q.eq_refl det_0) (Q.add_comm (Q.neg det_x) det_x))
    exact Q.eq_trans (Q.add_congr (Q.eq_refl det_0) (Q.add_neg det_x)) (Q.add_zero det_0)
  have h4 : Q.lt det_0 (Q.add det_0 det_x) := Q.lt_congr hL (Q.eq_refl _) h3
  have h5 := Q.add_lt_add_left h4 (Q.neg det_0)
  have hL5 : Q.eq (Q.add (Q.neg det_0) det_0) Q.zero :=
    Q.eq_trans (Q.add_comm (Q.neg det_0) det_0) (Q.add_neg det_0)
  have hR5 : Q.eq (Q.add (Q.neg det_0) (Q.add det_0 det_x)) det_x := by
    apply Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.neg det_0) det_0 det_x))
    exact Q.eq_trans (Q.add_congr hL5 (Q.eq_refl det_x)) (Q.zero_add det_x)
  exact Q.lt_congr hL5 hR5 h5

/-- Exact rational Morse index-1 predicate for eigenvalue triple `(l1, l2, l3) : Q³`. -/
def qIsIndex1 (l1 l2 l3 : Q) : Prop :=
  (Q.lt l1 Q.zero ∧ Q.lt Q.zero l2 ∧ Q.lt Q.zero l3) ∨
  (Q.lt Q.zero l1 ∧ Q.lt l2 Q.zero ∧ Q.lt Q.zero l3) ∨
  (Q.lt Q.zero l1 ∧ Q.lt Q.zero l2 ∧ Q.lt l3 Q.zero)

/-- Exact rational Morse index-2 predicate for eigenvalue triple `(l1, l2, l3) : Q³`. -/
def qIsIndex2 (l1 l2 l3 : Q) : Prop :=
  (Q.lt Q.zero l1 ∧ Q.lt l2 Q.zero ∧ Q.lt l3 Q.zero) ∨
  (Q.lt l1 Q.zero ∧ Q.lt Q.zero l2 ∧ Q.lt l3 Q.zero) ∨
  (Q.lt l1 Q.zero ∧ Q.lt l2 Q.zero ∧ Q.lt Q.zero l3)

private theorem q_sum3_pos {a b c : Q} (ha : Q.lt Q.zero a) (hb : Q.lt Q.zero b) (hc : Q.lt Q.zero c) :
    Q.lt Q.zero (Q.add (Q.add a b) c) := by
  have hab : Q.lt Q.zero (Q.add a b) :=
    Q.lt_trans ha (Q.lt_congr (Q.add_zero a) (Q.eq_refl _) (Q.add_lt_add_left hb a))
  exact Q.lt_trans hab (Q.lt_congr (Q.add_zero _) (Q.eq_refl _) (Q.add_lt_add_left hc _))

private theorem q_sum3_neg {a b c : Q} (ha : Q.lt a Q.zero) (hb : Q.lt b Q.zero) (hc : Q.lt c Q.zero) :
    Q.lt (Q.add (Q.add a b) c) Q.zero := by
  have hab : Q.lt (Q.add a b) Q.zero :=
    Q.lt_trans (Q.lt_congr (Q.eq_refl _) (Q.add_zero a) (Q.add_lt_add_left hb a)) ha
  exact Q.lt_trans (Q.lt_congr (Q.eq_refl _) (Q.add_zero _) (Q.add_lt_add_left hc _)) hab

private theorem q_neg_pos_of_neg {a : Q} (h : Q.lt a Q.zero) : Q.lt Q.zero (Q.neg a) :=
  Q.lt_congr (Q.eq_refl Q.zero) (Q.eq_refl _) (Q.neg_lt_neg h)

private theorem q_mul_pos_of_neg_of_neg {a b : Q} (ha : Q.lt a Q.zero) (hb : Q.lt b Q.zero) :
    Q.lt Q.zero (Q.mul a b) := by
  have hp := Q.mul_pos (q_neg_pos_of_neg ha) (q_neg_pos_of_neg hb)
  have heq : Q.eq (Q.mul (Q.neg a) (Q.neg b)) (Q.mul a b) :=
    Q.eq_trans (Q.neg_mul a (Q.neg b))
      (Q.eq_trans (Q.neg_congr (Q.mul_neg a b)) (Q.neg_neg (Q.mul a b)))
  exact Q.lt_congr (Q.eq_refl _) heq hp

private theorem q_mul_lt_of_neg_of_pos {a b : Q} (ha : Q.lt a Q.zero) (hb : Q.lt Q.zero b) :
    Q.lt (Q.mul a b) Q.zero := by
  have hp := Q.mul_pos (q_neg_pos_of_neg ha) hb
  have hn := Q.neg_lt_neg hp
  have hL : Q.eq (Q.neg (Q.mul (Q.neg a) b)) (Q.mul a b) :=
    Q.eq_trans (Q.neg_congr (Q.neg_mul a b)) (Q.neg_neg (Q.mul a b))
  exact Q.lt_congr hL (Q.eq_refl Q.zero) hn

private theorem q_mul_lt_of_pos_of_neg {a b : Q} (ha : Q.lt Q.zero a) (hb : Q.lt b Q.zero) :
    Q.lt (Q.mul a b) Q.zero :=
  Q.lt_congr (Q.mul_comm b a) (Q.eq_refl _) (q_mul_lt_of_neg_of_pos hb ha)

/-- **Exact Vieta Bridge over `Q`**:
    For any traceless `SymMat3` `H` and any rational eigenvalue triple `(l1, l2, l3)`
    satisfying Vieta's trace and determinant equations (`l1 + l2 + l3 = tr(H) = 0` and
    `l1 * l2 * l3 = det(H)`), `det(H) < 0` implies Morse index `1` and `det(H) > 0`
    implies Morse index `2` (zero axioms, zero quotients). -/
theorem traceless_symMat3_q_index1 (H : SymMat3) (htr_H : H.isTraceless)
    (l1 l2 l3 : Q)
    (hsum : Q.eq (Q.add (Q.add l1 l2) l3) H.trace)
    (hprod : Q.eq (Q.mul (Q.mul l1 l2) l3) H.det)
    (hdet_neg : Q.lt H.det Q.zero) :
    qIsIndex1 l1 l2 l3 := by
  have htr : Q.eq (Q.add (Q.add l1 l2) l3) Q.zero := Q.eq_trans hsum htr_H
  have hp_neg : Q.lt (Q.mul (Q.mul l1 l2) l3) Q.zero := Q.lt_congr (Q.eq_symm hprod) (Q.eq_refl _) hdet_neg
  have hne0 : ¬ Q.eq (Q.mul (Q.mul l1 l2) l3) Q.zero := Q.ne_of_lt hp_neg
  have h1nz : ¬ Q.eq l1 Q.zero := fun h => hne0 (Q.eq_trans (Q.mul_congr (Q.mul_congr h (Q.eq_refl _)) (Q.eq_refl _))
    (Q.eq_trans (Q.mul_congr (Q.zero_mul l2) (Q.eq_refl _)) (Q.zero_mul l3)))
  have h2nz : ¬ Q.eq l2 Q.zero := fun h => hne0 (Q.eq_trans (Q.mul_congr (Q.mul_congr (Q.eq_refl _) h) (Q.eq_refl _))
    (Q.eq_trans (Q.mul_congr (Q.mul_zero l1) (Q.eq_refl _)) (Q.zero_mul l3)))
  have h3nz : ¬ Q.eq l3 Q.zero := fun h => hne0 (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h) (Q.mul_zero _))
  cases Q.lt_trichotomy l1 Q.zero with
  | inl h1n =>
    cases Q.lt_trichotomy l2 Q.zero with
    | inl h2n =>
      have h12p := q_mul_pos_of_neg_of_neg h1n h2n
      cases Q.lt_trichotomy l3 Q.zero with
      | inl h3n => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_congr htr (Q.eq_refl _) (q_sum3_neg h1n h2n h3n)))
      | inr h3r =>
        cases h3r with
        | inl h3z => exact False.elim (h3nz h3z)
        | inr h3p => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_trans (Q.mul_pos h12p h3p) hp_neg))
    | inr h2r =>
      cases h2r with
      | inl h2z => exact False.elim (h2nz h2z)
      | inr h2p =>
        have h12n := q_mul_lt_of_neg_of_pos h1n h2p
        cases Q.lt_trichotomy l3 Q.zero with
        | inl h3n => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_trans (q_mul_pos_of_neg_of_neg h12n h3n) hp_neg))
        | inr h3r =>
          cases h3r with
          | inl h3z => exact False.elim (h3nz h3z)
          | inr h3p => exact Or.inl ⟨h1n, h2p, h3p⟩
  | inr h1r =>
    cases h1r with
    | inl h1z => exact False.elim (h1nz h1z)
    | inr h1p =>
      cases Q.lt_trichotomy l2 Q.zero with
      | inl h2n =>
        have h12n := q_mul_lt_of_pos_of_neg h1p h2n
        cases Q.lt_trichotomy l3 Q.zero with
        | inl h3n => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_trans (q_mul_pos_of_neg_of_neg h12n h3n) hp_neg))
        | inr h3r =>
          cases h3r with
          | inl h3z => exact False.elim (h3nz h3z)
          | inr h3p => exact Or.inr (Or.inl ⟨h1p, h2n, h3p⟩)
      | inr h2r =>
        cases h2r with
        | inl h2z => exact False.elim (h2nz h2z)
        | inr h2p =>
          cases Q.lt_trichotomy l3 Q.zero with
          | inl h3n => exact Or.inr (Or.inr ⟨h1p, h2p, h3n⟩)
          | inr h3r =>
            cases h3r with
            | inl h3z => exact False.elim (h3nz h3z)
            | inr h3p => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_congr (Q.eq_refl _) htr (q_sum3_pos h1p h2p h3p)))

theorem traceless_symMat3_q_index2 (H : SymMat3) (htr_H : H.isTraceless)
    (l1 l2 l3 : Q)
    (hsum : Q.eq (Q.add (Q.add l1 l2) l3) H.trace)
    (hprod : Q.eq (Q.mul (Q.mul l1 l2) l3) H.det)
    (hdet_pos : Q.lt Q.zero H.det) :
    qIsIndex2 l1 l2 l3 := by
  have htr : Q.eq (Q.add (Q.add l1 l2) l3) Q.zero := Q.eq_trans hsum htr_H
  have hp_pos : Q.lt Q.zero (Q.mul (Q.mul l1 l2) l3) := Q.lt_congr (Q.eq_refl _) (Q.eq_symm hprod) hdet_pos
  have hne0 : ¬ Q.eq (Q.mul (Q.mul l1 l2) l3) Q.zero := fun h => Q.lt_irrefl Q.zero (Q.lt_congr (Q.eq_refl _) h hp_pos)
  have h1nz : ¬ Q.eq l1 Q.zero := fun h => hne0 (Q.eq_trans (Q.mul_congr (Q.mul_congr h (Q.eq_refl _)) (Q.eq_refl _))
    (Q.eq_trans (Q.mul_congr (Q.zero_mul l2) (Q.eq_refl _)) (Q.zero_mul l3)))
  have h2nz : ¬ Q.eq l2 Q.zero := fun h => hne0 (Q.eq_trans (Q.mul_congr (Q.mul_congr (Q.eq_refl _) h) (Q.eq_refl _))
    (Q.eq_trans (Q.mul_congr (Q.mul_zero l1) (Q.eq_refl _)) (Q.zero_mul l3)))
  have h3nz : ¬ Q.eq l3 Q.zero := fun h => hne0 (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h) (Q.mul_zero _))
  cases Q.lt_trichotomy l1 Q.zero with
  | inl h1n =>
    cases Q.lt_trichotomy l2 Q.zero with
    | inl h2n =>
      cases Q.lt_trichotomy l3 Q.zero with
      | inl h3n => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_congr htr (Q.eq_refl _) (q_sum3_neg h1n h2n h3n)))
      | inr h3r =>
        cases h3r with
        | inl h3z => exact False.elim (h3nz h3z)
        | inr h3p => exact Or.inr (Or.inr ⟨h1n, h2n, h3p⟩)
    | inr h2r =>
      cases h2r with
      | inl h2z => exact False.elim (h2nz h2z)
      | inr h2p =>
        have h12n := q_mul_lt_of_neg_of_pos h1n h2p
        cases Q.lt_trichotomy l3 Q.zero with
        | inl h3n => exact Or.inr (Or.inl ⟨h1n, h2p, h3n⟩)
        | inr h3r =>
          cases h3r with
          | inl h3z => exact False.elim (h3nz h3z)
          | inr h3p => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_trans hp_pos (q_mul_lt_of_neg_of_pos h12n h3p)))
  | inr h1r =>
    cases h1r with
    | inl h1z => exact False.elim (h1nz h1z)
    | inr h1p =>
      cases Q.lt_trichotomy l2 Q.zero with
      | inl h2n =>
        have h12n := q_mul_lt_of_pos_of_neg h1p h2n
        cases Q.lt_trichotomy l3 Q.zero with
        | inl h3n => exact Or.inl ⟨h1p, h2n, h3n⟩
        | inr h3r =>
          cases h3r with
          | inl h3z => exact False.elim (h3nz h3z)
          | inr h3p => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_trans hp_pos (q_mul_lt_of_neg_of_pos h12n h3p)))
      | inr h2r =>
        cases h2r with
        | inl h2z => exact False.elim (h2nz h2z)
        | inr h2p =>
          have h12p := Q.mul_pos h1p h2p
          cases Q.lt_trichotomy l3 Q.zero with
          | inl h3n => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_trans hp_pos (q_mul_lt_of_pos_of_neg h12p h3n)))
          | inr h3r =>
            cases h3r with
            | inl h3z => exact False.elim (h3nz h3z)
            | inr h3p => exact False.elim (Q.lt_irrefl Q.zero (Q.lt_congr (Q.eq_refl _) htr (q_sum3_pos h1p h2p h3p)))

end HarmonicPoincareHopf
