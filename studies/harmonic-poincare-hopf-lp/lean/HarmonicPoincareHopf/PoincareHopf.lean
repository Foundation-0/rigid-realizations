/-
  PoincareHopf.lean
  Exact Poincaré–Hopf Index-Lock Theorem, Maxwell thresholds, sign-flip duality,
  monotone equivalence, and degree-6 (N = 125) / n = 10, 11, 12 feasibility bounds
  for 3D harmonic polynomial gradient equilibria.

  Pure Lean 4 `Init`, zero Mathlib, zero axioms (`AXIOMS = []`).
-/

import HarmonicPoincareHopf.ExactArith

namespace HarmonicPoincareHopf

/-- Count of non-degenerate critical points of a 3D gradient field `∇h = 0` by Morse index. -/
structure MorseCounts where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  deriving Repr, DecidableEq

/-- Total number of real non-degenerate critical points. -/
def MorseCounts.total (c : MorseCounts) : Nat := c.m0 + c.m1 + c.m2 + c.m3

/-- Exact Poincaré–Hopf topological index sum: `(-1)^0 m0 + (-1)^1 m1 + (-1)^2 m2 + (-1)^3 m3 = (m0 + m2) - (m1 + m3)`. -/
def MorseCounts.poincareHopfIndex (c : MorseCounts) : Z :=
  Z.sub (Z.ofNat (c.m0 + c.m2)) (Z.ofNat (c.m1 + c.m3))

/-- Harmonic admissibility: `Δh = 0 ⇒ tr(∇²h) = 0 ⇒` no local minima (`m0 = 0`) and no local maxima (`m3 = 0`). -/
structure HarmonicMorseSystem where
  counts : MorseCounts
  d_top : Z
  no_minima : counts.m0 = 0
  no_maxima : counts.m3 = 0
  index_law : Z.eq counts.poincareHopfIndex d_top

/-- Helper: `Z.ofNat (a + b) = Z.add (Z.ofNat a) (Z.ofNat b)`. -/
theorem z_ofNat_add (a b : Nat) : Z.eq (Z.ofNat (a + b)) (Z.add (Z.ofNat a) (Z.ofNat b)) := rfl

/-- Helper: `Z.ofNat a = Z.ofNat b → a = b`. -/
theorem nat_eq_of_z_ofNat_eq {a b : Nat} (h : Z.eq (Z.ofNat a) (Z.ofNat b)) : a = b := by
  unfold Z.eq Z.ofNat at h; dsimp only at h
  rw [Nat.add_zero, Nat.add_zero] at h
  exact h

/-- Helper: `Z.le (Z.ofNat a) (Z.ofNat b) ↔ a ≤ b`. -/
theorem z_ofNat_le_iff (a b : Nat) : Z.le (Z.ofNat a) (Z.ofNat b) ↔ a ≤ b := by
  unfold Z.le Z.ofNat; dsimp only
  rw [Nat.add_zero, Nat.add_zero]

/-- Helper: `Z.lt (Z.ofNat a) (Z.ofNat b) ↔ a < b`. -/
theorem z_ofNat_lt_iff (a b : Nat) : Z.lt (Z.ofNat a) (Z.ofNat b) ↔ a < b := by
  unfold Z.lt Z.ofNat; dsimp only
  rw [Nat.add_zero, Nat.add_zero]

/-- For any harmonic Morse system, `m1 + m2 = N_real` and `m2 - m1 = d_top`. -/
theorem harmonic_saddle_reduction (S : HarmonicMorseSystem) :
    S.counts.m1 + S.counts.m2 = S.counts.total ∧
    Z.eq (Z.sub (Z.ofNat S.counts.m2) (Z.ofNat S.counts.m1)) S.d_top := by
  constructor
  · unfold MorseCounts.total
    rw [S.no_minima, S.no_maxima, Nat.zero_add, Nat.add_zero]
  · have h := S.index_law
    unfold MorseCounts.poincareHopfIndex at h
    rw [S.no_minima, S.no_maxima, Nat.zero_add, Nat.add_zero] at h
    exact h

/-- **Poincaré–Hopf Index-Lock Theorem (for `m1`)**:
    For every harmonic Morse system with total real critical points `N_real = m1 + m2`
    and topological degree `d_top = m2 - m1`,
    `N_real = 2 * m1 + d_top` holds identically in `Z`. -/
theorem poincare_hopf_index_lock_m1 (S : HarmonicMorseSystem) :
    Z.eq (Z.ofNat S.counts.total) (Z.add (Z.ofNat (2 * S.counts.m1)) S.d_top) := by
  have hred := harmonic_saddle_reduction S
  have htot : S.counts.total = S.counts.m1 + S.counts.m2 := Eq.symm hred.1
  have hind : Z.eq (Z.sub (Z.ofNat S.counts.m2) (Z.ofNat S.counts.m1)) S.d_top := hred.2
  rw [htot]
  unfold Z.eq Z.ofNat at hind ⊢; unfold Z.sub Z.add Z.neg at hind; unfold Z.add; dsimp only at hind ⊢
  rw [Nat.add_zero, Nat.zero_add] at hind
  rw [Nat.add_zero, Nat.zero_add]
  have h2m : 2 * S.counts.m1 = S.counts.m1 + S.counts.m1 := by
    rw [Nat.succ_mul, Nat.one_mul]
  rw [h2m]
  have hL : (S.counts.m1 + S.counts.m2) + S.d_top.n = S.counts.m1 + (S.counts.m2 + S.d_top.n) :=
    Nat.add_assoc _ _ _
  have hR : ((S.counts.m1 + S.counts.m1) + S.d_top.p) = S.counts.m1 + (S.d_top.p + S.counts.m1) := by
    rw [Nat.add_assoc, Nat.add_comm S.counts.m1 S.d_top.p]
  rw [hL, hR, hind]

/-- **Poincaré–Hopf Index-Lock Theorem (for `m2`)**:
    `2 * m2 = N_real + d_top` identically in `Z`. -/
theorem poincare_hopf_index_lock_m2 (S : HarmonicMorseSystem) :
    Z.eq (Z.ofNat (2 * S.counts.m2)) (Z.add (Z.ofNat S.counts.total) S.d_top) := by
  have hred := harmonic_saddle_reduction S
  have htot : S.counts.total = S.counts.m1 + S.counts.m2 := Eq.symm hred.1
  have hind : Z.eq (Z.sub (Z.ofNat S.counts.m2) (Z.ofNat S.counts.m1)) S.d_top := hred.2
  rw [htot]
  unfold Z.eq Z.ofNat at hind ⊢; unfold Z.sub Z.add Z.neg at hind; unfold Z.add; dsimp only at hind ⊢
  rw [Nat.add_zero, Nat.zero_add] at hind
  rw [Nat.add_zero, Nat.zero_add]
  have h2m : 2 * S.counts.m2 = S.counts.m2 + S.counts.m2 := by
    rw [Nat.succ_mul, Nat.one_mul]
  rw [h2m]
  have hL : (S.counts.m2 + S.counts.m2) + S.d_top.n = S.counts.m2 + (S.counts.m2 + S.d_top.n) :=
    Nat.add_assoc _ _ _
  have hR : (S.counts.m1 + S.counts.m2) + S.d_top.p = S.counts.m2 + (S.d_top.p + S.counts.m1) := by
    rw [Nat.add_comm S.counts.m1 S.counts.m2, Nat.add_assoc, Nat.add_comm S.counts.m1 S.d_top.p]
  rw [hL, hR, hind]

/-- Positive-degree specialization: when `d_top = +k`, `N_real = 2 * m1 + k` and `2 * m2 = N_real + k`. -/
theorem poincare_hopf_nonneg_deg (S : HarmonicMorseSystem) (k : Nat)
    (hk : Z.eq S.d_top (Z.ofNat k)) :
    S.counts.total = 2 * S.counts.m1 + k ∧ 2 * S.counts.m2 = S.counts.total + k := by
  constructor
  · apply nat_eq_of_z_ofNat_eq
    apply Z.eq_trans (poincare_hopf_index_lock_m1 S)
    apply Z.eq_trans (Z.add_congr (Z.eq_refl _) hk)
    exact Z.eq_symm (z_ofNat_add (2 * S.counts.m1) k)
  · apply nat_eq_of_z_ofNat_eq
    apply Z.eq_trans (poincare_hopf_index_lock_m2 S)
    apply Z.eq_trans (Z.add_congr (Z.eq_refl _) hk)
    exact Z.eq_symm (z_ofNat_add S.counts.total k)

/-- Negative-degree specialization: when `d_top = -k`, `N_real + k = 2 * m1` and `2 * m2 + k = N_real`. -/
theorem poincare_hopf_neg_deg (S : HarmonicMorseSystem) (k : Nat)
    (hk : Z.eq S.d_top (Z.negOfNat k)) :
    S.counts.total + k = 2 * S.counts.m1 ∧ 2 * S.counts.m2 + k = S.counts.total := by
  constructor
  · have h1 := Z.eq_trans (poincare_hopf_index_lock_m1 S) (Z.add_congr (Z.eq_refl _) hk)
    unfold Z.eq Z.ofNat Z.negOfNat Z.add at h1; dsimp only at h1
    rw [Nat.zero_add, Nat.add_zero] at h1
    exact h1
  · have h2 := Z.eq_trans (poincare_hopf_index_lock_m2 S) (Z.add_congr (Z.eq_refl _) hk)
    unfold Z.eq Z.ofNat Z.negOfNat Z.add at h2; dsimp only at h2
    rw [Nat.zero_add, Nat.add_zero] at h2
    exact h2

/-- **Sign-Flip Duality (`h ↦ -h`)**:
    Negating a harmonic potential swaps index-1 and index-2 saddles, negates `d_top`,
    and preserves `N_real`. -/
def HarmonicMorseSystem.negate (S : HarmonicMorseSystem) : HarmonicMorseSystem where
  counts := ⟨0, S.counts.m2, S.counts.m1, 0⟩
  d_top := Z.neg S.d_top
  no_minima := rfl
  no_maxima := rfl
  index_law := by
    have hred := (harmonic_saddle_reduction S).2
    unfold MorseCounts.poincareHopfIndex; dsimp only
    rw [Nat.zero_add, Nat.add_zero]
    have hneg : Z.eq (Z.sub (Z.ofNat S.counts.m1) (Z.ofNat S.counts.m2))
                     (Z.neg (Z.sub (Z.ofNat S.counts.m2) (Z.ofNat S.counts.m1))) := by
      unfold Z.eq Z.sub Z.add Z.neg Z.ofNat; dsimp only
      rw [Nat.add_zero, Nat.zero_add, Nat.add_zero, Nat.zero_add]
    exact Z.eq_trans hneg (Z.neg_congr hred)

theorem sign_flip_preserves_total (S : HarmonicMorseSystem) :
    S.negate.counts.total = S.counts.total := by
  have h1 := (harmonic_saddle_reduction S).1
  unfold HarmonicMorseSystem.negate; dsimp only
  show 0 + S.counts.m2 + S.counts.m1 + 0 = S.counts.total
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm, h1]

/-- **Monotone Equivalence at Fixed `d_top`**:
    For any two harmonic Morse systems with the same topological degree `d_top`,
    maximizing `N_real` is strictly equivalent to maximizing `m1` (and `m2`). -/
theorem poincare_hopf_monotone_le (S1 S2 : HarmonicMorseSystem)
    (hd : Z.eq S1.d_top S2.d_top) :
    S1.counts.total ≤ S2.counts.total ↔ S1.counts.m1 ≤ S2.counts.m1 := by
  have h1 := poincare_hopf_index_lock_m1 S1
  have h2 := poincare_hopf_index_lock_m1 S2
  constructor
  · intro hle
    have hz : Z.le (Z.add (Z.ofNat (2 * S1.counts.m1)) S1.d_top)
                   (Z.add (Z.ofNat (2 * S2.counts.m1)) S1.d_top) :=
      Z.le_congr h1 (Z.eq_trans h2 (Z.add_congr (Z.eq_refl _) (Z.eq_symm hd)))
        ((z_ofNat_le_iff _ _).mpr hle)
    have h2m : 2 * S1.counts.m1 ≤ 2 * S2.counts.m1 :=
      (z_ofNat_le_iff _ _).mp (Z.le_of_add_le_add_right hz)
    cases nat_le_total S1.counts.m1 S2.counts.m1 with
    | inl ok => exact ok
    | inr hgt =>
      cases Nat.lt_trichotomy S2.counts.m1 S1.counts.m1 with
      | inl hlt =>
        have hbad := nat_mul_lt_mul_of_pos_left hlt (Nat.zero_lt_succ 1)
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hbad h2m))
      | inr hrest =>
        cases hrest with
        | inl heq => rw [heq]; exact Nat.le_refl _
        | inr hlt2 => exact Nat.le_of_lt hlt2
  · intro hm1
    have h2m : Z.le (Z.ofNat (2 * S1.counts.m1)) (Z.ofNat (2 * S2.counts.m1)) :=
      (z_ofNat_le_iff _ _).mpr (nat_mul_le_mul_left hm1 2)
    have hz : Z.le (Z.add (Z.ofNat (2 * S1.counts.m1)) S1.d_top)
                   (Z.add (Z.ofNat (2 * S2.counts.m1)) S2.d_top) :=
      Z.le_congr (Z.eq_refl _) (Z.add_congr (Z.eq_refl _) hd) (Z.add_le_add_right h2m S1.d_top)
    exact (z_ofNat_le_iff _ _).mp (Z.le_congr (Z.eq_symm h1) (Z.eq_symm h2) hz)

theorem poincare_hopf_monotone_lt (S1 S2 : HarmonicMorseSystem)
    (hd : Z.eq S1.d_top S2.d_top) :
    S1.counts.total < S2.counts.total ↔ S1.counts.m1 < S2.counts.m1 := by
  have h1 := poincare_hopf_index_lock_m1 S1
  have h2 := poincare_hopf_index_lock_m1 S2
  constructor
  · intro hlt
    have hle := (poincare_hopf_monotone_le S1 S2 hd).mp (Nat.le_of_lt hlt)
    cases Nat.lt_trichotomy S1.counts.m1 S2.counts.m1 with
    | inl ok => exact ok
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have hback := (poincare_hopf_monotone_le S2 S1 (Z.eq_symm hd)).mpr (by rw [heq]; exact Nat.le_refl _)
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hback))
      | inr hgt =>
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt hle))
  · intro hlt
    have h2m : Z.lt (Z.ofNat (2 * S1.counts.m1)) (Z.ofNat (2 * S2.counts.m1)) :=
      (z_ofNat_lt_iff _ _).mpr (nat_mul_lt_mul_of_pos_left hlt (Nat.zero_lt_succ 1))
    have hz : Z.lt (Z.add (Z.ofNat (2 * S1.counts.m1)) S1.d_top)
                   (Z.add (Z.ofNat (2 * S2.counts.m1)) S2.d_top) :=
      Z.lt_congr (Z.eq_refl _) (Z.add_congr (Z.eq_refl _) hd) (Z.add_lt_add_right h2m S1.d_top)
    exact (z_ofNat_lt_iff _ _).mp (Z.lt_congr (Z.eq_symm h1) (Z.eq_symm h2) hz)

/-- Bézout bound on `m1` in terms of polynomial degree `d` (`N_real ≤ (d - 1)^3`). -/
def bezoutBound (d : Nat) : Nat := (d - 1) * (d - 1) * (d - 1)

theorem d5_bezout_eq_64 : bezoutBound 5 = 64 := rfl
theorem d6_bezout_eq_125 : bezoutBound 6 = 125 := rfl

theorem bezout_m1_bound (S : HarmonicMorseSystem) (d : Nat)
    (hbez : S.counts.total ≤ bezoutBound d) :
    Z.le (Z.add (Z.ofNat (2 * S.counts.m1)) S.d_top) (Z.ofNat (bezoutBound d)) :=
  Z.le_congr (poincare_hopf_index_lock_m1 S) (Z.eq_refl _) ((z_ofNat_le_iff _ _).mpr hbez)

/-! ## Exact Maxwell Counterexample Thresholds (`n = 10, 11, 12`) & Degree-6 Feasibility -/

/-- For `n` positive point charges with Poincaré–Hopf degree `d_top = n - 1`,
    beating Maxwell's `(n - 1)^2` bound (`N_real > (n - 1)^2`) is algebraically equivalent
    to `2 * m1 > (n - 1) * (n - 2)`. -/
theorem maxwell_threshold_equivalence (n m1 : Nat) (hn : 2 ≤ n) :
    (n - 1) * (n - 1) < 2 * m1 + (n - 1) ↔ (n - 1) * (n - 2) < 2 * m1 := by
  have hsub : n - 1 = (n - 2) + 1 := by
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero 1 hn)
    | succ k =>
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.le_of_succ_le_succ hn))
      | succ j => rfl
  have hmul : (n - 1) * (n - 1) = (n - 1) * (n - 2) + (n - 1) := by
    have h1 : (n - 1) * ((n - 2) + 1) = (n - 1) * (n - 2) + (n - 1) := Nat.mul_succ (n - 1) (n - 2)
    rw [← hsub] at h1
    exact h1
  rw [hmul]
  constructor
  · exact nat_lt_of_add_lt_add_right
  · intro h; exact nat_add_lt_add_right h (n - 1)

/-- Concrete exact Maxwell counterexample thresholds on `m1`:
    - `n = 10`: `m1 ≥ 37` (`N_real = 2*37 + 9 = 83 > 81 = 9^2`)
    - `n = 11`: `m1 ≥ 46` (`N_real = 2*46 + 10 = 102 > 100 = 10^2`)
    - `n = 12`: `m1 ≥ 56` (`N_real = 2*56 + 11 = 123 > 121 = 11^2`) -/
theorem maxwell_n10_threshold : 9 * 9 < 2 * 37 + 9 ∧ 2 * 36 + 9 ≤ 9 * 9 :=
  ⟨Nat.le_refl 82 |> fun _ => Nat.le_trans (Nat.le_refl 82) (Nat.le_succ 82), Nat.le_refl 81⟩

theorem maxwell_n11_threshold : 10 * 10 < 2 * 46 + 10 ∧ 2 * 45 + 10 ≤ 10 * 10 :=
  ⟨Nat.le_trans (Nat.le_refl 101) (Nat.le_succ 101), Nat.le_refl 100⟩

theorem maxwell_n12_threshold : 11 * 11 < 2 * 56 + 11 ∧ 2 * 55 + 11 ≤ 11 * 11 :=
  ⟨Nat.le_trans (Nat.le_refl 122) (Nat.le_succ 122), Nat.le_refl 121⟩

/-- **Degree-6 (`N = 125`) Icosahedral Bottleneck (`d_top = +11`) for `n = 12` (`m1 ≥ 56`)**:
    Requires `N_real ≥ 123`, leaving at most `2` non-real roots (`1` complex-conjugate pair)
    out of the Bézout ceiling `125`, and capping `m1 ≤ 57`. -/
theorem d6_n12_icosahedral_bottleneck (S : HarmonicMorseSystem)
    (hdeg : Z.eq S.d_top (Z.ofNat 11))
    (hm1 : 56 ≤ S.counts.m1)
    (hbez : S.counts.total ≤ bezoutBound 6) :
    123 ≤ S.counts.total ∧ bezoutBound 6 - S.counts.total ≤ 2 ∧ S.counts.m1 ≤ 57 := by
  have htot := (poincare_hopf_nonneg_deg S 11 hdeg).1
  have h123 : 123 ≤ S.counts.total := by
    rw [htot]
    exact nat_add_le_add_right (nat_mul_le_mul_left hm1 2) 11
  have hmargin : 125 - S.counts.total ≤ 2 := by
    cases nat_le_iff_exists_add h123 with
    | intro d hd =>
      have hsub : 125 - S.counts.total + S.counts.total = 125 := nat_sub_add_cancel hbez
      have hle : 125 - S.counts.total + 123 ≤ 2 + 123 := by
        have hstep : 125 - S.counts.total + 123 ≤ 125 - S.counts.total + S.counts.total :=
          nat_add_le_add_left h123 _
        rw [hsub] at hstep
        exact hstep
      exact nat_le_of_add_le_add_right hle
  have hmax : S.counts.m1 ≤ 57 := by
    have h2 : 2 * S.counts.m1 + 11 ≤ 125 := by rw [← htot]; exact hbez
    have h2' : 2 * S.counts.m1 ≤ 114 := nat_le_of_add_le_add_right h2
    cases nat_le_total S.counts.m1 57 with
    | inl ok => exact ok
    | inr hge =>
      cases Nat.lt_trichotomy 57 S.counts.m1 with
      | inl hgt =>
        have hbad : 116 ≤ 2 * S.counts.m1 := nat_mul_le_mul_left hgt 2
        exact False.elim (Nat.lt_irrefl 114 (Nat.lt_of_lt_of_le (Nat.le_trans (Nat.le_refl 115) (Nat.le_succ 115)) (Nat.le_trans hbad h2')))
      | inr hrest =>
        cases hrest with
        | inl heq => rw [← heq]; exact Nat.le_refl 57
        | inr hlt => exact Nat.le_of_lt hlt
  exact ⟨h123, hmargin, hmax⟩

/-- **Degree-6 `d_top = +1` Relaxation for `n = 12` (`m1 ≥ 56`)**:
    Requires only `N_real ≥ 113` (an exact `10`-root relaxation compared to `d_top = +11`),
    allowing `12` complex roots (`6` pairs) and `m1 ≤ 62`. -/
theorem d6_n12_deg_plus1_relaxation (S : HarmonicMorseSystem)
    (hdeg : Z.eq S.d_top (Z.ofNat 1))
    (hm1 : 56 ≤ S.counts.m1)
    (hbez : S.counts.total ≤ bezoutBound 6) :
    113 ≤ S.counts.total ∧ 123 - 113 = 10 ∧ S.counts.m1 ≤ 62 := by
  have htot := (poincare_hopf_nonneg_deg S 1 hdeg).1
  have h113 : 113 ≤ S.counts.total := by
    rw [htot]
    exact nat_add_le_add_right (nat_mul_le_mul_left hm1 2) 1
  have hmax : S.counts.m1 ≤ 62 := by
    have h2 : 2 * S.counts.m1 + 1 ≤ 125 := by rw [← htot]; exact hbez
    have h2' : 2 * S.counts.m1 ≤ 124 := nat_le_of_add_le_add_right h2
    cases nat_le_total S.counts.m1 62 with
    | inl ok => exact ok
    | inr _ =>
      cases Nat.lt_trichotomy 62 S.counts.m1 with
      | inl hgt =>
        have hbad : 126 ≤ 2 * S.counts.m1 := nat_mul_le_mul_left hgt 2
        exact False.elim (Nat.lt_irrefl 124 (Nat.lt_of_lt_of_le (Nat.le_trans (Nat.le_refl 125) (Nat.le_succ 125)) (Nat.le_trans hbad h2')))
      | inr hrest =>
        cases hrest with
        | inl heq => rw [← heq]; exact Nat.le_refl 62
        | inr hlt => exact Nat.le_of_lt hlt
  exact ⟨h113, rfl, hmax⟩

/-- **Degree-6 `d_top = -1` Relaxation for `n = 12` (`m1 ≥ 56`)**:
    Requires only `N_real ≥ 111` (an exact `12`-root relaxation compared to `d_top = +11`),
    allowing `14` complex roots (`7` pairs) and `m1 ≤ 63`. -/
theorem d6_n12_deg_minus1_relaxation (S : HarmonicMorseSystem)
    (hdeg : Z.eq S.d_top (Z.negOfNat 1))
    (hm1 : 56 ≤ S.counts.m1)
    (hbez : S.counts.total ≤ bezoutBound 6) :
    111 ≤ S.counts.total ∧ 123 - 111 = 12 ∧ S.counts.m1 ≤ 63 := by
  have htot := (poincare_hopf_neg_deg S 1 hdeg).1
  have h111 : 111 ≤ S.counts.total := by
    have h2 : 111 + 1 ≤ S.counts.total + 1 := by
      rw [htot]
      exact nat_mul_le_mul_left hm1 2
    exact nat_le_of_add_le_add_right h2
  have hmax : S.counts.m1 ≤ 63 := by
    have h2 : 2 * S.counts.m1 ≤ 126 := by
      rw [← htot]
      exact nat_add_le_add_right hbez 1
    cases nat_le_total S.counts.m1 63 with
    | inl ok => exact ok
    | inr _ =>
      cases Nat.lt_trichotomy 63 S.counts.m1 with
      | inl hgt =>
        have hbad : 128 ≤ 2 * S.counts.m1 := nat_mul_le_mul_left hgt 2
        exact False.elim (Nat.lt_irrefl 126 (Nat.lt_of_lt_of_le (Nat.le_trans (Nat.le_refl 127) (Nat.le_succ 127)) (Nat.le_trans hbad h2)))
      | inr hrest =>
        cases hrest with
        | inl heq => rw [← heq]; exact Nat.le_refl 63
        | inr hlt => exact Nat.le_of_lt hlt
  exact ⟨h111, rfl, hmax⟩

/-- **Degree-6 `n = 11` (`m1 ≥ 46`) Feasibility Thresholds**:
    `d_top = +11 ⇒ N_real ≥ 103`; `d_top = +1 ⇒ N_real ≥ 93`; `d_top = -1 ⇒ N_real ≥ 91`. -/
theorem d6_n11_icosahedral_threshold (S : HarmonicMorseSystem)
    (hdeg : Z.eq S.d_top (Z.ofNat 11)) (hm1 : 46 ≤ S.counts.m1) :
    103 ≤ S.counts.total := by
  rw [(poincare_hopf_nonneg_deg S 11 hdeg).1]
  exact nat_add_le_add_right (nat_mul_le_mul_left hm1 2) 11

theorem d6_n11_deg_plus1_threshold (S : HarmonicMorseSystem)
    (hdeg : Z.eq S.d_top (Z.ofNat 1)) (hm1 : 46 ≤ S.counts.m1) :
    93 ≤ S.counts.total := by
  rw [(poincare_hopf_nonneg_deg S 1 hdeg).1]
  exact nat_add_le_add_right (nat_mul_le_mul_left hm1 2) 1

theorem d6_n11_deg_minus1_threshold (S : HarmonicMorseSystem)
    (hdeg : Z.eq S.d_top (Z.negOfNat 1)) (hm1 : 46 ≤ S.counts.m1) :
    91 ≤ S.counts.total := by
  have h2 : 91 + 1 ≤ S.counts.total + 1 := by
    rw [(poincare_hopf_neg_deg S 1 hdeg).1]
    exact nat_mul_le_mul_left hm1 2
  exact nat_le_of_add_le_add_right h2

/-- **Kintali Degree-6 Reference (`d_top = +1`, `N_real = 83`)**:
    Uniquely determines `m1 = 41` and `m2 = 42`. -/
theorem d6_kintali_reference_counts (S : HarmonicMorseSystem)
    (hdeg : Z.eq S.d_top (Z.ofNat 1))
    (hN : S.counts.total = 83) :
    S.counts.m1 = 41 ∧ S.counts.m2 = 42 := by
  have h := poincare_hopf_nonneg_deg S 1 hdeg
  have h1 : 2 * S.counts.m1 + 1 = 83 := Eq.trans (Eq.symm h.1) hN
  have h1' : 2 * S.counts.m1 = 82 := nat_add_right_cancel h1
  have hm1 : S.counts.m1 = 41 := by
    apply nat_mul_right_cancel (c := 2) (Nat.zero_lt_succ 1)
    rw [Nat.mul_comm S.counts.m1 2, h1']
  have h2 : 2 * S.counts.m2 = 84 := by rw [h.2, hN]
  have hm2 : S.counts.m2 = 42 := by
    apply nat_mul_right_cancel (c := 2) (Nat.zero_lt_succ 1)
    rw [Nat.mul_comm S.counts.m2 2, h2]
  exact ⟨hm1, hm2⟩

/-- **Parity Refinement of the Icosahedral Bottleneck (`d = 6`, `d_top = +11`, `m1 ≥ 56`)**:
    Since `N_real = 2 * m1 + 11` is odd and `bezoutBound 6 = 125` is odd, the non-real
    complex root margin `125 - N_real` is even and `≤ 2`, hence strictly `0` or `2`
    (at most `1` complex-conjugate pair!). -/
theorem d6_n12_icosahedral_margin_parity (S : HarmonicMorseSystem)
    (hdeg : Z.eq S.d_top (Z.ofNat 11))
    (hm1 : 56 ≤ S.counts.m1)
    (hbez : S.counts.total ≤ bezoutBound 6) :
    bezoutBound 6 - S.counts.total = 0 ∨ bezoutBound 6 - S.counts.total = 2 := by
  have hb := d6_n12_icosahedral_bottleneck S hdeg hm1 hbez
  have htot := (poincare_hopf_nonneg_deg S 11 hdeg).1
  cases Nat.lt_trichotomy S.counts.m1 57 with
  | inl hlt =>
    have h56 : S.counts.m1 = 56 := Nat.le_antisymm (nat_le_of_succ_le_succ hlt) hm1
    have hN : S.counts.total = 123 := by rw [htot, h56]
    right; rw [hN]; rfl
  | inr hrest =>
    cases hrest with
    | inl h57 =>
      have hN : S.counts.total = 125 := by rw [htot, h57]
      left; rw [hN]; rfl
    | inr hgt =>
      exact False.elim (Nat.lt_irrefl 57 (Nat.lt_of_lt_of_le hgt hb.2.2))

end HarmonicPoincareHopf
