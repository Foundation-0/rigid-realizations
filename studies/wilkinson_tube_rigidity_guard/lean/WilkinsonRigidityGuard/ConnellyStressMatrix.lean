/-
  ConnellyStressMatrix.lean
  Pure-Init Lean 4.36.0 (`axioms ⊆ {propext}`) formalization of Connelly equilibrium
  stress matrices:
    1. Exact stress matrix construction `stressMatrixOfWeights` from symmetric edge
       stresses `w i j = w j i` (with `w i i = 0`).
    2. Unconditional constant-vector kernel invariance: `Ω * 1 = 0` for ALL `n` and `w`.
    3. Exact equilibrium-implies-trivial-kernel theorems (2D & 3D):
       `∑_j w i j * (p_i - p_j) = 0 → Ω * P = 0`, proving EVERY affine map
       `u_i = c0 + cx * x_i + cy * y_i (+ cz * z_i)` lies in `ker Ω`, AND
       `det n Ω = 0` identically for all `n ≥ 1`!
    4. Exact block-congruence quadratic-form reduction `x^T (V S V^T) x = (V^T x)^T S (V^T x)`
       and negative-witness inheritance (`v^T S v < 0 → (0, v)^T Ω(S) (0, v) = v^T S v < 0`),
       formally certifying the reduced `m x m` block PSD / Rayleigh witness reduction in
       our Two-Tier Adaptive Connelly Stress-Matrix Guard!
-/

import WilkinsonRigidityGuard.ExactDet

namespace WilkinsonRigidityGuard

/-- Connelly stress matrix `Ω(w)` built from symmetric edge weights `w` (`w i i = 0`):
    `Ω_{ij} = -w_{ij}` for `i ≠ j`, and `Ω_{ii} = ∑_j w_{ij}`. -/
def stressMatrixOfWeights {n : Nat} (w : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => if i = j then finSum n (fun k => w i k) else -w i j

/-- Symmetry of `Ω(w)` whenever `w` is symmetric. -/
theorem stressMatrix_symm {n : Nat} (w : Fin n → Fin n → Int)
    (hsym : ∀ i j, w i j = w j i) (i j : Fin n) :
    stressMatrixOfWeights w i j = stressMatrixOfWeights w j i := by
  unfold stressMatrixOfWeights
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := fun heq => h heq.symm
    simp [h, hji, hsym i j]

/-- Key telescoping lemma: for ANY vector `u : Fin n → Int` and `w i i = 0`,
    `(Ω(w) * u)_i = ∑_j w_{ij} * (u_i - u_j)`. -/
theorem stressMatrix_mul_vec_eq_diff_sum {n : Nat}
    (w : Fin n → Fin n → Int) (hdiag : ∀ i, w i i = 0)
    (u : Fin n → Int) (i : Fin n) :
    matVec (stressMatrixOfWeights w) u i =
    finSum n (fun j => w i j * (u i - u j)) := by
  unfold matVec stressMatrixOfWeights
  have hdiag_split :
      finSum n (fun j => (if i = j then finSum n (fun k => w i k) else -w i j) * u j) =
      finSum n (fun j => (if i = j then (1 : Int) else 0) * (finSum n (fun k => w i k) * u j))
      + finSum n (fun j => if i = j then (0 : Int) else -(w i j * u j)) := by
    rw [← finSum_add]
    apply finSum_congr
    intro j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Int.neg_mul]
  rw [hdiag_split, finSum_delta]
  have hsecond :
      finSum n (fun j => if i = j then (0 : Int) else -(w i j * u j)) =
      finSum n (fun j => -(w i j * u j)) := by
    apply finSum_congr
    intro j
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp [hij]
  rw [hsecond, ← finSum_mul_right, ← finSum_add]
  apply finSum_congr
  intro j
  rw [Int.mul_sub, Int.sub_eq_add_neg]

/-- UNCONDITIONAL CONSTANT-VECTOR KERNEL INVARIANCE:
    `Ω(w) * 1 = 0` identically for ALL `n : Nat` and ALL edge weights `w` (`w i i = 0`). -/
theorem stressMatrix_constant_kernel {n : Nat}
    (w : Fin n → Fin n → Int) (hdiag : ∀ i, w i i = 0) (i : Fin n) :
    matVec (stressMatrixOfWeights w) (fun _ => 1) i = 0 := by
  rw [stressMatrix_mul_vec_eq_diff_sum w hdiag]
  rw [finSum_congr (g := fun _ => 0)]
  · exact finSum_zero n
  · intro j; simp

/-- Every stress matrix with `n ≥ 1` has `det n (Ω(w)) = 0` identically (because `1 ∈ ker Ω`). -/
theorem stressMatrix_det_zero {n : Nat} (hn : n ≥ 1)
    (w : Fin n → Fin n → Int) (hdiag : ∀ i, w i i = 0) :
    det n (stressMatrixOfWeights w) = 0 := by
  have h0lt : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_one) hn
  apply det_eq_zero_of_col_nullvec (stressMatrixOfWeights w) (fun _ => 1) ⟨0, h0lt⟩ (by decide)
  exact stressMatrix_constant_kernel w hdiag

/-- Coordinate equilibrium condition `∑_j w_{ij} * (p_i - p_j) = 0` implies `Ω(w) * p = 0`. -/
theorem stressMatrix_coord_kernel {n : Nat}
    (w : Fin n → Fin n → Int) (hdiag : ∀ i, w i i = 0)
    (coord : Fin n → Int)
    (heq : ∀ i, finSum n (fun j => w i j * (coord i - coord j)) = 0) :
    ∀ i, matVec (stressMatrixOfWeights w) coord i = 0 := by
  intro i
  rw [stressMatrix_mul_vec_eq_diff_sum w hdiag coord i]
  exact heq i

/-- UNIVERSAL CONNELLY 2D AFFINE KERNEL THEOREM:
    If `w` is an exact equilibrium stress on planar framework `(px, py)`,
    then EVERY affine function `u_i = c0 + cx * px_i + cy * py_i` lies in `ker Ω(w)`. -/
theorem connelly_equilibrium_implies_affine_kernel_2d {n : Nat}
    (w : Fin n → Fin n → Int) (hdiag : ∀ i, w i i = 0)
    (px py : Fin n → Int)
    (heqx : ∀ i, finSum n (fun j => w i j * (px i - px j)) = 0)
    (heqy : ∀ i, finSum n (fun j => w i j * (py i - py j)) = 0)
    (c0 cx cy : Int) (i : Fin n) :
    matVec (stressMatrixOfWeights w) (fun j => c0 + cx * px j + cy * py j) i = 0 := by
  rw [stressMatrix_mul_vec_eq_diff_sum w hdiag]
  have hlin :
      finSum n (fun j => w i j * ((c0 + cx * px i + cy * py i) - (c0 + cx * px j + cy * py j))) =
      cx * finSum n (fun j => w i j * (px i - px j))
      + cy * finSum n (fun j => w i j * (py i - py j)) := by
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    apply finSum_congr
    intro j
    let env : Nat → Int := fun idx =>
      match idx with
      | 0 => w i j | 1 => c0 | 2 => cx | 3 => cy
      | 4 => px i | 5 => px j | 6 => py i | _ => py j
    let vw := PExpr.var 0; let vc0 := PExpr.var 1; let vcx := PExpr.var 2; let vcy := PExpr.var 3
    let vxi := PExpr.var 4; let vxj := PExpr.var 5; let vyi := PExpr.var 6; let vyj := PExpr.var 7
    exact evalExpr_eq_of_normExpr_eq env
      (vw * ((vc0 + vcx * vxi + vcy * vyi) - (vc0 + vcx * vxj + vcy * vyj)))
      (vcx * (vw * (vxi - vxj)) + vcy * (vw * (vyi - vyj))) rfl
  rw [hlin, heqx i, heqy i]
  simp

/-- UNIVERSAL CONNELLY 3D AFFINE KERNEL THEOREM:
    If `w` is an exact equilibrium stress on 3D framework `(px, py, pz)`,
    then EVERY 3D affine function `u_i = c0 + cx * px_i + cy * py_i + cz * pz_i`
    lies in `ker Ω(w)` (giving the universal `d + 1 = 4`-dimensional trivial kernel!). -/
theorem connelly_equilibrium_implies_affine_kernel_3d {n : Nat}
    (w : Fin n → Fin n → Int) (hdiag : ∀ i, w i i = 0)
    (px py pz : Fin n → Int)
    (heqx : ∀ i, finSum n (fun j => w i j * (px i - px j)) = 0)
    (heqy : ∀ i, finSum n (fun j => w i j * (py i - py j)) = 0)
    (heqz : ∀ i, finSum n (fun j => w i j * (pz i - pz j)) = 0)
    (c0 cx cy cz : Int) (i : Fin n) :
    matVec (stressMatrixOfWeights w) (fun j => c0 + cx * px j + cy * py j + cz * pz j) i = 0 := by
  rw [stressMatrix_mul_vec_eq_diff_sum w hdiag]
  have hlin :
      finSum n (fun j =>
        w i j * ((c0 + cx * px i + cy * py i + cz * pz i) -
                 (c0 + cx * px j + cy * py j + cz * pz j))) =
      cx * finSum n (fun j => w i j * (px i - px j))
      + cy * finSum n (fun j => w i j * (py i - py j))
      + cz * finSum n (fun j => w i j * (pz i - pz j)) := by
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_add]
    apply finSum_congr
    intro j
    let env : Nat → Int := fun idx =>
      match idx with
      | 0 => w i j | 1 => c0 | 2 => cx | 3 => cy | 4 => cz
      | 5 => px i | 6 => px j | 7 => py i | 8 => py j | 9 => pz i | _ => pz j
    let vw := PExpr.var 0; let vc0 := PExpr.var 1; let vcx := PExpr.var 2
    let vcy := PExpr.var 3; let vcz := PExpr.var 4
    let vxi := PExpr.var 5; let vxj := PExpr.var 6
    let vyi := PExpr.var 7; let vyj := PExpr.var 8
    let vzi := PExpr.var 9; let vzj := PExpr.var 10
    exact evalExpr_eq_of_normExpr_eq env
      (vw * ((vc0 + vcx * vxi + vcy * vyi + vcz * vzi) - (vc0 + vcx * vxj + vcy * vyj + vcz * vzj)))
      (vcx * (vw * (vxi - vxj)) + vcy * (vw * (vyi - vyj)) + vcz * (vw * (vzi - vzj))) rfl
  rw [hlin, heqx i, heqy i, heqz i]
  simp

/-! ### Exact Quadratic-Form Congruence Reduction `x^T (V S V^T) x = (V^T x)^T S (V^T x)` -/

/-- Exact quadratic form `x^T M x = ∑_i ∑_j x_i M_{ij} x_j`. -/
def quadForm {n : Nat} (M : Fin n → Fin n → Int) (x : Fin n → Int) : Int :=
  finSum n (fun i => x i * matVec M x i)

/-- Congruence matrix `Ω(V, S) = V * S * V^T` of dimension `n x n` from `V : n x m` and `S : m x m`. -/
def congruenceMatrix {n m : Nat} (V : Fin n → Fin m → Int) (S : Fin m → Fin m → Int) :
    Fin n → Fin n → Int :=
  fun i j => finSum m (fun a => finSum m (fun b => V i a * S a b * V j b))

/-- Exact transpose matrix-vector product `(V^T x)_a = ∑_i V_{i, a} * x_i`. -/
def matTransposeVec {n m : Nat} (V : Fin n → Fin m → Int) (x : Fin n → Int) : Fin m → Int :=
  fun a => finSum n (fun i => V i a * x i)

/-- UNIVERSAL QUADRATIC-FORM CONGRUENCE REDUCTION THEOREM:
    For ANY `V : n x m`, ANY `S : m x m`, and ANY `x : Fin n → Int`,
    `x^T (V S V^T) x = (V^T x)^T S (V^T x)` identically over `Int`! -/
theorem quadForm_congruence_reduction {n m : Nat}
    (V : Fin n → Fin m → Int) (S : Fin m → Fin m → Int) (x : Fin n → Int) :
    quadForm (congruenceMatrix V S) x = quadForm S (matTransposeVec V x) := by
  unfold quadForm matVec congruenceMatrix matTransposeVec
  have hlhs :
      finSum n (fun i => x i * finSum n (fun j =>
        finSum m (fun a => finSum m (fun b => V i a * S a b * V j b)) * x j)) =
      finSum n (fun i => finSum n (fun j => finSum m (fun a => finSum m (fun b =>
        (V i a * x i) * (S a b * (V j b * x j)))))) := by
    apply finSum_congr; intro i
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    rw [← finSum_mul_right, ← finSum_mul_left]
    apply finSum_congr; intro a
    rw [← finSum_mul_right, ← finSum_mul_left]
    apply finSum_congr; intro b
    simp only [Int.mul_left_comm, Int.mul_comm]
  have hrhs :
      finSum m (fun a => finSum n (fun i => V i a * x i) *
        finSum m (fun b => S a b * finSum n (fun j => V j b * x j))) =
      finSum m (fun a => finSum m (fun b => finSum n (fun i => finSum n (fun j =>
        (V i a * x i) * (S a b * (V j b * x j)))))) := by
    apply finSum_congr; intro a
    rw [← finSum_mul_left]
    apply finSum_congr; intro b
    rw [← finSum_mul_left, ← finSum_mul_right]
    apply finSum_congr; intro i
    rw [← finSum_mul_left]
  rw [hlhs, hrhs]
  have s1 :
      finSum n (fun i => finSum n (fun j => finSum m (fun a => finSum m (fun b =>
        (V i a * x i) * (S a b * (V j b * x j)))))) =
      finSum n (fun i => finSum m (fun a => finSum n (fun j => finSum m (fun b =>
        (V i a * x i) * (S a b * (V j b * x j)))))) := by
    apply finSum_congr; intro i
    exact finSum_comm n m _
  rw [s1, finSum_comm n m]
  apply finSum_congr; intro a
  have s2 :
      finSum n (fun i => finSum n (fun j => finSum m (fun b =>
        (V i a * x i) * (S a b * (V j b * x j))))) =
      finSum n (fun i => finSum m (fun b => finSum n (fun j =>
        (V i a * x i) * (S a b * (V j b * x j))))) := by
    apply finSum_congr; intro i
    exact finSum_comm n m _
  rw [s2, finSum_comm n m]

/-- PSD SUFFICIENCY COROLLARY:
    If the reduced `m x m` stress block `S` is PSD (`∀ y, y^T S y ≥ 0`),
    then the full `n x n` Connelly stress matrix `Ω = V S V^T` is PSD (`∀ x, x^T Ω x ≥ 0`)! -/
theorem connelly_omega_psd_of_reduced_psd {n m : Nat}
    (V : Fin n → Fin m → Int) (S : Fin m → Fin m → Int)
    (hS : ∀ y : Fin m → Int, quadForm S y ≥ 0) :
    ∀ x : Fin n → Int, quadForm (congruenceMatrix V S) x ≥ 0 := by
  intro x
  rw [quadForm_congruence_reduction]
  exact hS (matTransposeVec V x)

private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → Int) :
    finSum m f = finSum n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem finSum_add_split :
    ∀ (p q : Nat) (f : Fin (p + q) → Int),
      finSum (p + q) f =
      finSum p (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) +
      finSum q (fun j => f ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩)
  | 0, q, f => by
    simp only [finSum, Int.zero_add]
    rw [finSum_cast (Nat.zero_add q) f]
    apply finSum_congr
    intro j
    exact congrArg f (Fin.ext (Nat.zero_add j.val).symm)
  | p + 1, q, f => by
    have hsucc : (p + 1) + q = (p + q) + 1 := Nat.succ_add p q
    have h1 : finSum ((p + 1) + q) f =
              f ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (Nat.le_add_right (p + 1) q)⟩ +
              finSum (p + q) (fun i => f ⟨i.val + 1, by
                rw [hsucc]; exact Nat.succ_lt_succ i.isLt⟩) := by
      rw [finSum_cast hsucc f]
      simp only [finSum]
      rfl
    rw [h1, finSum_add_split p q (fun i => f ⟨i.val + 1, by rw [hsucc]; exact Nat.succ_lt_succ i.isLt⟩)]
    have hp : finSum (p + 1) (fun i : Fin (p + 1) =>
                f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (p + 1) q)⟩) =
              f ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (Nat.le_add_right (p + 1) q)⟩ +
              finSum p (fun i : Fin p =>
                f ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (Nat.le_add_right (p + 1) q)⟩) := rfl
    rw [hp, Int.add_assoc]
    congr 1
    congr 1
    apply finSum_congr; intro j
    have heq : (⟨(p + j.val) + 1, by rw [hsucc]; exact Nat.succ_lt_succ (Nat.add_lt_add_left j.isLt p)⟩ : Fin ((p + 1) + q)) =
               ⟨(p + 1) + j.val, Nat.add_lt_add_left j.isLt (p + 1)⟩ :=
      Fin.ext (Nat.succ_add p j.val).symm
    exact congrArg f heq

/-- NEGATIVE-WITNESS INHERITANCE COROLLARY:
    If the bottom block of `V` is the identity `I_m` (as in `V = [-C^T; I_m]`)
    and `y^T S y < 0`, then extending `y` by zero on the simplex (`x = (0, y)`) yields
    `x^T Ω x = y^T S y < 0`, certifying that full `Ω` is strictly indefinite! -/
theorem connelly_negative_witness_inheritance {k m : Nat}
    (V : Fin (k + m) → Fin m → Int) (S : Fin m → Fin m → Int)
    (hI : ∀ (r c : Fin m), V ⟨k + r.val, Nat.add_lt_add_left r.isLt k⟩ c = if r = c then 1 else 0)
    (y : Fin m → Int) (hneg : quadForm S y < 0) :
    let x : Fin (k + m) → Int := fun i =>
      if h : i.val < k then 0
      else y ⟨i.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩
    quadForm (congruenceMatrix V S) x < 0 := by
  intro x
  rw [quadForm_congruence_reduction]
  have hvec : ∀ a : Fin m, matTransposeVec V x a = y a := by
    intro a
    unfold matTransposeVec
    rw [finSum_add_split k m]
    have hzero : finSum k (fun i : Fin k =>
        V ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k m)⟩ a *
        x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k m)⟩) = 0 := by
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero k
      · intro i
        have hlt : i.val < k := i.isLt
        simp [x, hlt]
    rw [hzero, Int.zero_add]
    have hlast :
        finSum m (fun j : Fin m =>
          V ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ a *
          x ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) =
        finSum m (fun j : Fin m => (if a = j then (1 : Int) else 0) * y j) := by
      apply finSum_congr
      intro j
      rw [hI j a]
      have hge : ¬ (k + j.val < k) := Nat.not_lt.mpr (Nat.le_add_right k j.val)
      have hsub : (⟨k + j.val - k,
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (Nat.add_lt_add_left j.isLt k)⟩ : Fin m) = j :=
        Fin.ext (Nat.add_sub_cancel_left k j.val)
      simp only [x, hge, ↓reduceDIte, hsub]
      by_cases hja : j = a
      · subst hja; simp
      · have haj : a ≠ j := fun h => hja h.symm
        simp [hja, haj]
    rw [hlast, finSum_delta]
  have hq : quadForm S (matTransposeVec V x) = quadForm S y := by
    unfold quadForm matVec
    apply finSum_congr; intro i
    rw [hvec i]
    congr 1
    apply finSum_congr; intro j
    rw [hvec j]
  rw [hq]
  exact hneg

end WilkinsonRigidityGuard
