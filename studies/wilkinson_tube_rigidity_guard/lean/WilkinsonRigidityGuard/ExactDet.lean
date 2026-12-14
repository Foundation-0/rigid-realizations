/-
  ExactDet.lean
  Pure-Init Lean 4.36.0 (`axioms ⊆ {propext}`) universal n x n exact integer determinant
  (`det`) defined by Laplace cofactor expansion, proving:
    - column zero, scaling, additivity, adjacent-swap skew-symmetry,
    - general column-swap skew-symmetry (`det_swap_cols`),
    - duplicate-column vanishing (`det_col_dup`),
    - elementary column operation invariance (`det_col_add_mul`),
    - universal null-vector singularity theorem (`det_eq_zero_of_col_nullvec`):
      for ANY n : Nat, ANY A : Fin n → Fin n → Int, and ANY non-zero q : Fin n → Int,
      A * q = 0 → det n A = 0!
-/

import WilkinsonRigidityGuard.WilkinsonTubeGuard

namespace WilkinsonRigidityGuard

/-- Alternating cofactor sign `(-1)^j` defined by pure structural recursion. -/
def altSign : Nat → Int
  | 0 => 1
  | j + 1 => -altSign j

theorem altSign_succ (j : Nat) : altSign (j + 1) = -altSign j := rfl

theorem altSign_zero : altSign 0 = 1 := rfl

/-- Pure-Init order-preserving injection `Fin n → Fin (n + 1)` skipping `c`. -/
def skipFin {n : Nat} (c : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.castSucc < c then j.castSucc else j.succ

/-- Minor matrix deleting row `0` and column `c`. -/
def delCol {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) (c : Fin (n + 1)) :
    Fin n → Fin n → Int :=
  fun i j => A i.succ (skipFin c j)

/-- Exact integer determinant of an `n x n` matrix by Laplace expansion along row 0. -/
def det : (n : Nat) → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, A => finSum (n + 1) (fun c => altSign c.val * A ⟨0, Nat.zero_lt_succ n⟩ c * det n (delCol A c))

theorem det_congr {n : Nat} {A B : Fin n → Fin n → Int} (h : ∀ i j, A i j = B i j) :
    det n A = det n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [det]
    apply finSum_congr
    intro c
    rw [h ⟨0, Nat.zero_lt_succ n⟩ c]
    congr 1
    exact ih (fun i j => h i.succ (skipFin c j))

/-- Replace column `k` of `A` by `col`. -/
def setCol {n : Nat} (A : Fin n → Fin n → Int) (k : Fin n) (col : Fin n → Int) :
    Fin n → Fin n → Int :=
  fun i j => if j = k then col i else A i j

private theorem skipFin_injective {n : Nat} {c : Fin (n + 1)} {i j : Fin n}
    (h : skipFin c i = skipFin c j) : i = j := by
  unfold skipFin at h
  split at h <;> split at h
  · have hv : i.castSucc.val = j.castSucc.val := congrArg Fin.val h
    exact Fin.ext hv
  · rename_i hlt hge
    have hv : i.val = j.val + 1 := congrArg Fin.val h
    have hle : c.val ≤ j.val := Nat.le_of_not_lt hge
    have hlt2 : j.val + 1 < c.val := hv ▸ hlt
    have hcontr : c.val < c.val := Nat.lt_of_le_of_lt hle (Nat.lt_trans (Nat.lt_succ_self j.val) hlt2)
    exact absurd hcontr (Nat.lt_irrefl c.val)
  · rename_i hge hlt
    have hv : i.val + 1 = j.val := congrArg Fin.val h
    have hle : c.val ≤ i.val := Nat.le_of_not_lt hge
    have hlt2 : i.val + 1 < c.val := hv ▸ hlt
    have hcontr : c.val < c.val := Nat.lt_of_le_of_lt hle (Nat.lt_trans (Nat.lt_succ_self i.val) hlt2)
    exact absurd hcontr (Nat.lt_irrefl c.val)
  · exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))

private theorem succAbove_ne_self {n : Nat} (c : Fin (n + 1)) (j : Fin n) :
    skipFin c j ≠ c := by
  unfold skipFin
  split
  · rename_i hlt
    intro heq
    have hv : j.val = c.val := congrArg Fin.val heq
    have hltv : j.val < c.val := hlt
    rw [hv] at hltv
    exact Nat.lt_irrefl c.val hltv
  · rename_i hge
    intro heq
    have hv : j.val + 1 = c.val := congrArg Fin.val heq
    have hle : c.val ≤ j.val := Nat.le_of_not_lt hge
    have hlt : c.val < j.val + 1 := Nat.lt_succ_of_le hle
    rw [hv] at hlt
    exact Nat.lt_irrefl c.val hlt

/-- Preimage of `k ≠ c` under `skipFin c`. -/
private def preSuccAbove {n : Nat} (c k : Fin (n + 1)) (h : k ≠ c) : Fin n :=
  if hlt : k.val < c.val then
    ⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ c.isLt)⟩
  else
    ⟨k.val - 1,
      nat_pred_lt_of_lt_succ
        (Nat.lt_of_le_of_lt (Nat.zero_le c.val)
          (nat_lt_of_not_lt_of_ne hlt (fun heq => h (Fin.ext heq))))
        k.isLt⟩

private theorem succAbove_preSuccAbove {n : Nat} (c k : Fin (n + 1)) (h : k ≠ c) :
    skipFin c (preSuccAbove c k h) = k := by
  unfold preSuccAbove skipFin
  split
  · rename_i hlt
    have hlt2 : (⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ c.isLt)⟩ : Fin n).castSucc < c :=
      hlt
    simp only [hlt2, ↓reduceIte]
    exact Fin.ext rfl
  · rename_i hge
    have hgt : c.val < k.val :=
      nat_lt_of_not_lt_of_ne hge (fun heq => h (Fin.ext heq))
    have hpos : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le c.val) hgt
    have hkle : c.val ≤ k.val - 1 := Nat.le_sub_one_of_lt hgt
    have hnotlt : ¬ ((⟨k.val - 1, nat_pred_lt_of_lt_succ hpos k.isLt⟩ : Fin n).castSucc < c) :=
      Nat.not_lt.mpr hkle
    simp only [hnotlt, ↓reduceIte]
    apply Fin.ext
    exact nat_pred_add_one hpos

private theorem succAbove_eq_iff {n : Nat} (c k : Fin (n + 1)) (h : k ≠ c) (j : Fin n) :
    skipFin c j = k ↔ j = preSuccAbove c k h := by
  constructor
  · intro heq
    have h2 : skipFin c j = skipFin c (preSuccAbove c k h) := by
      rw [heq, succAbove_preSuccAbove]
    exact skipFin_injective h2
  · intro heq
    rw [heq, succAbove_preSuccAbove]

/-- If column `k` is identically zero, then `det n A = 0`. -/
theorem det_col_zero {n : Nat} (A : Fin n → Fin n → Int) (k : Fin n)
    (hk : ∀ i, A i k = 0) : det n A = 0 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [det]
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero (n + 1)
    · intro c
      by_cases hck : c = k
      · subst hck
        rw [hk ⟨0, Nat.zero_lt_succ n⟩, Int.mul_zero, Int.zero_mul]
      · have hkn : k ≠ c := fun h => hck h.symm
        have hdel : det n (delCol A c) = 0 := by
          apply ih (delCol A c) (preSuccAbove c k hkn)
          intro i
          unfold delCol
          rw [succAbove_preSuccAbove]
          exact hk i.succ
        simp [hdel]

/-- Scaling column `k` by `s` multiplies `det` by `s`. -/
theorem det_col_scale {n : Nat} (A : Fin n → Fin n → Int) (k : Fin n) (s : Int) :
    det n (setCol A k (fun i => s * A i k)) = s * det n A := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [det, ← finSum_mul_left]
    apply finSum_congr
    intro c
    by_cases hck : c = k
    · subst hck
      have h0 : setCol A c (fun i => s * A i c) ⟨0, Nat.zero_lt_succ n⟩ c =
                s * A ⟨0, Nat.zero_lt_succ n⟩ c := by simp [setCol]
      have hdel : det n (delCol (setCol A c (fun i => s * A i c)) c) = det n (delCol A c) := by
        apply det_congr
        intro i j
        unfold delCol setCol
        have hne : skipFin c j ≠ c := succAbove_ne_self c j
        simp [hne]
      rw [h0, hdel]
      simp only [Int.mul_assoc, Int.mul_comm]
    · have hkn : k ≠ c := fun h => hck h.symm
      have h0 : setCol A k (fun i => s * A i k) ⟨0, Nat.zero_lt_succ n⟩ c =
                A ⟨0, Nat.zero_lt_succ n⟩ c := by simp [setCol, hck]
      rw [h0]
      have hdet : det n (delCol (setCol A k (fun i => s * A i k)) c) =
                  s * det n (delCol A c) := by
        rw [← ih (delCol A c) (preSuccAbove c k hkn)]
        apply det_congr
        intro i j
        unfold delCol setCol
        by_cases hj : j = preSuccAbove c k hkn
        · subst hj
          rw [succAbove_preSuccAbove]
          simp
        · have hne : skipFin c j ≠ k := by
            intro heq
            exact hj ((succAbove_eq_iff c k hkn j).mp heq)
          simp [hj, hne]
      rw [hdet]
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- Additivity of `det` in column `k`. -/
theorem det_col_add {n : Nat} (A : Fin n → Fin n → Int) (k : Fin n) (u v : Fin n → Int) :
    det n (setCol A k (fun i => u i + v i)) =
    det n (setCol A k u) + det n (setCol A k v) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [det, ← finSum_add]
    apply finSum_congr
    intro c
    by_cases hck : c = k
    · subst hck
      have hdel1 : det n (delCol (setCol A c (fun i => u i + v i)) c) = det n (delCol A c) := by
        apply det_congr; intro i j; unfold delCol setCol; simp [succAbove_ne_self]
      have hdel2 : det n (delCol (setCol A c u) c) = det n (delCol A c) := by
        apply det_congr; intro i j; unfold delCol setCol; simp [succAbove_ne_self]
      have hdel3 : det n (delCol (setCol A c v) c) = det n (delCol A c) := by
        apply det_congr; intro i j; unfold delCol setCol; simp [succAbove_ne_self]
      rw [hdel1, hdel2, hdel3]
      simp only [setCol, ↓reduceIte, Int.mul_add, Int.add_mul]
    · have hkn : k ≠ c := fun h => hck h.symm
      have h0a : setCol A k (fun i => u i + v i) ⟨0, Nat.zero_lt_succ n⟩ c = A ⟨0, Nat.zero_lt_succ n⟩ c := by
        simp [setCol, hck]
      have h0u : setCol A k u ⟨0, Nat.zero_lt_succ n⟩ c = A ⟨0, Nat.zero_lt_succ n⟩ c := by
        simp [setCol, hck]
      have h0v : setCol A k v ⟨0, Nat.zero_lt_succ n⟩ c = A ⟨0, Nat.zero_lt_succ n⟩ c := by
        simp [setCol, hck]
      rw [h0a, h0u, h0v]
      have hdet :
          det n (delCol (setCol A k (fun i => u i + v i)) c) =
          det n (delCol (setCol A k u) c) + det n (delCol (setCol A k v) c) := by
        have hl : det n (delCol (setCol A k (fun i => u i + v i)) c) =
                  det n (setCol (delCol A c) (preSuccAbove c k hkn) (fun i => u i.succ + v i.succ)) := by
          apply det_congr; intro i j; unfold delCol setCol
          by_cases hj : j = preSuccAbove c k hkn
          · subst hj; rw [succAbove_preSuccAbove]; simp
          · have hne : skipFin c j ≠ k := fun heq => hj ((succAbove_eq_iff c k hkn j).mp heq)
            simp [hj, hne]
        have hu : det n (delCol (setCol A k u) c) =
                  det n (setCol (delCol A c) (preSuccAbove c k hkn) (fun i => u i.succ)) := by
          apply det_congr; intro i j; unfold delCol setCol
          by_cases hj : j = preSuccAbove c k hkn
          · subst hj; rw [succAbove_preSuccAbove]; simp
          · have hne : skipFin c j ≠ k := fun heq => hj ((succAbove_eq_iff c k hkn j).mp heq)
            simp [hj, hne]
        have hv : det n (delCol (setCol A k v) c) =
                  det n (setCol (delCol A c) (preSuccAbove c k hkn) (fun i => v i.succ)) := by
          apply det_congr; intro i j; unfold delCol setCol
          by_cases hj : j = preSuccAbove c k hkn
          · subst hj; rw [succAbove_preSuccAbove]; simp
          · have hne : skipFin c j ≠ k := fun heq => hj ((succAbove_eq_iff c k hkn j).mp heq)
            simp [hj, hne]
        rw [hl, hu, hv]
        exact ih (delCol A c) (preSuccAbove c k hkn) (fun i => u i.succ) (fun i => v i.succ)
      rw [hdet, Int.mul_add]

/-- Swap two columns `a` and `b` of matrix `A`. -/
def swapCols {n : Nat} (A : Fin n → Fin n → Int) (a b : Fin n) : Fin n → Fin n → Int :=
  fun i j => if j = a then A i b else if j = b then A i a else A i j

private theorem finSum_two_nonzero {n : Nat} (f : Fin n → Int) (a b : Fin n) (hab : a ≠ b)
    (hzero : ∀ c : Fin n, c ≠ a → c ≠ b → f c = 0) :
    finSum n f = f a + f b := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ b' =>
        simp only [finSum]
        have htail : finSum n (fun i : Fin n => f i.succ) = f b'.succ := by
          have h1 : finSum n (fun i : Fin n => f i.succ) =
                    finSum n (fun i : Fin n => (if b' = i then (1 : Int) else 0) * f i.succ) := by
            apply finSum_congr
            intro i
            by_cases hbi : b' = i
            · subst hbi; simp
            · have hne0 : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
              have hneb : i.succ ≠ b'.succ := fun h => hbi (Fin.succ_inj.mp h).symm
              simp [hbi, hzero i.succ hne0 hneb]
          rw [h1, finSum_delta]
        rw [htail]; rfl
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        simp only [finSum]
        have htail : finSum n (fun i : Fin n => f i.succ) = f a'.succ := by
          have h1 : finSum n (fun i : Fin n => f i.succ) =
                    finSum n (fun i : Fin n => (if a' = i then (1 : Int) else 0) * f i.succ) := by
            apply finSum_congr
            intro i
            by_cases hai : a' = i
            · subst hai; simp
            · have hne0 : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
              have hnea : i.succ ≠ a'.succ := fun h => hai (Fin.succ_inj.mp h).symm
              simp [hai, hzero i.succ hnea hne0]
          rw [h1, finSum_delta]
        rw [htail, Int.add_comm]; rfl
      | succ b' =>
        simp only [finSum]
        have hf0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0 :=
          hzero ⟨0, Nat.zero_lt_succ n⟩ (Fin.succ_ne_zero a').symm (Fin.succ_ne_zero b').symm
        rw [hf0, Int.zero_add]
        have hab' : a' ≠ b' := fun h => hab (congrArg Fin.succ h)
        exact ih (fun i => f i.succ) a' b' hab' (fun i h1 h2 =>
          hzero i.succ (fun h => h1 (Fin.succ_inj.mp h)) (fun h => h2 (Fin.succ_inj.mp h)))

private theorem cancel_four (p q : Int) : (p + q) + (-q + -p) = 0 := by
  rw [Int.add_comm (-q) (-p)]
  rw [int_add_four_swap p q (-p) (-q)]
  rw [Int.add_right_neg, Int.add_right_neg, Int.add_zero]

/-- Swapping two adjacent columns `k` and `k+1` negates `det`. -/
theorem det_swap_adj {n : Nat} (A : Fin n → Fin n → Int)
    (k : Nat) (hk : k + 1 < n) :
    det n (swapCols A ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ⟨k + 1, hk⟩) = -det n A := by
  induction n generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [det]
    let fa : Fin (n + 1) := ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩
    let fb : Fin (n + 1) := ⟨k + 1, hk⟩
    have hfab : fa ≠ fb := by
      intro h
      have hv : k = k + 1 := congrArg Fin.val h
      have hlt : k < k + 1 := Nat.lt_succ_self k
      rw [← hv] at hlt
      exact Nat.lt_irrefl k hlt
    have hsum :
        finSum (n + 1) (fun c =>
          altSign c.val * swapCols A fa fb ⟨0, Nat.zero_lt_succ n⟩ c *
            det n (delCol (swapCols A fa fb) c)
          + altSign c.val * A ⟨0, Nat.zero_lt_succ n⟩ c * det n (delCol A c)) = 0 := by
      let G : Fin (n + 1) → Int := fun c =>
        altSign c.val * swapCols A fa fb ⟨0, Nat.zero_lt_succ n⟩ c *
          det n (delCol (swapCols A fa fb) c)
        + altSign c.val * A ⟨0, Nat.zero_lt_succ n⟩ c * det n (delCol A c)
      have hGzero : ∀ c : Fin (n + 1), c ≠ fa → c ≠ fb → G c = 0 := by
        intro c hca hcb
        change altSign c.val * swapCols A fa fb ⟨0, Nat.zero_lt_succ n⟩ c *
               det n (delCol (swapCols A fa fb) c)
               + altSign c.val * A ⟨0, Nat.zero_lt_succ n⟩ c * det n (delCol A c) = 0
        have h0 : swapCols A fa fb ⟨0, Nat.zero_lt_succ n⟩ c = A ⟨0, Nat.zero_lt_succ n⟩ c := by
          simp [swapCols, hca, hcb]
        rw [h0]
        have hcv_ne_k : c.val ≠ k := fun h => hca (Fin.ext h)
        have hcv_ne_k1 : c.val ≠ k + 1 := fun h => hcb (Fin.ext h)
        by_cases hlt : c.val < k
        · have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le c.val) hlt
          have hkp : (k - 1) + 1 = k := nat_pred_add_one hkpos
          have hklt : k < n := Nat.lt_of_succ_lt_succ hk
          have hkn : (k - 1) + 1 < n := by rw [hkp]; exact hklt
          have hk1lt : k - 1 < n := Nat.lt_trans (Nat.lt_succ_self (k - 1)) hkn
          have hck1 : c.val ≤ k - 1 := Nat.le_sub_one_of_lt hlt
          have hdel : det n (delCol (swapCols A fa fb) c) =
                      det n (swapCols (delCol A c) ⟨k - 1, hk1lt⟩ ⟨(k - 1) + 1, hkn⟩) := by
            apply det_congr
            intro i j
            unfold delCol swapCols skipFin
            split
            · rename_i hjlt
              have hjv : j.val < c.val := hjlt
              have hjk : j.val < k := Nat.lt_trans hjv hlt
              have h1 : (j.castSucc : Fin (n + 1)) ≠ fa := by
                intro h; have hv : j.val = k := congrArg Fin.val h
                rw [hv] at hjk; exact Nat.lt_irrefl k hjk
              have h2 : (j.castSucc : Fin (n + 1)) ≠ fb := by
                intro h; have hv : j.val = k + 1 := congrArg Fin.val h
                have hjlt2 : j.val < k + 1 := Nat.lt_trans hjk (Nat.lt_succ_self k)
                rw [hv] at hjlt2; exact Nat.lt_irrefl (k + 1) hjlt2
              have h3 : j ≠ ⟨k - 1, hk1lt⟩ := by
                intro h; have hv : j.val = k - 1 := congrArg Fin.val h
                have hltc : k - 1 < c.val := hv ▸ hjv
                exact Nat.not_lt.mpr hck1 hltc
              have h4 : j ≠ ⟨(k - 1) + 1, hkn⟩ := by
                intro h; have hv : j.val = (k - 1) + 1 := congrArg Fin.val h
                rw [hkp] at hv; rw [hv] at hjk; exact Nat.lt_irrefl k hjk
              simp only [h1, h2, h3, h4, hjlt, ↓reduceIte]
            · rename_i hjge
              by_cases hj1 : j = ⟨k - 1, hk1lt⟩
              · subst hj1
                have hs1 : (⟨k - 1, hk1lt⟩ : Fin n).succ = fa := Fin.ext hkp
                have hnotlt2 : ¬ ((⟨(k - 1) + 1, hkn⟩ : Fin n).castSucc < c) := by
                  show ¬ ((k - 1) + 1 < c.val)
                  rw [hkp]
                  exact Nat.not_lt.mpr (Nat.le_of_lt hlt)
                have hs2 : (⟨(k - 1) + 1, hkn⟩ : Fin n).succ = fb :=
                  Fin.ext (congrArg Nat.succ hkp)
                simp only [hs1, hs2, hnotlt2, ↓reduceIte]
              · by_cases hj2 : j = ⟨(k - 1) + 1, hkn⟩
                · subst hj2
                  have hs2 : (⟨(k - 1) + 1, hkn⟩ : Fin n).succ = fb :=
                    Fin.ext (congrArg Nat.succ hkp)
                  have hne_a : fb ≠ fa := hfab.symm
                  have hnotlt1 : ¬ ((⟨k - 1, hk1lt⟩ : Fin n).castSucc < c) :=
                    Nat.not_lt.mpr hck1
                  have hs1 : (⟨k - 1, hk1lt⟩ : Fin n).succ = fa := Fin.ext hkp
                  simp only [hs2, hne_a, hnotlt1, hs1, hj1, ↓reduceIte]
                · have h1 : j.succ ≠ fa := by
                    intro h
                    have hv : j.val + 1 = k := congrArg Fin.val h
                    have hjv : j.val = k - 1 := by rw [← hv]; exact Nat.add_sub_cancel j.val 1
                    exact hj1 (Fin.ext hjv)
                  have h2 : j.succ ≠ fb := by
                    intro h
                    have hv : j.val + 1 = k + 1 := congrArg Fin.val h
                    have hjv : j.val = k := Nat.succ.inj hv
                    exact hj2 (Fin.ext (hjv.trans hkp.symm))
                  simp only [hj1, hj2, h1, h2, hjge, ↓reduceIte]
          rw [hdel, ih (delCol A c) (k - 1) hkn]
          rw [Int.mul_neg, Int.add_left_neg]
        · have hck : k < c.val := nat_lt_of_not_lt_of_ne hlt hcv_ne_k
          have hgt : k + 1 < c.val :=
            nat_lt_of_not_lt_of_ne (Nat.not_lt.mpr hck) hcv_ne_k1
          have hkn : k + 1 < n := Nat.lt_of_lt_of_le hgt (Nat.le_of_lt_succ c.isLt)
          have hkltn : k < n := Nat.lt_trans (Nat.lt_succ_self k) hkn
          have hdel : det n (delCol (swapCols A fa fb) c) =
                      det n (swapCols (delCol A c) ⟨k, hkltn⟩ ⟨k + 1, hkn⟩) := by
            apply det_congr
            intro i j
            unfold delCol swapCols skipFin
            split
            · rename_i hjlt
              by_cases hj1 : j = ⟨k, hkltn⟩
              · subst hj1
                have hs1 : (⟨k, hkltn⟩ : Fin n).castSucc = fa := Fin.ext rfl
                have hlt2 : fb < c := hgt
                have hs2 : (⟨k + 1, hkn⟩ : Fin n).castSucc = fb := Fin.ext rfl
                simp only [hs1, hs2, hlt2, ↓reduceIte]
              · by_cases hj2 : j = ⟨k + 1, hkn⟩
                · subst hj2
                  have hs2 : (⟨k + 1, hkn⟩ : Fin n).castSucc = fb := Fin.ext rfl
                  have hne_a : fb ≠ fa := hfab.symm
                  have hlt1 : fa < c := hck
                  have hs1 : (⟨k, hkltn⟩ : Fin n).castSucc = fa := Fin.ext rfl
                  simp only [hs2, hne_a, hs1, hlt1, hj1, ↓reduceIte]
                · have h1 : j.castSucc ≠ fa :=
                    fun h => hj1 (Fin.ext (show j.val = k from congrArg Fin.val h))
                  have h2 : j.castSucc ≠ fb :=
                    fun h => hj2 (Fin.ext (show j.val = k + 1 from congrArg Fin.val h))
                  simp only [hj1, hj2, h1, h2, hjlt, ↓reduceIte]
            · rename_i hjge
              have hjv : c.val ≤ j.val := Nat.le_of_not_lt hjge
              have h1 : j.succ ≠ fa := by
                intro h
                have hv : j.val + 1 = k := congrArg Fin.val h
                have hlt1 : k < j.val + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hck) hjv)
                rw [hv] at hlt1; exact Nat.lt_irrefl k hlt1
              have h2 : j.succ ≠ fb := by
                intro h
                have hv : j.val + 1 = k + 1 := congrArg Fin.val h
                have hlt2 : k + 1 < j.val + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hgt) hjv)
                rw [hv] at hlt2; exact Nat.lt_irrefl (k + 1) hlt2
              have h3 : j ≠ ⟨k, hkltn⟩ := by
                intro h
                have hv : j.val = k := congrArg Fin.val h
                have hlt3 : k < j.val := Nat.lt_of_lt_of_le hck hjv
                rw [hv] at hlt3; exact Nat.lt_irrefl k hlt3
              have h4 : j ≠ ⟨k + 1, hkn⟩ := by
                intro h
                have hv : j.val = k + 1 := congrArg Fin.val h
                have hlt4 : k + 1 < j.val := Nat.lt_of_lt_of_le hgt hjv
                rw [hv] at hlt4; exact Nat.lt_irrefl (k + 1) hlt4
              simp only [h1, h2, h3, h4, hjge, ↓reduceIte]
          rw [hdel, ih (delCol A c) k hkn]
          rw [Int.mul_neg, Int.add_left_neg]
      have hGsum := finSum_two_nonzero G fa fb hfab hGzero
      have hdel_ab : det n (delCol (swapCols A fa fb) fa) = det n (delCol A fb) := by
        apply det_congr
        intro i j
        unfold delCol swapCols skipFin
        by_cases hjlt : j.val < k
        · have h1 : j.castSucc < fa := hjlt
          have h2 : j.castSucc < fb := Nat.lt_trans hjlt (Nat.lt_succ_self k)
          have hna : j.castSucc ≠ fa := by
            intro h; have hv : j.val = k := congrArg Fin.val h
            rw [hv] at hjlt; exact Nat.lt_irrefl k hjlt
          have hnb : j.castSucc ≠ fb := by
            intro h; have hv : j.val = k + 1 := congrArg Fin.val h
            have h2v : j.val < k + 1 := h2
            rw [hv] at h2v; exact Nat.lt_irrefl (k + 1) h2v
          simp only [h1, h2, hna, hnb, ↓reduceIte]
        · by_cases hjeq : j.val = k
          · have h1 : ¬ (j.castSucc < fa) := by
              show ¬ (j.val < k); exact hjlt
            have h2 : j.castSucc < fb := by
              show j.val < k + 1; rw [hjeq]; exact Nat.lt_succ_self k
            have hs : j.succ = fb := Fin.ext (congrArg Nat.succ hjeq)
            have hc : j.castSucc = fa := Fin.ext hjeq
            simp only [h1, h2, ↓reduceIte]
            rw [hs, hc]
            simp only [hfab.symm, ↓reduceIte]
          · have hgt : k < j.val := nat_lt_of_not_lt_of_ne hjlt hjeq
            have h1 : ¬ (j.castSucc < fa) := hjlt
            have h2 : ¬ (j.castSucc < fb) := Nat.not_lt.mpr hgt
            have hna : j.succ ≠ fa := by
              intro h; have hv : j.val + 1 = k := congrArg Fin.val h
              have hlt' : k < j.val + 1 := Nat.lt_trans hgt (Nat.lt_succ_self j.val)
              rw [hv] at hlt'; exact Nat.lt_irrefl k hlt'
            have hnb : j.succ ≠ fb := by
              intro h; have hv : j.val + 1 = k + 1 := congrArg Fin.val h
              exact hjeq (Nat.succ.inj hv)
            simp only [h1, h2, hna, hnb, ↓reduceIte]
      have hdel_ba : det n (delCol (swapCols A fa fb) fb) = det n (delCol A fa) := by
        apply det_congr
        intro i j
        unfold delCol swapCols skipFin
        by_cases hjlt : j.val < k
        · have h1 : j.castSucc < fb := Nat.lt_trans hjlt (Nat.lt_succ_self k)
          have h2 : j.castSucc < fa := hjlt
          have hna : j.castSucc ≠ fa := by
            intro h; have hv : j.val = k := congrArg Fin.val h
            rw [hv] at hjlt; exact Nat.lt_irrefl k hjlt
          have hnb : j.castSucc ≠ fb := by
            intro h; have hv : j.val = k + 1 := congrArg Fin.val h
            have h1v : j.val < k + 1 := h1
            rw [hv] at h1v; exact Nat.lt_irrefl (k + 1) h1v
          simp only [h1, h2, hna, hnb, ↓reduceIte]
        · by_cases hjeq : j.val = k
          · have h1 : j.castSucc < fb := by
              show j.val < k + 1; rw [hjeq]; exact Nat.lt_succ_self k
            have h2 : ¬ (j.castSucc < fa) := hjlt
            have hc : j.castSucc = fa := Fin.ext hjeq
            have hs : j.succ = fb := Fin.ext (congrArg Nat.succ hjeq)
            simp only [h1, h2, ↓reduceIte]
            rw [hc, hs]
            simp only [↓reduceIte]
          · have hgt : k < j.val := nat_lt_of_not_lt_of_ne hjlt hjeq
            have h1 : ¬ (j.castSucc < fb) := Nat.not_lt.mpr hgt
            have h2 : ¬ (j.castSucc < fa) := hjlt
            have hna : j.succ ≠ fa := by
              intro h; have hv : j.val + 1 = k := congrArg Fin.val h
              have hlt' : k < j.val + 1 := Nat.lt_trans hgt (Nat.lt_succ_self j.val)
              rw [hv] at hlt'; exact Nat.lt_irrefl k hlt'
            have hnb : j.succ ≠ fb := by
              intro h; have hv : j.val + 1 = k + 1 := congrArg Fin.val h
              exact hjeq (Nat.succ.inj hv)
            simp only [h1, h2, hna, hnb, ↓reduceIte]
      have hsign : altSign fb.val = -altSign fa.val := altSign_succ k
      have h0a : swapCols A fa fb ⟨0, Nat.zero_lt_succ n⟩ fa = A ⟨0, Nat.zero_lt_succ n⟩ fb := by
        simp [swapCols]
      have h0b : swapCols A fa fb ⟨0, Nat.zero_lt_succ n⟩ fb = A ⟨0, Nat.zero_lt_succ n⟩ fa := by
        simp [swapCols, hfab.symm]
      have hpair : G fa + G fb = 0 := by
        show (altSign fa.val * swapCols A fa fb ⟨0, Nat.zero_lt_succ n⟩ fa *
                det n (delCol (swapCols A fa fb) fa)
              + altSign fa.val * A ⟨0, Nat.zero_lt_succ n⟩ fa * det n (delCol A fa))
             + (altSign fb.val * swapCols A fa fb ⟨0, Nat.zero_lt_succ n⟩ fb *
                det n (delCol (swapCols A fa fb) fb)
              + altSign fb.val * A ⟨0, Nat.zero_lt_succ n⟩ fb * det n (delCol A fb)) = 0
        rw [h0a, h0b, hdel_ab, hdel_ba, hsign]
        simp only [Int.neg_mul]
        exact cancel_four
          (altSign fa.val * A ⟨0, Nat.zero_lt_succ n⟩ fb * det n (delCol A fb))
          (altSign fa.val * A ⟨0, Nat.zero_lt_succ n⟩ fa * det n (delCol A fa))
      exact hGsum.trans hpair
    rw [finSum_add] at hsum
    exact int_eq_neg_of_add_eq_zero hsum

/-- Swapping ANY two distinct columns `a ≠ b` negates `det`. -/
theorem det_swap_cols {n : Nat} (A : Fin n → Fin n → Int) (a b : Fin n) (hab : a ≠ b) :
    det n (swapCols A a b) = -det n A := by
  suffices h : ∀ (d : Nat) (A : Fin n → Fin n → Int) (a b : Fin n),
      a.val + d = b.val → 0 < d → det n (swapCols A a b) = -det n A by
    by_cases hlt : a.val < b.val
    · exact h (b.val - a.val) A a b (Nat.add_sub_of_le (Nat.le_of_lt hlt)) (Nat.sub_pos_of_lt hlt)
    · have hgt : b.val < a.val :=
        nat_lt_of_not_lt_of_ne hlt (fun heq => hab (Fin.ext heq))
      have hsym : det n (swapCols A a b) = det n (swapCols A b a) := by
        apply det_congr; intro i j; unfold swapCols
        by_cases h1 : j = a
        · subst h1; simp [hab]
        · by_cases h2 : j = b
          · subst h2; simp [hab.symm]
          · simp [h1, h2]
      rw [hsym]
      exact h (a.val - b.val) A b a (Nat.add_sub_of_le (Nat.le_of_lt hgt)) (Nat.sub_pos_of_lt hgt)
  intro d
  induction d with
  | zero =>
    intro A a b _ hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | succ d ih =>
    intro A a b hadd _
    cases d with
    | zero =>
      have ha1lt : a.val + 1 < n := by rw [hadd]; exact b.isLt
      have hba : b = ⟨a.val + 1, ha1lt⟩ := Fin.ext hadd.symm
      have hcongr : det n (swapCols A a b) = det n (swapCols A ⟨a.val, a.isLt⟩ ⟨a.val + 1, ha1lt⟩) := by
        rw [hba]
      rw [hcongr]
      exact det_swap_adj A a.val ha1lt
    | succ d' =>
      have ha1lt_b : a.val + 1 < b.val := by
        rw [← hadd]
        exact Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ d')) a.val
      have ha1lt : a.val + 1 < n := Nat.lt_trans ha1lt_b b.isLt
      let m : Fin n := ⟨a.val + 1, ha1lt⟩
      have h1 : det n (swapCols A a b) =
                det n (swapCols (swapCols (swapCols A a m) m b) a m) := by
        apply det_congr
        intro i j
        unfold swapCols
        have ham : a ≠ m := by
          intro h; have hv : a.val = a.val + 1 := congrArg Fin.val h
          have hlt : a.val < a.val + 1 := Nat.lt_succ_self a.val
          rw [← hv] at hlt; exact Nat.lt_irrefl a.val hlt
        have hmb : m ≠ b := by
          intro h; have hv : a.val + 1 = b.val := congrArg Fin.val h
          rw [hv] at ha1lt_b; exact Nat.lt_irrefl b.val ha1lt_b
        have hab' : a ≠ b := by
          intro h; have hv : a.val = b.val := congrArg Fin.val h
          have hlt : a.val < b.val := Nat.lt_trans (Nat.lt_succ_self a.val) ha1lt_b
          rw [hv] at hlt; exact Nat.lt_irrefl b.val hlt
        by_cases hja : j = a
        · subst hja; simp [hmb.symm, hab'.symm]
        · by_cases hjb : j = b
          · subst hjb; simp [ham.symm, hmb.symm, hab'.symm]
          · by_cases hjm : j = m
            · subst hjm; simp [ham, ham.symm, hab', hmb]
            · simp [hja, hjb, hjm]
      rw [h1]
      have hs1 : det n (swapCols (swapCols (swapCols A a m) m b) a m) =
                 -det n (swapCols (swapCols A a m) m b) :=
        det_swap_adj (swapCols (swapCols A a m) m b) a.val ha1lt
      rw [hs1]
      have hmadd : m.val + (d' + 1) = b.val := by
        show (a.val + 1) + (d' + 1) = b.val
        rw [Nat.add_assoc, Nat.add_comm 1 (d' + 1)]
        exact hadd
      have hs2 : det n (swapCols (swapCols A a m) m b) = -det n (swapCols A a m) :=
        ih (swapCols A a m) m b hmadd (Nat.zero_lt_succ d')
      rw [hs2]
      have hs3 : det n (swapCols A a m) = -det n A := det_swap_adj A a.val ha1lt
      rw [hs3, Int.neg_neg]

/-- If two distinct columns `a ≠ b` of `A` are identical, then `det n A = 0`. -/
theorem det_col_dup {n : Nat} (A : Fin n → Fin n → Int) (a b : Fin n) (hab : a ≠ b)
    (heq : ∀ i, A i a = A i b) : det n A = 0 := by
  have hsame : det n (swapCols A a b) = det n A := by
    apply det_congr
    intro i j
    unfold swapCols
    by_cases h1 : j = a
    · subst h1; simp [heq i]
    · by_cases h2 : j = b
      · subst h2; simp [h1, (heq i).symm]
      · simp [h1, h2]
  have hneg := det_swap_cols A a b hab
  exact int_eq_zero_of_eq_neg (hsame.symm.trans hneg)

/-- Adding `s` times column `j` (`j ≠ k`) to column `k` leaves `det` unchanged. -/
theorem det_col_add_mul {n : Nat} (A : Fin n → Fin n → Int) (k j : Fin n) (hjk : j ≠ k) (s : Int) :
    det n (setCol A k (fun i => A i k + s * A i j)) = det n A := by
  rw [det_col_add]
  have h1 : det n (setCol A k (fun i => A i k)) = det n A := by
    apply det_congr; intro i c; unfold setCol; by_cases h : c = k <;> simp [h]
  have h2 : det n (setCol A k (fun i => s * A i j)) = 0 := by
    have hsc : det n (setCol A k (fun i => s * A i j)) =
               det n (setCol (setCol A k (fun i => A i j)) k (fun i => s * setCol A k (fun r => A r j) i k)) := by
      apply det_congr; intro i c; unfold setCol; by_cases h : c = k <;> simp [h]
    rw [hsc, det_col_scale]
    have hdup : det n (setCol A k (fun i => A i j)) = 0 := by
      apply det_col_dup _ k j hjk.symm
      intro i; unfold setCol; simp [hjk]
    rw [hdup, Int.mul_zero]
  rw [h1, h2, Int.add_zero]

private theorem finSum_snoc {m : Nat} (f : Fin (m + 1) → Int) :
    finSum (m + 1) f =
    finSum m (fun r : Fin m => f ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩)
    + f ⟨m, Nat.lt_succ_self m⟩ := by
  induction m with
  | zero => simp [finSum]
  | succ m' ihm =>
    have hstep := ihm (fun r => f r.succ)
    change f ⟨0, Nat.zero_lt_succ (m' + 1)⟩ + finSum (m' + 1) (fun r => f r.succ) =
           (f ⟨0, Nat.zero_lt_succ (m' + 1)⟩ +
            finSum m' (fun r : Fin m' => f ⟨r.val + 1, Nat.succ_lt_succ (Nat.lt_trans r.isLt (Nat.lt_succ_self m'))⟩))
           + f ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩
    rw [hstep, Int.add_assoc]
    rfl

/-- Helper: adding a linear combination of all columns `j ≠ k` to column `k` preserves `det`. -/
private theorem det_col_add_other_sum {n : Nat} (A : Fin n → Fin n → Int) (k : Fin n)
    (q : Fin n → Int) :
    ∀ m (hm : m ≤ n),
      det n (setCol A k (fun i =>
        q k * A i k + finSum m (fun r =>
          if r.val = k.val then 0
          else q ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ * A i ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩))) =
      q k * det n A := by
  intro m hm
  induction m with
  | zero =>
    have h1 : det n (setCol A k (fun i =>
        q k * A i k + finSum 0 (fun r =>
          if r.val = k.val then 0
          else q ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ * A i ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩))) =
              det n (setCol A k (fun i => q k * A i k)) := by
      apply det_congr; intro i c; unfold setCol; by_cases h : c = k <;> simp [h, finSum]
    rw [h1, det_col_scale]
  | succ m ih =>
    have hmltn : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
    have hmlen : m ≤ n := Nat.le_of_lt hmltn
    let jm : Fin n := ⟨m, hmltn⟩
    let prevCol : Fin n → Int := fun i =>
      q k * A i k + finSum m (fun r =>
        if r.val = k.val then 0
        else q ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmlen⟩ * A i ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmlen⟩)
    by_cases hmk : m = k.val
    · have hcongr :
          det n (setCol A k (fun i =>
            q k * A i k + finSum (m + 1) (fun r =>
              if r.val = k.val then 0
              else q ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ * A i ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩))) =
          det n (setCol A k prevCol) := by
        apply det_congr; intro i c; unfold setCol
        by_cases hc : c = k
        · subst hc; simp only [↓reduceIte]
          rw [finSum_snoc]
          have hlast : (if m = c.val then (0 : Int) else q ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ * A i ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩) = 0 := by
            simp only [hmk, ↓reduceIte]
          rw [hlast, Int.add_zero]
        · simp [hc]
      rw [hcongr]
      exact ih hmlen
    · have hjmk : jm ≠ k := fun h => hmk (congrArg Fin.val h)
      have hstep :
          det n (setCol A k (fun i =>
            q k * A i k + finSum (m + 1) (fun r =>
              if r.val = k.val then 0
              else q ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ * A i ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩))) =
          det n (setCol (setCol A k prevCol) k (fun i =>
            setCol A k prevCol i k + q jm * setCol A k prevCol i jm)) := by
        apply det_congr; intro i c; unfold setCol
        by_cases hc : c = k
        · subst hc; simp only [↓reduceIte, hjmk]
          rw [finSum_snoc]
          have hlast : (if m = c.val then (0 : Int) else q ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ * A i ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩) = q jm * A i jm := by
            simp only [hmk, ↓reduceIte]; rfl
          rw [hlast]
          exact (Int.add_assoc _ _ _).symm
        · simp [hc]
      rw [hstep, det_col_add_mul _ k jm hjmk (q jm)]
      exact ih hmlen

/-- UNIVERSAL NULL-VECTOR SINGULARITY THEOREM:
    For ANY dimension `n : Nat`, ANY integer matrix `A : Fin n → Fin n → Int`,
    and ANY vector `q : Fin n → Int` with `q k ≠ 0` such that `A * q = 0`,
    we have `det n A = 0` identically! -/
theorem det_eq_zero_of_col_nullvec {n : Nat} (A : Fin n → Fin n → Int)
    (q : Fin n → Int) (k : Fin n) (hqk : q k ≠ 0)
    (hnull : ∀ i : Fin n, matVec A q i = 0) :
    det n A = 0 := by
  have h1 := det_col_add_other_sum A k q n (Nat.le_refl n)
  have hcol0 : ∀ i : Fin n,
      q k * A i k + finSum n (fun r =>
        if r.val = k.val then 0 else q ⟨r.val, r.isLt⟩ * A i ⟨r.val, r.isLt⟩) = 0 := by
    intro i
    have hsplit :
        q k * A i k + finSum n (fun r =>
          if r.val = k.val then 0 else q ⟨r.val, r.isLt⟩ * A i ⟨r.val, r.isLt⟩) =
        finSum n (fun r => A i r * q r) := by
      have hdelta : q k * A i k = finSum n (fun r => (if k = r then (1 : Int) else 0) * (A i r * q r)) := by
        rw [finSum_delta, Int.mul_comm]
      rw [hdelta, ← finSum_add]
      apply finSum_congr
      intro r
      by_cases hrk : r = k
      · subst hrk; simp
      · have hne1 : k ≠ r := fun h => hrk h.symm
        have hne2 : r.val ≠ k.val := fun h => hrk (Fin.ext h)
        simp [hne1, hne2, Int.mul_comm]
    rw [hsplit]
    exact hnull i
  have hzero : det n (setCol A k (fun i =>
      q k * A i k + finSum n (fun r =>
        if r.val = k.val then 0 else q ⟨r.val, r.isLt⟩ * A i ⟨r.val, r.isLt⟩))) = 0 := by
    apply det_col_zero _ k
    intro i
    simp only [setCol, ↓reduceIte]
    exact hcol0 i
  have hmul : q k * det n A = 0 := h1.symm.trans hzero
  rcases Int.mul_eq_zero.mp hmul with hq0 | hd0
  · exact absurd hq0 hqk
  · exact hd0

end WilkinsonRigidityGuard
