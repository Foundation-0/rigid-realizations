/-
  ExactArith.lean
  Constructive zero-axiom exact integer (Grothendieck Z) and rational (Q)
  arithmetic built strictly on Lean 4 `Init` (no Mathlib, no Quot, no propext).
-/

namespace HarmonicPoincareHopf

/-! ## Section 1: Zero-axiom `Nat` helper lemmas -/

theorem nat_succ_inj {a b : Nat} (h : Nat.succ a = Nat.succ b) : a = b :=
  Nat.noConfusion h id

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (nat_succ_inj h)

theorem nat_add_left_cancel {a b c : Nat} (h : c + a = c + b) : a = b := by
  apply nat_add_right_cancel (c := c)
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact h

theorem nat_le_of_succ_le_succ {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b :=
  Nat.le_of_succ_le_succ h

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (nat_le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  apply nat_le_of_add_le_add_right (c := c)
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact h

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c :=
  Nat.add_le_add h (Nat.le_refl c)

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b :=
  Nat.add_le_add (Nat.le_refl c) h

theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  show Nat.succ (a + c) ≤ b + c
  have h1 : Nat.succ a + c ≤ b + c := nat_add_le_add_right h c
  rw [Nat.succ_add] at h1
  exact h1

theorem nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact nat_add_lt_add_right h c

theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  show Nat.succ a ≤ b
  apply nat_le_of_add_le_add_right (c := c)
  rw [Nat.succ_add]
  exact h

theorem nat_lt_of_add_lt_add_left {a b c : Nat} (h : c + a < c + b) : a < b := by
  apply nat_lt_of_add_lt_add_right (c := c)
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact h

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  induction c with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact Nat.add_le_add ih h

theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact nat_mul_le_mul_right h c

theorem nat_mul_lt_mul_of_pos_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  cases c with
  | zero => exact False.elim (Nat.not_lt_zero 0 hc)
  | succ k =>
    show Nat.succ (a * Nat.succ k) ≤ b * Nat.succ k
    have h1 : Nat.succ a * Nat.succ k ≤ b * Nat.succ k := nat_mul_le_mul_right h (Nat.succ k)
    rw [Nat.succ_mul] at h1
    have h2 : Nat.succ (a * Nat.succ k) ≤ a * Nat.succ k + Nat.succ k := by
      rw [Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    exact Nat.le_trans h2 h1

theorem nat_mul_lt_mul_of_pos_left {a b c : Nat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact nat_mul_lt_mul_of_pos_right h hc

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt => exact hlt
  | inr hge =>
    cases hge with
    | inl heq =>
      rw [heq] at h
      exact False.elim (Nat.lt_irrefl _ h)
    | inr hgt =>
      have hle : b * c ≤ a * c := nat_mul_le_mul_right (Nat.le_of_lt hgt) c
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hle))

theorem nat_mul_right_cancel {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt =>
    have h1 := nat_mul_lt_mul_of_pos_right hlt hc
    rw [h] at h1
    exact False.elim (Nat.lt_irrefl _ h1)
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have h1 := nat_mul_lt_mul_of_pos_right hgt hc
      rw [h] at h1
      exact False.elim (Nat.lt_irrefl _ h1)

theorem nat_le_total (a b : Nat) : a ≤ b ∨ b ≤ a := by
  cases Nat.lt_trichotomy a b with
  | inl h => exact Or.inl (Nat.le_of_lt h)
  | inr h =>
    cases h with
    | inl heq => rw [heq]; exact Or.inl (Nat.le_refl b)
    | inr hgt => exact Or.inr (Nat.le_of_lt hgt)

theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact Nat.lt_irrefl b h

theorem nat_ne_of_gt {a b : Nat} (h : b < a) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact Nat.lt_irrefl b h

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := nat_mul_lt_mul_of_pos_right ha hb
  rw [Nat.zero_mul] at h
  exact h

theorem nat_le_iff_exists_add {a b : Nat} (h : a ≤ b) : ∃ d : Nat, a + d = b := by
  induction h with
  | refl => exact ⟨0, Nat.add_zero a⟩
  | @step m _ ih =>
    cases ih with
    | intro d hd =>
      exact ⟨Nat.succ d, by rw [Nat.add_succ, hd]⟩

theorem nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    exact Eq.trans (congrArg (· + a * b) ih) (Eq.symm (Nat.left_distrib a (b * k) b))

theorem nat_succ_sub_succ (m k : Nat) : Nat.succ m - Nat.succ k = m - k := by
  induction k with
  | zero => rfl
  | succ j ih => exact congrArg Nat.pred ih

theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => cases h
    | succ m =>
      have h1 : Nat.succ m - Nat.succ k + Nat.succ k = Nat.succ (m - k + k) := by
        rw [nat_succ_sub_succ, Nat.add_succ]
      exact Eq.trans h1 (congrArg Nat.succ (ih (nat_le_of_succ_le_succ h)))

/-! ## Section 2: Constructive Grothendieck Integer `Z` -/

/-- Exact signed integer represented as a formal difference `pos - neg` of naturals. -/
structure Z where
  p : Nat
  n : Nat
  deriving Repr, DecidableEq

namespace Z

def ofNat (n : Nat) : Z := ⟨n, 0⟩
def negOfNat (n : Nat) : Z := ⟨0, n⟩
def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩

def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z :=
  ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩

/-- Constructive exact absolute value in `Z`. -/
def abs (a : Z) : Z :=
  if a.p ≤ a.n then ⟨a.n, a.p⟩ else ⟨a.p, a.n⟩

def eq (a b : Z) : Prop := a.p + b.n = b.p + a.n
def le (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n
def lt (a b : Z) : Prop := a.p + b.n < b.p + a.n

/-! ### Equivalence & order basics for `Z` -/

theorem eq_refl (a : Z) : eq a a := rfl

theorem eq_symm {a b : Z} (h : eq a b) : eq b a := Eq.symm h

theorem eq_trans {a b c : Z} (hab : eq a b) (hbc : eq b c) : eq a c := by
  unfold eq at hab hbc ⊢
  apply nat_add_right_cancel (c := b.p + b.n)
  have h1 : (a.p + c.n) + (b.p + b.n) = (a.p + b.n) + (b.p + c.n) := by
    rw [Nat.add_assoc a.p c.n (b.p + b.n)]
    rw [Nat.add_comm c.n (b.p + b.n)]
    rw [Nat.add_assoc b.p b.n c.n]
    rw [Nat.add_comm b.p (b.n + c.n)]
    rw [← Nat.add_assoc a.p (b.n + c.n) b.p]
    rw [← Nat.add_assoc a.p b.n c.n]
    rw [Nat.add_assoc (a.p + b.n) c.n b.p]
    rw [Nat.add_comm c.n b.p]
  have h2 : (c.p + a.n) + (b.p + b.n) = (b.p + a.n) + (c.p + b.n) := by
    rw [Nat.add_assoc c.p a.n (b.p + b.n)]
    rw [Nat.add_comm a.n (b.p + b.n)]
    rw [Nat.add_assoc b.p b.n a.n]
    rw [Nat.add_comm b.n a.n]
    rw [← Nat.add_assoc b.p a.n b.n]
    rw [Nat.add_comm c.p ((b.p + a.n) + b.n)]
    rw [Nat.add_assoc (b.p + a.n) b.n c.p]
    rw [Nat.add_comm b.n c.p]
  rw [h1, hab, hbc, ← h2]

theorem le_refl (a : Z) : le a a := Nat.le_refl _

theorem le_of_eq {a b : Z} (h : eq a b) : le a b := by
  unfold le; unfold eq at h; rw [h]; exact Nat.le_refl _

theorem le_trans {a b c : Z} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  apply nat_le_of_add_le_add_right (c := b.p + b.n)
  have h1 : (a.p + c.n) + (b.p + b.n) = (a.p + b.n) + (b.p + c.n) := by
    rw [Nat.add_assoc a.p c.n (b.p + b.n)]
    rw [Nat.add_comm c.n (b.p + b.n)]
    rw [Nat.add_assoc b.p b.n c.n]
    rw [Nat.add_comm b.p (b.n + c.n)]
    rw [← Nat.add_assoc a.p (b.n + c.n) b.p]
    rw [← Nat.add_assoc a.p b.n c.n]
    rw [Nat.add_assoc (a.p + b.n) c.n b.p]
    rw [Nat.add_comm c.n b.p]
  have h2 : (c.p + a.n) + (b.p + b.n) = (b.p + a.n) + (c.p + b.n) := by
    rw [Nat.add_assoc c.p a.n (b.p + b.n)]
    rw [Nat.add_comm a.n (b.p + b.n)]
    rw [Nat.add_assoc b.p b.n a.n]
    rw [Nat.add_comm b.n a.n]
    rw [← Nat.add_assoc b.p a.n b.n]
    rw [Nat.add_comm c.p ((b.p + a.n) + b.n)]
    rw [Nat.add_assoc (b.p + a.n) b.n c.p]
    rw [Nat.add_comm b.n c.p]
  rw [h1, h2]
  exact Nat.add_le_add hab hbc

theorem le_antisymm {a b : Z} (hab : le a b) (hba : le b a) : eq a b :=
  Nat.le_antisymm hab hba

theorem le_total (a b : Z) : le a b ∨ le b a :=
  nat_le_total (a.p + b.n) (b.p + a.n)

theorem lt_trichotomy (a b : Z) : lt a b ∨ eq a b ∨ lt b a :=
  Nat.lt_trichotomy (a.p + b.n) (b.p + a.n)

theorem lt_irrefl (a : Z) : ¬ lt a a := Nat.lt_irrefl _

theorem le_of_lt {a b : Z} (h : lt a b) : le a b := Nat.le_of_lt h

theorem ne_of_lt {a b : Z} (h : lt a b) : ¬ eq a b := nat_ne_of_lt h

theorem ne_of_gt {a b : Z} (h : lt b a) : ¬ eq a b := nat_ne_of_gt h

theorem lt_of_lt_of_le {a b c : Z} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold lt at hab ⊢; unfold le at hbc
  apply nat_lt_of_add_lt_add_right (c := b.p + b.n)
  have h1 : (a.p + c.n) + (b.p + b.n) = (a.p + b.n) + (b.p + c.n) := by
    rw [Nat.add_assoc a.p c.n (b.p + b.n)]
    rw [Nat.add_comm c.n (b.p + b.n)]
    rw [Nat.add_assoc b.p b.n c.n]
    rw [Nat.add_comm b.p (b.n + c.n)]
    rw [← Nat.add_assoc a.p (b.n + c.n) b.p]
    rw [← Nat.add_assoc a.p b.n c.n]
    rw [Nat.add_assoc (a.p + b.n) c.n b.p]
    rw [Nat.add_comm c.n b.p]
  have h2 : (c.p + a.n) + (b.p + b.n) = (b.p + a.n) + (c.p + b.n) := by
    rw [Nat.add_assoc c.p a.n (b.p + b.n)]
    rw [Nat.add_comm a.n (b.p + b.n)]
    rw [Nat.add_assoc b.p b.n a.n]
    rw [Nat.add_comm b.n a.n]
    rw [← Nat.add_assoc b.p a.n b.n]
    rw [Nat.add_comm c.p ((b.p + a.n) + b.n)]
    rw [Nat.add_assoc (b.p + a.n) b.n c.p]
    rw [Nat.add_comm b.n c.p]
  rw [h1, h2]
  exact Nat.lt_of_lt_of_le (nat_add_lt_add_right hab _) (nat_add_le_add_left hbc _)

theorem lt_of_le_of_lt {a b c : Z} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold lt at hbc ⊢; unfold le at hab
  apply nat_lt_of_add_lt_add_right (c := b.p + b.n)
  have h1 : (a.p + c.n) + (b.p + b.n) = (a.p + b.n) + (b.p + c.n) := by
    rw [Nat.add_assoc a.p c.n (b.p + b.n)]
    rw [Nat.add_comm c.n (b.p + b.n)]
    rw [Nat.add_assoc b.p b.n c.n]
    rw [Nat.add_comm b.p (b.n + c.n)]
    rw [← Nat.add_assoc a.p (b.n + c.n) b.p]
    rw [← Nat.add_assoc a.p b.n c.n]
    rw [Nat.add_assoc (a.p + b.n) c.n b.p]
    rw [Nat.add_comm c.n b.p]
  have h2 : (c.p + a.n) + (b.p + b.n) = (b.p + a.n) + (c.p + b.n) := by
    rw [Nat.add_assoc c.p a.n (b.p + b.n)]
    rw [Nat.add_comm a.n (b.p + b.n)]
    rw [Nat.add_assoc b.p b.n a.n]
    rw [Nat.add_comm b.n a.n]
    rw [← Nat.add_assoc b.p a.n b.n]
    rw [Nat.add_comm c.p ((b.p + a.n) + b.n)]
    rw [Nat.add_assoc (b.p + a.n) b.n c.p]
    rw [Nat.add_comm b.n c.p]
  rw [h1, h2]
  exact Nat.lt_of_le_of_lt (nat_add_le_add_right hab _) (nat_add_lt_add_left hbc _)

theorem lt_trans {a b c : Z} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem le_congr {a1 a2 b1 b2 : Z} (ha : eq a1 a2) (hb : eq b1 b2) (h : le a1 b1) : le a2 b2 :=
  le_trans (le_of_eq (eq_symm ha)) (le_trans h (le_of_eq hb))

theorem lt_congr {a1 a2 b1 b2 : Z} (ha : eq a1 a2) (hb : eq b1 b2) (h : lt a1 b1) : lt a2 b2 :=
  lt_of_le_of_lt (le_of_eq (eq_symm ha)) (lt_of_lt_of_le h (le_of_eq hb))

theorem not_lt_of_le {a b : Z} (h : le b a) : ¬ lt a b := by
  intro hlt
  exact lt_irrefl a (lt_of_lt_of_le hlt h)

/-! ### Additive group laws for `Z` -/

theorem add_comm (a b : Z) : eq (add a b) (add b a) := by
  unfold eq add; dsimp only
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]

theorem add_assoc (a b c : Z) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add; dsimp only
  rw [Nat.add_assoc a.p b.p c.p, Nat.add_assoc a.n b.n c.n]

theorem add_zero (a : Z) : eq (add a zero) a := by
  unfold eq add zero; dsimp only
  rw [Nat.add_zero, Nat.add_zero]

theorem zero_add (a : Z) : eq (add zero a) a := by
  unfold eq add zero; dsimp only
  rw [Nat.zero_add, Nat.zero_add]

theorem add_neg (a : Z) : eq (add a (neg a)) zero := by
  unfold eq add neg zero; dsimp only
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem neg_neg (a : Z) : eq (neg (neg a)) a := rfl

theorem neg_congr {a b : Z} (h : eq a b) : eq (neg a) (neg b) := by
  unfold eq at h ⊢; unfold neg; dsimp only
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact Eq.symm h

theorem neg_add (a b : Z) : eq (neg (add a b)) (add (neg a) (neg b)) := rfl

theorem add_congr {a1 a2 b1 b2 : Z} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (add a1 b1) (add a2 b2) := by
  unfold eq at ha hb ⊢; unfold add; dsimp only
  have h1 : (a1.p + b1.p) + (a2.n + b2.n) = (a1.p + a2.n) + (b1.p + b2.n) := by
    rw [Nat.add_assoc a1.p b1.p (a2.n + b2.n)]
    rw [← Nat.add_assoc b1.p a2.n b2.n]
    rw [Nat.add_comm b1.p a2.n]
    rw [Nat.add_assoc a2.n b1.p b2.n]
    rw [← Nat.add_assoc a1.p a2.n (b1.p + b2.n)]
  have h2 : (a2.p + b2.p) + (a1.n + b1.n) = (a2.p + a1.n) + (b2.p + b1.n) := by
    rw [Nat.add_assoc a2.p b2.p (a1.n + b1.n)]
    rw [← Nat.add_assoc b2.p a1.n b1.n]
    rw [Nat.add_comm b2.p a1.n]
    rw [Nat.add_assoc a1.n b2.p b1.n]
    rw [← Nat.add_assoc a2.p a1.n (b2.p + b1.n)]
  rw [h1, h2, ha, hb]

theorem sub_congr {a1 a2 b1 b2 : Z} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (sub a1 b1) (sub a2 b2) :=
  add_congr ha (neg_congr hb)

theorem sub_self (a : Z) : eq (sub a a) zero := add_neg a

theorem add_le_add {a1 a2 b1 b2 : Z} (ha : le a1 a2) (hb : le b1 b2) :
    le (add a1 b1) (add a2 b2) := by
  unfold le at ha hb ⊢; unfold add; dsimp only
  have h1 : (a1.p + b1.p) + (a2.n + b2.n) = (a1.p + a2.n) + (b1.p + b2.n) := by
    rw [Nat.add_assoc a1.p b1.p (a2.n + b2.n)]
    rw [← Nat.add_assoc b1.p a2.n b2.n]
    rw [Nat.add_comm b1.p a2.n]
    rw [Nat.add_assoc a2.n b1.p b2.n]
    rw [← Nat.add_assoc a1.p a2.n (b1.p + b2.n)]
  have h2 : (a2.p + b2.p) + (a1.n + b1.n) = (a2.p + a1.n) + (b2.p + b1.n) := by
    rw [Nat.add_assoc a2.p b2.p (a1.n + b1.n)]
    rw [← Nat.add_assoc b2.p a1.n b1.n]
    rw [Nat.add_comm b2.p a1.n]
    rw [Nat.add_assoc a1.n b2.p b1.n]
    rw [← Nat.add_assoc a2.p a1.n (b2.p + b1.n)]
  rw [h1, h2]
  exact Nat.add_le_add ha hb

theorem add_le_add_right {a b : Z} (h : le a b) (c : Z) : le (add a c) (add b c) :=
  add_le_add h (le_refl c)

theorem add_le_add_left {a b : Z} (h : le a b) (c : Z) : le (add c a) (add c b) :=
  add_le_add (le_refl c) h

theorem add_lt_add_right {a b : Z} (h : lt a b) (c : Z) : lt (add a c) (add b c) := by
  unfold lt at h ⊢; unfold add; dsimp only
  have h1 : (a.p + c.p) + (b.n + c.n) = (a.p + b.n) + (c.p + c.n) := by
    rw [Nat.add_assoc a.p c.p (b.n + c.n)]
    rw [← Nat.add_assoc c.p b.n c.n]
    rw [Nat.add_comm c.p b.n]
    rw [Nat.add_assoc b.n c.p c.n]
    rw [← Nat.add_assoc a.p b.n (c.p + c.n)]
  have h2 : (b.p + c.p) + (a.n + c.n) = (b.p + a.n) + (c.p + c.n) := by
    rw [Nat.add_assoc b.p c.p (a.n + c.n)]
    rw [← Nat.add_assoc c.p a.n c.n]
    rw [Nat.add_comm c.p a.n]
    rw [Nat.add_assoc a.n c.p c.n]
    rw [← Nat.add_assoc b.p a.n (c.p + c.n)]
  rw [h1, h2]
  exact nat_add_lt_add_right h (c.p + c.n)

theorem add_lt_add_left {a b : Z} (h : lt a b) (c : Z) : lt (add c a) (add c b) :=
  lt_congr (add_comm a c) (add_comm b c) (add_lt_add_right h c)

theorem le_of_add_le_add_right {a b c : Z} (h : le (add a c) (add b c)) : le a b := by
  unfold le at h ⊢; unfold add at h; dsimp only at h
  apply nat_le_of_add_le_add_right (c := c.p + c.n)
  have h1 : (a.p + c.p) + (b.n + c.n) = (a.p + b.n) + (c.p + c.n) := by
    rw [Nat.add_assoc a.p c.p (b.n + c.n)]
    rw [← Nat.add_assoc c.p b.n c.n]
    rw [Nat.add_comm c.p b.n]
    rw [Nat.add_assoc b.n c.p c.n]
    rw [← Nat.add_assoc a.p b.n (c.p + c.n)]
  have h2 : (b.p + c.p) + (a.n + c.n) = (b.p + a.n) + (c.p + c.n) := by
    rw [Nat.add_assoc b.p c.p (a.n + c.n)]
    rw [← Nat.add_assoc c.p a.n c.n]
    rw [Nat.add_comm c.p a.n]
    rw [Nat.add_assoc a.n c.p c.n]
    rw [← Nat.add_assoc b.p a.n (c.p + c.n)]
  rw [← h1, ← h2]
  exact h

theorem neg_le_neg {a b : Z} (h : le a b) : le (neg b) (neg a) := by
  unfold le at h ⊢; unfold neg; dsimp only
  rw [Nat.add_comm b.n a.p, Nat.add_comm a.n b.p]
  exact h

theorem neg_lt_neg {a b : Z} (h : lt a b) : lt (neg b) (neg a) := by
  unfold lt at h ⊢; unfold neg; dsimp only
  rw [Nat.add_comm b.n a.p, Nat.add_comm a.n b.p]
  exact h

theorem sub_nonneg_iff {a b : Z} : le zero (sub b a) ↔ le a b := by
  unfold le zero sub add neg; dsimp only
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm a.p b.n, Nat.add_comm b.p a.n]

theorem sub_pos_iff {a b : Z} : lt zero (sub b a) ↔ lt a b := by
  unfold lt zero sub add neg; dsimp only
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm a.p b.n, Nat.add_comm b.p a.n]

/-! ### Multiplicative ring laws for `Z` -/

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

theorem mul_comm (a b : Z) : eq (mul a b) (mul b a) := by
  unfold eq mul; dsimp only
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n,
      Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]

theorem mul_one (a : Z) : eq (mul a one) a := by
  unfold eq mul one; dsimp only
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.zero_add]

theorem one_mul (a : Z) : eq (mul one a) a :=
  eq_trans (mul_comm one a) (mul_one a)

theorem mul_zero (a : Z) : eq (mul a zero) zero := by
  unfold eq mul zero; dsimp only
  rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

theorem zero_mul (a : Z) : eq (mul zero a) zero :=
  eq_trans (mul_comm zero a) (mul_zero a)

theorem mul_neg (a b : Z) : eq (mul a (neg b)) (neg (mul a b)) := rfl

theorem neg_mul (a b : Z) : eq (mul (neg a) b) (neg (mul a b)) :=
  eq_trans (mul_comm (neg a) b) (eq_trans (mul_neg b a) (neg_congr (mul_comm b a)))

theorem left_distrib (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add; dsimp only
  rw [Nat.left_distrib a.p b.p c.p, Nat.left_distrib a.n b.n c.n,
      Nat.left_distrib a.p b.n c.n, Nat.left_distrib a.n b.p c.p]
  rw [nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n)]
  rw [nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem right_distrib (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) := by
  apply eq_trans (mul_comm (add a b) c)
  apply eq_trans (left_distrib c a b)
  exact add_congr (mul_comm c a) (mul_comm c b)

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eq mul; dsimp only
  have hp :
      (a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n =
      a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p) := by
    rw [nat_right_distrib, nat_right_distrib, Nat.left_distrib, Nat.left_distrib]
    rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [nat_add4_swap (a.p * (b.p * c.p)) (a.n * (b.n * c.p))
                      (a.p * (b.n * c.n)) (a.n * (b.p * c.n))]
    rw [Nat.add_comm (a.n * (b.n * c.p)) (a.n * (b.p * c.n))]
  have hn :
      (a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p =
      a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n) := by
    rw [nat_right_distrib, nat_right_distrib, Nat.left_distrib, Nat.left_distrib]
    rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [nat_add4_swap (a.p * (b.p * c.n)) (a.n * (b.n * c.n))
                      (a.p * (b.n * c.p)) (a.n * (b.p * c.p))]
    rw [Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  rw [hp, hn]

/-- Representation lemma: every nonneg `Z` equals `ofNat d` for some `d`. -/
theorem eq_ofNat_of_nonneg {a : Z} (h : le zero a) : ∃ d : Nat, eq a (ofNat d) := by
  unfold le zero at h; dsimp only at h
  rw [Nat.zero_add, Nat.add_zero] at h
  cases nat_le_iff_exists_add h with
  | intro d hd =>
    refine ⟨d, ?_⟩
    unfold eq ofNat; dsimp only
    rw [Nat.add_zero, Nat.add_comm d a.n]
    exact Eq.symm hd

/-- Representation lemma: every strictly positive `Z` equals `ofNat d` with `0 < d`. -/
theorem eq_ofNat_of_pos {a : Z} (h : lt zero a) : ∃ d : Nat, 0 < d ∧ eq a (ofNat d) := by
  unfold lt zero at h; dsimp only at h
  rw [Nat.zero_add, Nat.add_zero] at h
  cases nat_le_iff_exists_add h with
  | intro k hk =>
    refine ⟨Nat.succ k, Nat.zero_lt_succ k, ?_⟩
    unfold eq ofNat; dsimp only
    rw [Nat.add_zero]
    rw [Nat.succ_add] at hk
    rw [Nat.add_comm (Nat.succ k) a.n, Nat.add_succ]
    exact Eq.symm hk

theorem mul_congr_left {a1 a2 : Z} (ha : eq a1 a2) (b : Z) : eq (mul a1 b) (mul a2 b) := by
  unfold eq at ha ⊢; unfold mul; dsimp only
  have h1 : (a1.p * b.p + a1.n * b.n) + (a2.p * b.n + a2.n * b.p) =
            (a1.p + a2.n) * b.p + (a2.p + a1.n) * b.n := by
    rw [nat_right_distrib, nat_right_distrib]
    rw [Nat.add_comm (a2.p * b.n) (a2.n * b.p)]
    rw [nat_add4_swap (a1.p * b.p) (a1.n * b.n) (a2.n * b.p) (a2.p * b.n)]
    rw [Nat.add_comm (a1.n * b.n) (a2.p * b.n)]
  have h2 : (a2.p * b.p + a2.n * b.n) + (a1.p * b.n + a1.n * b.p) =
            (a2.p + a1.n) * b.p + (a1.p + a2.n) * b.n := by
    rw [nat_right_distrib, nat_right_distrib]
    rw [Nat.add_comm (a1.p * b.n) (a1.n * b.p)]
    rw [nat_add4_swap (a2.p * b.p) (a2.n * b.n) (a1.n * b.p) (a1.p * b.n)]
    rw [Nat.add_comm (a2.n * b.n) (a1.p * b.n)]
  rw [h1, h2, ha]

theorem mul_congr {a1 a2 b1 b2 : Z} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (mul a1 b1) (mul a2 b2) := by
  apply eq_trans (mul_congr_left ha b1)
  apply eq_trans (mul_comm a2 b1)
  apply eq_trans (mul_congr_left hb a2)
  exact mul_comm b2 a2

theorem mul_ofNat_eq (a : Z) (n : Nat) : eq (mul a (ofNat n)) ⟨a.p * n, a.n * n⟩ := by
  unfold eq mul ofNat; dsimp only
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.zero_add]

theorem mul_le_mul_of_nonneg_right {a b c : Z} (hab : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  cases eq_ofNat_of_nonneg hc with
  | intro d hd =>
    apply le_congr (mul_congr (eq_refl a) (eq_symm hd)) (mul_congr (eq_refl b) (eq_symm hd))
    apply le_congr (eq_symm (mul_ofNat_eq a d)) (eq_symm (mul_ofNat_eq b d))
    unfold le at hab ⊢; dsimp only
    rw [← nat_right_distrib, ← nat_right_distrib]
    exact nat_mul_le_mul_right hab d

theorem mul_le_mul_of_nonneg_left {a b c : Z} (hab : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) :=
  le_congr (mul_comm a c) (mul_comm b c) (mul_le_mul_of_nonneg_right hab hc)

theorem mul_lt_mul_of_pos_right {a b c : Z} (hab : lt a b) (hc : lt zero c) :
    lt (mul a c) (mul b c) := by
  cases eq_ofNat_of_pos hc with
  | intro d hd =>
    apply lt_congr (mul_congr (eq_refl a) (eq_symm hd.2)) (mul_congr (eq_refl b) (eq_symm hd.2))
    apply lt_congr (eq_symm (mul_ofNat_eq a d)) (eq_symm (mul_ofNat_eq b d))
    unfold lt at hab ⊢; dsimp only
    rw [← nat_right_distrib, ← nat_right_distrib]
    exact nat_mul_lt_mul_of_pos_right hab hd.1

theorem mul_lt_mul_of_pos_left {a b c : Z} (hab : lt a b) (hc : lt zero c) :
    lt (mul c a) (mul c b) :=
  lt_congr (mul_comm a c) (mul_comm b c) (mul_lt_mul_of_pos_right hab hc)

theorem mul_pos {a b : Z} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) :=
  lt_congr (zero_mul b) (eq_refl _) (mul_lt_mul_of_pos_right ha hb)

theorem mul_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (mul a b) :=
  le_congr (zero_mul b) (eq_refl _) (mul_le_mul_of_nonneg_right ha hb)

theorem mul_lt_of_pos_of_neg {a b : Z} (ha : lt zero a) (hb : lt b zero) : lt (mul a b) zero := by
  have hb' : lt zero (neg b) := neg_lt_neg hb
  have h1 : lt zero (mul a (neg b)) := mul_pos ha hb'
  have h2 : lt zero (neg (mul a b)) := lt_congr (eq_refl zero) (mul_neg a b) h1
  exact neg_lt_neg h2

theorem mul_lt_of_neg_of_pos {a b : Z} (ha : lt a zero) (hb : lt zero b) : lt (mul a b) zero :=
  lt_congr (mul_comm b a) (eq_refl zero) (mul_lt_of_pos_of_neg hb ha)

theorem mul_pos_of_neg_of_neg {a b : Z} (ha : lt a zero) (hb : lt b zero) : lt zero (mul a b) := by
  have ha' : lt zero (neg a) := neg_lt_neg ha
  have hb' : lt zero (neg b) := neg_lt_neg hb
  have h1 : lt zero (mul (neg a) (neg b)) := mul_pos ha' hb'
  have h2 : eq (mul (neg a) (neg b)) (mul a b) :=
    eq_trans (neg_mul a (neg b)) (eq_trans (neg_congr (mul_neg a b)) (neg_neg (mul a b)))
  exact lt_congr (eq_refl zero) h2 h1

theorem mul_right_cancel {a b c : Z} (hc : ¬ eq c zero) (h : eq (mul a c) (mul b c)) : eq a b := by
  cases lt_trichotomy c zero with
  | inl hc_neg =>
    have hnc : lt zero (neg c) := neg_lt_neg hc_neg
    have h' : eq (mul a (neg c)) (mul b (neg c)) :=
      eq_trans (mul_neg a c) (eq_trans (neg_congr h) (eq_symm (mul_neg b c)))
    cases lt_trichotomy a b with
    | inl hab =>
      exact False.elim (ne_of_lt (mul_lt_mul_of_pos_right hab hnc) h')
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hba =>
        exact False.elim (ne_of_gt (mul_lt_mul_of_pos_right hba hnc) h')
  | inr hc_ge =>
    cases hc_ge with
    | inl hc0 => exact False.elim (hc hc0)
    | inr hc_pos =>
      cases lt_trichotomy a b with
      | inl hab =>
        exact False.elim (ne_of_lt (mul_lt_mul_of_pos_right hab hc_pos) h)
      | inr hge =>
        cases hge with
        | inl heq => exact heq
        | inr hba =>
          exact False.elim (ne_of_gt (mul_lt_mul_of_pos_right hba hc_pos) h)

theorem mul_eq_zero_of_left {a b : Z} (h : eq a zero) : eq (mul a b) zero :=
  eq_trans (mul_congr_left h b) (zero_mul b)

theorem mul_eq_zero_of_right {a b : Z} (h : eq b zero) : eq (mul a b) zero :=
  eq_trans (mul_comm a b) (mul_eq_zero_of_left h)

theorem eq_zero_or_eq_zero_of_mul_eq_zero {a b : Z} (h : eq (mul a b) zero) :
    eq a zero ∨ eq b zero := by
  cases lt_trichotomy b zero with
  | inl hb_neg =>
    left
    exact mul_right_cancel (ne_of_lt hb_neg) (eq_trans h (eq_symm (zero_mul b)))
  | inr hb_ge =>
    cases hb_ge with
    | inl hb0 => exact Or.inr hb0
    | inr hb_pos =>
      left
      exact mul_right_cancel (ne_of_gt hb_pos) (eq_trans h (eq_symm (zero_mul b)))

theorem sq_nonneg (a : Z) : le zero (mul a a) := by
  cases lt_trichotomy a zero with
  | inl ha => exact le_of_lt (mul_pos_of_neg_of_neg ha ha)
  | inr ha =>
    cases ha with
    | inl h0 => exact le_of_eq (eq_symm (mul_eq_zero_of_left h0))
    | inr hp => exact le_of_lt (mul_pos hp hp)

/-! ### Absolute value theorems for `Z` -/

theorem abs_eq_neg_of_le_zero {a : Z} (h : le a zero) : abs a = neg a := by
  unfold le zero at h; dsimp only at h
  rw [Nat.add_zero, Nat.zero_add] at h
  unfold abs neg
  split
  · rfl
  · rename_i hnot; exact absurd h hnot

theorem abs_eq_self_of_nonneg {a : Z} (h : le zero a) : eq (abs a) a := by
  unfold le zero at h; dsimp only at h
  rw [Nat.zero_add, Nat.add_zero] at h
  unfold abs
  split
  · rename_i hle
    have heq : a.p = a.n := Nat.le_antisymm hle h
    unfold eq; dsimp only
    rw [heq]
  · exact eq_refl a

theorem abs_nonneg (a : Z) : le zero (abs a) := by
  cases le_total a zero with
  | inl h =>
    rw [abs_eq_neg_of_le_zero h]
    exact neg_le_neg h
  | inr h =>
    exact le_congr (eq_refl zero) (eq_symm (abs_eq_self_of_nonneg h)) h

theorem le_abs (a : Z) : le a (abs a) := by
  cases le_total a zero with
  | inl h =>
    exact le_trans h (abs_nonneg a)
  | inr h =>
    exact le_of_eq (eq_symm (abs_eq_self_of_nonneg h))

theorem neg_le_abs (a : Z) : le (neg a) (abs a) := by
  cases le_total a zero with
  | inl h =>
    rw [abs_eq_neg_of_le_zero h]
    exact le_refl (neg a)
  | inr h =>
    have hna : le (neg a) zero := neg_le_neg h
    exact le_trans hna (abs_nonneg a)

theorem abs_le_of_le_of_neg_le {a b : Z} (h1 : le a b) (h2 : le (neg a) b) : le (abs a) b := by
  cases le_total a zero with
  | inl h =>
    rw [abs_eq_neg_of_le_zero h]
    exact h2
  | inr h =>
    exact le_congr (eq_symm (abs_eq_self_of_nonneg h)) (eq_refl b) h1

theorem abs_congr {a b : Z} (h : eq a b) : eq (abs a) (abs b) := by
  apply le_antisymm
  · apply abs_le_of_le_of_neg_le
    · exact le_congr (eq_symm h) (eq_refl _) (le_abs b)
    · exact le_congr (neg_congr (eq_symm h)) (eq_refl _) (neg_le_abs b)
  · apply abs_le_of_le_of_neg_le
    · exact le_congr h (eq_refl _) (le_abs a)
    · exact le_congr (neg_congr h) (eq_refl _) (neg_le_abs a)

theorem abs_neg (a : Z) : eq (abs (neg a)) (abs a) := by
  apply le_antisymm
  · apply abs_le_of_le_of_neg_le
    · exact neg_le_abs a
    · exact le_congr (eq_symm (neg_neg a)) (eq_refl _) (le_abs a)
  · apply abs_le_of_le_of_neg_le
    · exact le_congr (neg_neg a) (eq_refl _) (neg_le_abs (neg a))
    · exact le_abs (neg a)

theorem abs_add_le (a b : Z) : le (abs (add a b)) (add (abs a) (abs b)) := by
  apply abs_le_of_le_of_neg_le
  · exact add_le_add (le_abs a) (le_abs b)
  · exact add_le_add (neg_le_abs a) (neg_le_abs b)

theorem abs_mul (a b : Z) : eq (abs (mul a b)) (mul (abs a) (abs b)) := by
  cases le_total a zero with
  | inl ha =>
    cases le_total b zero with
    | inl hb =>
      rw [abs_eq_neg_of_le_zero ha, abs_eq_neg_of_le_zero hb]
      have hnn : le zero (mul a b) := by
        have h1 := mul_nonneg (neg_le_neg ha) (neg_le_neg hb)
        have heq : eq (mul (neg a) (neg b)) (mul a b) :=
          eq_trans (neg_mul a (neg b)) (eq_trans (neg_congr (mul_neg a b)) (neg_neg (mul a b)))
        exact le_congr (eq_refl zero) heq h1
      apply eq_trans (abs_eq_self_of_nonneg hnn)
      exact eq_symm (eq_trans (neg_mul a (neg b))
        (eq_trans (neg_congr (mul_neg a b)) (neg_neg (mul a b))))
    | inr hb =>
      rw [abs_eq_neg_of_le_zero ha]
      have h1 : le zero (mul (neg a) b) := mul_nonneg (neg_le_neg ha) hb
      have hnp : le (mul a b) zero := by
        have h2 : le zero (neg (mul a b)) := le_congr (eq_refl zero) (neg_mul a b) h1
        exact neg_le_neg h2
      rw [abs_eq_neg_of_le_zero hnp]
      exact eq_trans (eq_symm (neg_mul a b)) (mul_congr (eq_refl _) (eq_symm (abs_eq_self_of_nonneg hb)))
  | inr ha =>
    cases le_total b zero with
    | inl hb =>
      rw [abs_eq_neg_of_le_zero hb]
      have h1 : le zero (mul a (neg b)) := mul_nonneg ha (neg_le_neg hb)
      have hnp : le (mul a b) zero := by
        have h2 : le zero (neg (mul a b)) := le_congr (eq_refl zero) (mul_neg a b) h1
        exact neg_le_neg h2
      rw [abs_eq_neg_of_le_zero hnp]
      exact eq_trans (eq_symm (mul_neg a b)) (mul_congr (eq_symm (abs_eq_self_of_nonneg ha)) (eq_refl _))
    | inr hb =>
      have hnn : le zero (mul a b) := mul_nonneg ha hb
      exact eq_trans (abs_eq_self_of_nonneg hnn)
        (mul_congr (eq_symm (abs_eq_self_of_nonneg ha)) (eq_symm (abs_eq_self_of_nonneg hb)))

theorem eq_zero_of_abs_eq_zero {a : Z} (h : eq (abs a) zero) : eq a zero := by
  have h1 : le a zero := le_trans (le_abs a) (le_of_eq h)
  have h2 : le (neg a) zero := le_trans (neg_le_abs a) (le_of_eq h)
  exact le_antisymm h1 (neg_le_neg h2)

end Z

/-! ## Section 3: Constructive Exact Rational `Q` -/

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure Q where
  num : Z
  den : Nat
  den_pos : 0 < den

namespace Q

def ofZ (z : Z) : Q := ⟨z, 1, Nat.zero_lt_succ 0⟩
def ofNat (n : Nat) : Q := ofZ (Z.ofNat n)
def zero : Q := ofZ Z.zero
def one : Q := ofZ Z.one

def add (a b : Q) : Q :=
  ⟨Z.add (Z.mul a.num (Z.ofNat b.den)) (Z.mul b.num (Z.ofNat a.den)),
   a.den * b.den,
   nat_mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨Z.neg a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨Z.mul a.num b.num, a.den * b.den, nat_mul_pos a.den_pos b.den_pos⟩

def abs (a : Q) : Q := ⟨Z.abs a.num, a.den, a.den_pos⟩

def eq (a b : Q) : Prop :=
  Z.eq (Z.mul a.num (Z.ofNat b.den)) (Z.mul b.num (Z.ofNat a.den))

def le (a b : Q) : Prop :=
  Z.le (Z.mul a.num (Z.ofNat b.den)) (Z.mul b.num (Z.ofNat a.den))

def lt (a b : Q) : Prop :=
  Z.lt (Z.mul a.num (Z.ofNat b.den)) (Z.mul b.num (Z.ofNat a.den))

def max (a b : Q) : Q :=
  if a.num.p * b.den + b.num.n * a.den ≤ b.num.p * a.den + a.num.n * b.den
  then b else a

def pow (a : Q) : Nat → Q
  | 0 => one
  | Nat.succ k => mul (pow a k) a

theorem ofNat_pos {n : Nat} (hn : 0 < n) : Z.lt Z.zero (Z.ofNat n) := by
  unfold Z.lt Z.zero Z.ofNat; dsimp only
  rw [Nat.zero_add, Nat.add_zero]
  exact hn

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ¬ Z.eq (Z.ofNat n) Z.zero :=
  Z.ne_of_gt (ofNat_pos hn)

theorem ofNat_mul (m n : Nat) : Z.eq (Z.ofNat (m * n)) (Z.mul (Z.ofNat m) (Z.ofNat n)) := by
  unfold Z.eq Z.ofNat Z.mul; dsimp only
  rw [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.add_zero]

/-! ### Equivalence and order on `Q` -/

theorem eq_refl (a : Q) : eq a a := Z.eq_refl _

theorem eq_symm {a b : Q} (h : eq a b) : eq b a := Z.eq_symm h

theorem eq_trans {a b c : Q} (hab : eq a b) (hbc : eq b c) : eq a c := by
  unfold eq at hab hbc ⊢
  apply Z.mul_right_cancel (c := Z.ofNat b.den) (ofNat_ne_zero b.den_pos)
  have h1 : Z.eq (Z.mul (Z.mul a.num (Z.ofNat c.den)) (Z.ofNat b.den))
                 (Z.mul (Z.mul a.num (Z.ofNat b.den)) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_assoc a.num (Z.ofNat c.den) (Z.ofNat b.den))
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm (Z.ofNat c.den) (Z.ofNat b.den)))
    exact Z.eq_symm (Z.mul_assoc a.num (Z.ofNat b.den) (Z.ofNat c.den))
  have h2 : Z.eq (Z.mul (Z.mul b.num (Z.ofNat a.den)) (Z.ofNat c.den))
                 (Z.mul (Z.mul b.num (Z.ofNat c.den)) (Z.ofNat a.den)) := by
    apply Z.eq_trans (Z.mul_assoc b.num (Z.ofNat a.den) (Z.ofNat c.den))
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm (Z.ofNat a.den) (Z.ofNat c.den)))
    exact Z.eq_symm (Z.mul_assoc b.num (Z.ofNat c.den) (Z.ofNat a.den))
  have h3 : Z.eq (Z.mul (Z.mul c.num (Z.ofNat b.den)) (Z.ofNat a.den))
                 (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) := by
    apply Z.eq_trans (Z.mul_assoc c.num (Z.ofNat b.den) (Z.ofNat a.den))
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm (Z.ofNat b.den) (Z.ofNat a.den)))
    exact Z.eq_symm (Z.mul_assoc c.num (Z.ofNat a.den) (Z.ofNat b.den))
  exact Z.eq_trans h1
    (Z.eq_trans (Z.mul_congr hab (Z.eq_refl _))
      (Z.eq_trans h2
        (Z.eq_trans (Z.mul_congr hbc (Z.eq_refl _)) h3)))

theorem le_refl (a : Q) : le a a := Z.le_refl _

theorem le_of_eq {a b : Q} (h : eq a b) : le a b := Z.le_of_eq h

theorem le_antisymm {a b : Q} (hab : le a b) (hba : le b a) : eq a b :=
  Z.le_antisymm hab hba

theorem le_total (a b : Q) : le a b ∨ le b a := Z.le_total _ _

theorem lt_trichotomy (a b : Q) : lt a b ∨ eq a b ∨ lt b a := Z.lt_trichotomy _ _

theorem lt_irrefl (a : Q) : ¬ lt a a := Z.lt_irrefl _

theorem le_of_lt {a b : Q} (h : lt a b) : le a b := Z.le_of_lt h

theorem ne_of_lt {a b : Q} (h : lt a b) : ¬ eq a b := Z.ne_of_lt h

theorem ne_of_gt {a b : Q} (h : lt b a) : ¬ eq a b := Z.ne_of_gt h

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  have hbd : Z.lt Z.zero (Z.ofNat b.den) := ofNat_pos b.den_pos
  have had : Z.le Z.zero (Z.ofNat a.den) := Z.le_of_lt (ofNat_pos a.den_pos)
  have hcd : Z.le Z.zero (Z.ofNat c.den) := Z.le_of_lt (ofNat_pos c.den_pos)
  have h1 := Z.mul_le_mul_of_nonneg_right hab hcd
  have h2 := Z.mul_le_mul_of_nonneg_right hbc had
  have eq1 : Z.eq (Z.mul (Z.mul a.num (Z.ofNat c.den)) (Z.ofNat b.den))
                  (Z.mul (Z.mul a.num (Z.ofNat b.den)) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_assoc _ _ _)
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm _ _))
    exact Z.eq_symm (Z.mul_assoc _ _ _)
  have eq2 : Z.eq (Z.mul (Z.mul b.num (Z.ofNat a.den)) (Z.ofNat c.den))
                  (Z.mul (Z.mul b.num (Z.ofNat c.den)) (Z.ofNat a.den)) := by
    apply Z.eq_trans (Z.mul_assoc _ _ _)
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm _ _))
    exact Z.eq_symm (Z.mul_assoc _ _ _)
  have eq3 : Z.eq (Z.mul (Z.mul c.num (Z.ofNat b.den)) (Z.ofNat a.den))
                  (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) := by
    apply Z.eq_trans (Z.mul_assoc _ _ _)
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm _ _))
    exact Z.eq_symm (Z.mul_assoc _ _ _)
  have htot : Z.le (Z.mul (Z.mul a.num (Z.ofNat c.den)) (Z.ofNat b.den))
                   (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) :=
    Z.le_trans (Z.le_of_eq eq1)
      (Z.le_trans h1
        (Z.le_trans (Z.le_of_eq eq2)
          (Z.le_trans h2 (Z.le_of_eq eq3))))
  cases Z.lt_trichotomy (Z.mul a.num (Z.ofNat c.den)) (Z.mul c.num (Z.ofNat a.den)) with
  | inl hlt => exact Z.le_of_lt hlt
  | inr hge =>
    cases hge with
    | inl heq => exact Z.le_of_eq heq
    | inr hgt =>
      exact False.elim (Z.not_lt_of_le htot (Z.mul_lt_mul_of_pos_right hgt hbd))

theorem lt_of_lt_of_le {a b c : Q} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold lt at hab ⊢; unfold le at hbc
  have hbd : Z.lt Z.zero (Z.ofNat b.den) := ofNat_pos b.den_pos
  have had : Z.le Z.zero (Z.ofNat a.den) := Z.le_of_lt (ofNat_pos a.den_pos)
  have hcd : Z.lt Z.zero (Z.ofNat c.den) := ofNat_pos c.den_pos
  have h1 := Z.mul_lt_mul_of_pos_right hab hcd
  have h2 := Z.mul_le_mul_of_nonneg_right hbc had
  have eq1 : Z.eq (Z.mul (Z.mul a.num (Z.ofNat c.den)) (Z.ofNat b.den))
                  (Z.mul (Z.mul a.num (Z.ofNat b.den)) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_assoc _ _ _)
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm _ _))
    exact Z.eq_symm (Z.mul_assoc _ _ _)
  have eq2 : Z.eq (Z.mul (Z.mul b.num (Z.ofNat a.den)) (Z.ofNat c.den))
                  (Z.mul (Z.mul b.num (Z.ofNat c.den)) (Z.ofNat a.den)) := by
    apply Z.eq_trans (Z.mul_assoc _ _ _)
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm _ _))
    exact Z.eq_symm (Z.mul_assoc _ _ _)
  have eq3 : Z.eq (Z.mul (Z.mul c.num (Z.ofNat b.den)) (Z.ofNat a.den))
                  (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) := by
    apply Z.eq_trans (Z.mul_assoc _ _ _)
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm _ _))
    exact Z.eq_symm (Z.mul_assoc _ _ _)
  have htot : Z.lt (Z.mul (Z.mul a.num (Z.ofNat c.den)) (Z.ofNat b.den))
                   (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) :=
    Z.lt_of_le_of_lt (Z.le_of_eq eq1)
      (Z.lt_of_lt_of_le h1
        (Z.le_trans (Z.le_of_eq eq2)
          (Z.le_trans h2 (Z.le_of_eq eq3))))
  cases Z.lt_trichotomy (Z.mul a.num (Z.ofNat c.den)) (Z.mul c.num (Z.ofNat a.den)) with
  | inl hlt => exact hlt
  | inr hge =>
    have hle : Z.le (Z.mul c.num (Z.ofNat a.den)) (Z.mul a.num (Z.ofNat c.den)) := by
      cases hge with
      | inl heq => exact Z.le_of_eq (Z.eq_symm heq)
      | inr hgt => exact Z.le_of_lt hgt
    exact False.elim (Z.not_lt_of_le (Z.mul_le_mul_of_nonneg_right hle (Z.le_of_lt hbd)) htot)

theorem lt_of_le_of_lt {a b c : Q} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le at hab; unfold lt at hbc ⊢
  have hbd : Z.lt Z.zero (Z.ofNat b.den) := ofNat_pos b.den_pos
  have had : Z.lt Z.zero (Z.ofNat a.den) := ofNat_pos a.den_pos
  have hcd : Z.le Z.zero (Z.ofNat c.den) := Z.le_of_lt (ofNat_pos c.den_pos)
  have h1 := Z.mul_le_mul_of_nonneg_right hab hcd
  have h2 := Z.mul_lt_mul_of_pos_right hbc had
  have eq1 : Z.eq (Z.mul (Z.mul a.num (Z.ofNat c.den)) (Z.ofNat b.den))
                  (Z.mul (Z.mul a.num (Z.ofNat b.den)) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_assoc _ _ _)
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm _ _))
    exact Z.eq_symm (Z.mul_assoc _ _ _)
  have eq2 : Z.eq (Z.mul (Z.mul b.num (Z.ofNat a.den)) (Z.ofNat c.den))
                  (Z.mul (Z.mul b.num (Z.ofNat c.den)) (Z.ofNat a.den)) := by
    apply Z.eq_trans (Z.mul_assoc _ _ _)
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm _ _))
    exact Z.eq_symm (Z.mul_assoc _ _ _)
  have eq3 : Z.eq (Z.mul (Z.mul c.num (Z.ofNat b.den)) (Z.ofNat a.den))
                  (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) := by
    apply Z.eq_trans (Z.mul_assoc _ _ _)
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (Z.mul_comm _ _))
    exact Z.eq_symm (Z.mul_assoc _ _ _)
  have htot : Z.lt (Z.mul (Z.mul a.num (Z.ofNat c.den)) (Z.ofNat b.den))
                   (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) :=
    Z.lt_of_le_of_lt (Z.le_trans (Z.le_of_eq eq1) (Z.le_trans h1 (Z.le_of_eq eq2)))
      (Z.lt_of_lt_of_le h2 (Z.le_of_eq eq3))
  cases Z.lt_trichotomy (Z.mul a.num (Z.ofNat c.den)) (Z.mul c.num (Z.ofNat a.den)) with
  | inl hlt => exact hlt
  | inr hge =>
    have hle : Z.le (Z.mul c.num (Z.ofNat a.den)) (Z.mul a.num (Z.ofNat c.den)) := by
      cases hge with
      | inl heq => exact Z.le_of_eq (Z.eq_symm heq)
      | inr hgt => exact Z.le_of_lt hgt
    exact False.elim (Z.not_lt_of_le (Z.mul_le_mul_of_nonneg_right hle (Z.le_of_lt hbd)) htot)

theorem lt_trans {a b c : Q} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem le_congr {a1 a2 b1 b2 : Q} (ha : eq a1 a2) (hb : eq b1 b2) (h : le a1 b1) : le a2 b2 :=
  le_trans (le_of_eq (eq_symm ha)) (le_trans h (le_of_eq hb))

theorem lt_congr {a1 a2 b1 b2 : Q} (ha : eq a1 a2) (hb : eq b1 b2) (h : lt a1 b1) : lt a2 b2 :=
  lt_of_le_of_lt (le_of_eq (eq_symm ha)) (lt_of_lt_of_le h (le_of_eq hb))

theorem not_lt_of_le {a b : Q} (h : le b a) : ¬ lt a b := by
  intro hlt
  exact lt_irrefl a (lt_of_lt_of_le hlt h)

/-! ### Ring & order operations on `Q` -/

theorem add_comm (a b : Q) : eq (add a b) (add b a) := by
  unfold eq add; dsimp only
  rw [Nat.mul_comm b.den a.den]
  exact Z.mul_congr (Z.add_comm _ _) (Z.eq_refl _)

private theorem z_mul_swap (x y z : Z) :
    Z.eq (Z.mul (Z.mul x y) z) (Z.mul (Z.mul x z) y) := by
  apply Z.eq_trans (Z.mul_assoc x y z)
  apply Z.eq_trans (Z.mul_congr (Z.eq_refl x) (Z.mul_comm y z))
  exact Z.eq_symm (Z.mul_assoc x z y)

theorem add_assoc (a b c : Q) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add; dsimp only
  have hl : Z.eq
      (Z.mul (Z.add (Z.mul (Z.add (Z.mul a.num (Z.ofNat b.den)) (Z.mul b.num (Z.ofNat a.den))) (Z.ofNat c.den))
                    (Z.mul c.num (Z.ofNat (a.den * b.den))))
             (Z.ofNat (a.den * (b.den * c.den))))
      (Z.mul (Z.add (Z.add (Z.mul (Z.mul a.num (Z.ofNat b.den)) (Z.ofNat c.den))
                           (Z.mul (Z.mul b.num (Z.ofNat a.den)) (Z.ofNat c.den)))
                    (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)))
             (Z.ofNat (a.den * (b.den * c.den)))) := by
    apply Z.mul_congr _ (Z.eq_refl _)
    apply Z.add_congr (Z.right_distrib _ _ _)
    exact Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den b.den))
      (Z.eq_symm (Z.mul_assoc _ _ _))
  have hr : Z.eq
      (Z.mul (Z.add (Z.mul a.num (Z.ofNat (b.den * c.den)))
                    (Z.mul (Z.add (Z.mul b.num (Z.ofNat c.den)) (Z.mul c.num (Z.ofNat b.den))) (Z.ofNat a.den)))
             (Z.ofNat ((a.den * b.den) * c.den)))
      (Z.mul (Z.add (Z.mul (Z.mul a.num (Z.ofNat b.den)) (Z.ofNat c.den))
                    (Z.add (Z.mul (Z.mul b.num (Z.ofNat a.den)) (Z.ofNat c.den))
                           (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den))))
             (Z.ofNat (a.den * (b.den * c.den)))) := by
    rw [nat_mul_assoc a.den b.den c.den]
    apply Z.mul_congr _ (Z.eq_refl _)
    apply Z.add_congr
    · exact Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul b.den c.den))
        (Z.eq_symm (Z.mul_assoc _ _ _))
    · apply Z.eq_trans (Z.right_distrib _ _ _)
      exact Z.add_congr (z_mul_swap _ _ _) (z_mul_swap _ _ _)
  exact Z.eq_trans hl (Z.eq_trans (Z.mul_congr (Z.add_assoc _ _ _) (Z.eq_refl _)) (Z.eq_symm hr))

theorem add_zero (a : Q) : eq (add a zero) a := by
  unfold eq add zero ofZ; dsimp only
  rw [Nat.mul_one]
  apply Z.mul_congr _ (Z.eq_refl _)
  apply Z.eq_trans (Z.add_congr (Z.mul_one a.num) (Z.zero_mul _))
  exact Z.add_zero a.num

theorem zero_add (a : Q) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

theorem neg_congr {a b : Q} (h : eq a b) : eq (neg a) (neg b) := by
  unfold eq at h ⊢; unfold neg; dsimp only
  exact Z.eq_trans (Z.neg_mul _ _) (Z.eq_trans (Z.neg_congr h) (Z.eq_symm (Z.neg_mul _ _)))

theorem neg_neg (a : Q) : eq (neg (neg a)) a := by
  unfold eq neg; dsimp only
  exact Z.mul_congr (Z.neg_neg a.num) (Z.eq_refl _)

theorem add_neg (a : Q) : eq (add a (neg a)) zero := by
  unfold eq add neg zero ofZ; dsimp only
  apply Z.eq_trans (Z.mul_one _)
  apply Z.eq_trans (Z.add_congr (Z.eq_refl _) (Z.neg_mul _ _))
  exact Z.eq_trans (Z.add_neg _) (Z.eq_symm (Z.zero_mul _))

theorem sub_self (a : Q) : eq (sub a a) zero := add_neg a

theorem neg_add (a b : Q) : eq (neg (add a b)) (add (neg a) (neg b)) := by
  unfold eq neg add; dsimp only
  apply Z.mul_congr _ (Z.eq_refl _)
  apply Z.eq_trans (Z.neg_add _ _)
  exact Z.add_congr (Z.eq_symm (Z.neg_mul _ _)) (Z.eq_symm (Z.neg_mul _ _))

theorem add_congr_left {a1 a2 : Q} (ha : eq a1 a2) (b : Q) : eq (add a1 b) (add a2 b) := by
  unfold eq at ha ⊢; unfold add; dsimp only
  have h1 : Z.eq
      (Z.mul (Z.add (Z.mul a1.num (Z.ofNat b.den)) (Z.mul b.num (Z.ofNat a1.den))) (Z.ofNat (a2.den * b.den)))
      (Z.add (Z.mul (Z.mul (Z.mul a1.num (Z.ofNat a2.den)) (Z.ofNat b.den)) (Z.ofNat b.den))
             (Z.mul (Z.mul (Z.mul b.num (Z.ofNat a1.den)) (Z.ofNat a2.den)) (Z.ofNat b.den))) := by
    apply Z.eq_trans (Z.right_distrib _ _ _)
    apply Z.add_congr
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a2.den b.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a2.den b.den))
      exact Z.eq_symm (Z.mul_assoc _ _ _)
  have h2 : Z.eq
      (Z.mul (Z.add (Z.mul a2.num (Z.ofNat b.den)) (Z.mul b.num (Z.ofNat a2.den))) (Z.ofNat (a1.den * b.den)))
      (Z.add (Z.mul (Z.mul (Z.mul a2.num (Z.ofNat a1.den)) (Z.ofNat b.den)) (Z.ofNat b.den))
             (Z.mul (Z.mul (Z.mul b.num (Z.ofNat a1.den)) (Z.ofNat a2.den)) (Z.ofNat b.den))) := by
    apply Z.eq_trans (Z.right_distrib _ _ _)
    apply Z.add_congr
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a1.den b.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a1.den b.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  apply Z.eq_trans h1
  apply Z.eq_trans _ (Z.eq_symm h2)
  exact Z.add_congr (Z.mul_congr (Z.mul_congr ha (Z.eq_refl _)) (Z.eq_refl _)) (Z.eq_refl _)

theorem add_congr {a1 a2 b1 b2 : Q} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (add a1 b1) (add a2 b2) :=
  eq_trans (add_congr_left ha b1)
    (eq_trans (add_comm a2 b1)
      (eq_trans (add_congr_left hb a2) (add_comm b2 a2)))

theorem sub_congr {a1 a2 b1 b2 : Q} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (sub a1 b1) (sub a2 b2) :=
  add_congr ha (neg_congr hb)

theorem add_le_add_right {a b : Q} (hab : le a b) (c : Q) : le (add a c) (add b c) := by
  unfold le at hab ⊢; unfold add; dsimp only
  have h1 : Z.eq
      (Z.mul (Z.add (Z.mul a.num (Z.ofNat c.den)) (Z.mul c.num (Z.ofNat a.den))) (Z.ofNat (b.den * c.den)))
      (Z.add (Z.mul (Z.mul (Z.mul a.num (Z.ofNat b.den)) (Z.ofNat c.den)) (Z.ofNat c.den))
             (Z.mul (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) (Z.ofNat c.den))) := by
    apply Z.eq_trans (Z.right_distrib _ _ _)
    apply Z.add_congr
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul b.den c.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul b.den c.den))
      exact Z.eq_symm (Z.mul_assoc _ _ _)
  have h2 : Z.eq
      (Z.mul (Z.add (Z.mul b.num (Z.ofNat c.den)) (Z.mul c.num (Z.ofNat b.den))) (Z.ofNat (a.den * c.den)))
      (Z.add (Z.mul (Z.mul (Z.mul b.num (Z.ofNat a.den)) (Z.ofNat c.den)) (Z.ofNat c.den))
             (Z.mul (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) (Z.ofNat c.den))) := by
    apply Z.eq_trans (Z.right_distrib _ _ _)
    apply Z.add_congr
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den c.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den c.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  have hcd : Z.le Z.zero (Z.ofNat c.den) := Z.le_of_lt (ofNat_pos c.den_pos)
  have hm := Z.mul_le_mul_of_nonneg_right (Z.mul_le_mul_of_nonneg_right hab hcd) hcd
  exact Z.le_congr (Z.eq_symm h1) (Z.eq_symm h2) (Z.add_le_add_right hm _)

theorem add_le_add_left {a b : Q} (hab : le a b) (c : Q) : le (add c a) (add c b) :=
  le_congr (add_comm a c) (add_comm b c) (add_le_add_right hab c)

theorem add_le_add {a1 a2 b1 b2 : Q} (ha : le a1 a2) (hb : le b1 b2) :
    le (add a1 b1) (add a2 b2) :=
  le_trans (add_le_add_right ha b1) (add_le_add_left hb a2)

theorem add_lt_add_right {a b : Q} (hab : lt a b) (c : Q) : lt (add a c) (add b c) := by
  unfold lt at hab ⊢; unfold add; dsimp only
  have h1 : Z.eq
      (Z.mul (Z.add (Z.mul a.num (Z.ofNat c.den)) (Z.mul c.num (Z.ofNat a.den))) (Z.ofNat (b.den * c.den)))
      (Z.add (Z.mul (Z.mul (Z.mul a.num (Z.ofNat b.den)) (Z.ofNat c.den)) (Z.ofNat c.den))
             (Z.mul (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) (Z.ofNat c.den))) := by
    apply Z.eq_trans (Z.right_distrib _ _ _)
    apply Z.add_congr
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul b.den c.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul b.den c.den))
      exact Z.eq_symm (Z.mul_assoc _ _ _)
  have h2 : Z.eq
      (Z.mul (Z.add (Z.mul b.num (Z.ofNat c.den)) (Z.mul c.num (Z.ofNat b.den))) (Z.ofNat (a.den * c.den)))
      (Z.add (Z.mul (Z.mul (Z.mul b.num (Z.ofNat a.den)) (Z.ofNat c.den)) (Z.ofNat c.den))
             (Z.mul (Z.mul (Z.mul c.num (Z.ofNat a.den)) (Z.ofNat b.den)) (Z.ofNat c.den))) := by
    apply Z.eq_trans (Z.right_distrib _ _ _)
    apply Z.add_congr
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den c.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den c.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  have hcd : Z.lt Z.zero (Z.ofNat c.den) := ofNat_pos c.den_pos
  have hm := Z.mul_lt_mul_of_pos_right (Z.mul_lt_mul_of_pos_right hab hcd) hcd
  exact Z.lt_congr (Z.eq_symm h1) (Z.eq_symm h2) (Z.add_lt_add_right hm _)

theorem add_lt_add_left {a b : Q} (hab : lt a b) (c : Q) : lt (add c a) (add c b) :=
  lt_congr (add_comm a c) (add_comm b c) (add_lt_add_right hab c)

theorem le_of_add_le_add_right {a b c : Q} (h : le (add a c) (add b c)) : le a b := by
  have h1 := add_le_add_right h (neg c)
  have ha : eq (add (add a c) (neg c)) a :=
    eq_trans (add_assoc a c (neg c)) (eq_trans (add_congr (eq_refl a) (add_neg c)) (add_zero a))
  have hb : eq (add (add b c) (neg c)) b :=
    eq_trans (add_assoc b c (neg c)) (eq_trans (add_congr (eq_refl b) (add_neg c)) (add_zero b))
  exact le_congr ha hb h1

theorem neg_le_neg {a b : Q} (h : le a b) : le (neg b) (neg a) := by
  unfold le at h ⊢; unfold neg; dsimp only
  exact Z.le_congr (Z.eq_symm (Z.neg_mul _ _)) (Z.eq_symm (Z.neg_mul _ _)) (Z.neg_le_neg h)

theorem neg_lt_neg {a b : Q} (h : lt a b) : lt (neg b) (neg a) := by
  unfold lt at h ⊢; unfold neg; dsimp only
  exact Z.lt_congr (Z.eq_symm (Z.neg_mul _ _)) (Z.eq_symm (Z.neg_mul _ _)) (Z.neg_lt_neg h)

theorem mul_comm (a b : Q) : eq (mul a b) (mul b a) := by
  unfold eq mul; dsimp only
  rw [Nat.mul_comm b.den a.den]
  exact Z.mul_congr (Z.mul_comm a.num b.num) (Z.eq_refl _)

theorem mul_assoc (a b c : Q) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eq mul; dsimp only
  rw [nat_mul_assoc a.den b.den c.den]
  exact Z.mul_congr (Z.mul_assoc a.num b.num c.num) (Z.eq_refl _)

theorem mul_one (a : Q) : eq (mul a one) a := by
  unfold eq mul one ofZ; dsimp only
  rw [Nat.mul_one]
  exact Z.mul_congr (Z.mul_one a.num) (Z.eq_refl _)

theorem one_mul (a : Q) : eq (mul one a) a :=
  eq_trans (mul_comm one a) (mul_one a)

theorem mul_zero (a : Q) : eq (mul a zero) zero := by
  unfold eq mul zero ofZ; dsimp only
  exact Z.eq_trans (Z.mul_congr (Z.mul_zero _) (Z.eq_refl _))
    (Z.eq_trans (Z.zero_mul _) (Z.eq_symm (Z.zero_mul _)))

theorem zero_mul (a : Q) : eq (mul zero a) zero :=
  eq_trans (mul_comm zero a) (mul_zero a)

theorem mul_neg (a b : Q) : eq (mul a (neg b)) (neg (mul a b)) := by
  unfold eq mul neg; dsimp only
  exact Z.mul_congr (Z.mul_neg a.num b.num) (Z.eq_refl _)

theorem neg_mul (a b : Q) : eq (mul (neg a) b) (neg (mul a b)) := by
  unfold eq mul neg; dsimp only
  exact Z.mul_congr (Z.neg_mul a.num b.num) (Z.eq_refl _)

theorem mul_congr_left {a1 a2 : Q} (ha : eq a1 a2) (b : Q) : eq (mul a1 b) (mul a2 b) := by
  unfold eq at ha ⊢; unfold mul; dsimp only
  have h1 : Z.eq (Z.mul (Z.mul a1.num b.num) (Z.ofNat (a2.den * b.den)))
                 (Z.mul (Z.mul (Z.mul a1.num (Z.ofNat a2.den)) b.num) (Z.ofNat b.den)) := by
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a2.den b.den))
    apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
    exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  have h2 : Z.eq (Z.mul (Z.mul a2.num b.num) (Z.ofNat (a1.den * b.den)))
                 (Z.mul (Z.mul (Z.mul a2.num (Z.ofNat a1.den)) b.num) (Z.ofNat b.den)) := by
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a1.den b.den))
    apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
    exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  exact Z.eq_trans h1
    (Z.eq_trans (Z.mul_congr (Z.mul_congr ha (Z.eq_refl _)) (Z.eq_refl _)) (Z.eq_symm h2))

theorem mul_congr {a1 a2 b1 b2 : Q} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (mul a1 b1) (mul a2 b2) :=
  eq_trans (mul_congr_left ha b1)
    (eq_trans (mul_comm a2 b1)
      (eq_trans (mul_congr_left hb a2) (mul_comm b2 a2)))

theorem left_distrib (a b c : Q) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add; dsimp only
  have h1 : Z.eq
      (Z.mul (Z.mul a.num (Z.add (Z.mul b.num (Z.ofNat c.den)) (Z.mul c.num (Z.ofNat b.den))))
             (Z.ofNat ((a.den * b.den) * (a.den * c.den))))
      (Z.mul (Z.add (Z.mul (Z.mul a.num b.num) (Z.ofNat c.den))
                    (Z.mul (Z.mul a.num c.num) (Z.ofNat b.den)))
             (Z.mul (Z.ofNat a.den) (Z.ofNat (a.den * (b.den * c.den))))) := by
    apply Z.mul_congr
    · apply Z.eq_trans (Z.left_distrib _ _ _)
      exact Z.add_congr (Z.eq_symm (Z.mul_assoc _ _ _)) (Z.eq_symm (Z.mul_assoc _ _ _))
    · have hd : (a.den * b.den) * (a.den * c.den) = a.den * (a.den * (b.den * c.den)) := by
        rw [nat_mul_assoc a.den b.den (a.den * c.den)]
        rw [← nat_mul_assoc b.den a.den c.den, Nat.mul_comm b.den a.den,
            nat_mul_assoc a.den b.den c.den]
      rw [hd]
      exact ofNat_mul a.den (a.den * (b.den * c.den))
  have h2 : Z.eq
      (Z.mul (Z.add (Z.mul (Z.mul a.num b.num) (Z.ofNat (a.den * c.den)))
                    (Z.mul (Z.mul a.num c.num) (Z.ofNat (a.den * b.den))))
             (Z.ofNat (a.den * (b.den * c.den))))
      (Z.mul (Z.add (Z.mul (Z.mul a.num b.num) (Z.ofNat c.den))
                    (Z.mul (Z.mul a.num c.num) (Z.ofNat b.den)))
             (Z.mul (Z.ofNat a.den) (Z.ofNat (a.den * (b.den * c.den))))) := by
    apply Z.eq_trans _ (Z.mul_assoc _ _ _)
    apply Z.mul_congr _ (Z.eq_refl _)
    apply Z.eq_trans _ (Z.eq_symm (Z.right_distrib _ _ _))
    apply Z.add_congr
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den c.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact z_mul_swap _ _ _
    · apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den b.den))
      apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
      exact z_mul_swap _ _ _
  exact Z.eq_trans h1 (Z.eq_symm h2)

theorem right_distrib (a b c : Q) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (left_distrib c a b) (add_congr (mul_comm c a) (mul_comm c b)))

theorem mul_sub (a b c : Q) : eq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  eq_trans (left_distrib a b (neg c)) (add_congr (eq_refl _) (mul_neg a c))

theorem sub_mul (a b c : Q) : eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  eq_trans (right_distrib a (neg b) c) (add_congr (eq_refl _) (neg_mul b c))

theorem nonneg_iff_num_nonneg {a : Q} : le zero a ↔ Z.le Z.zero a.num := by
  unfold le zero ofZ; dsimp only
  constructor
  · intro h
    have h1 := Z.le_congr (Z.zero_mul _) (Z.mul_one _) h
    exact h1
  · intro h
    exact Z.le_congr (Z.eq_symm (Z.zero_mul _)) (Z.eq_symm (Z.mul_one _)) h

theorem pos_iff_num_pos {a : Q} : lt zero a ↔ Z.lt Z.zero a.num := by
  unfold lt zero ofZ; dsimp only
  constructor
  · intro h
    exact Z.lt_congr (Z.zero_mul _) (Z.mul_one _) h
  · intro h
    exact Z.lt_congr (Z.eq_symm (Z.zero_mul _)) (Z.eq_symm (Z.mul_one _)) h

theorem neg_iff_num_neg {a : Q} : lt a zero ↔ Z.lt a.num Z.zero := by
  unfold lt zero ofZ; dsimp only
  constructor
  · intro h
    exact Z.lt_congr (Z.mul_one _) (Z.zero_mul _) h
  · intro h
    exact Z.lt_congr (Z.eq_symm (Z.mul_one _)) (Z.eq_symm (Z.zero_mul _)) h

theorem eq_zero_iff_num_eq_zero {a : Q} : eq a zero ↔ Z.eq a.num Z.zero := by
  unfold eq zero ofZ; dsimp only
  constructor
  · intro h
    exact Z.eq_trans (Z.eq_symm (Z.mul_one _)) (Z.eq_trans h (Z.zero_mul _))
  · intro h
    exact Z.eq_trans (Z.mul_one _) (Z.eq_trans h (Z.eq_symm (Z.zero_mul _)))

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  unfold le at hab ⊢; unfold mul; dsimp only
  have hc' : Z.le Z.zero c.num := nonneg_iff_num_nonneg.mp hc
  have hcd : Z.le Z.zero (Z.ofNat c.den) := Z.le_of_lt (ofNat_pos c.den_pos)
  have h1 : Z.eq (Z.mul (Z.mul a.num c.num) (Z.ofNat (b.den * c.den)))
                 (Z.mul (Z.mul (Z.mul a.num (Z.ofNat b.den)) c.num) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul b.den c.den))
    apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
    exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  have h2 : Z.eq (Z.mul (Z.mul b.num c.num) (Z.ofNat (a.den * c.den)))
                 (Z.mul (Z.mul (Z.mul b.num (Z.ofNat a.den)) c.num) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den c.den))
    apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
    exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  have hm := Z.mul_le_mul_of_nonneg_right (Z.mul_le_mul_of_nonneg_right hab hc') hcd
  exact Z.le_congr (Z.eq_symm h1) (Z.eq_symm h2) hm

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) :=
  le_congr (mul_comm a c) (mul_comm b c) (mul_le_mul_of_nonneg_right hab hc)

theorem mul_lt_mul_of_pos_right {a b c : Q} (hab : lt a b) (hc : lt zero c) :
    lt (mul a c) (mul b c) := by
  unfold lt at hab ⊢; unfold mul; dsimp only
  have hc' : Z.lt Z.zero c.num := pos_iff_num_pos.mp hc
  have hcd : Z.lt Z.zero (Z.ofNat c.den) := ofNat_pos c.den_pos
  have h1 : Z.eq (Z.mul (Z.mul a.num c.num) (Z.ofNat (b.den * c.den)))
                 (Z.mul (Z.mul (Z.mul a.num (Z.ofNat b.den)) c.num) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul b.den c.den))
    apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
    exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  have h2 : Z.eq (Z.mul (Z.mul b.num c.num) (Z.ofNat (a.den * c.den)))
                 (Z.mul (Z.mul (Z.mul b.num (Z.ofNat a.den)) c.num) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den c.den))
    apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
    exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  have hm := Z.mul_lt_mul_of_pos_right (Z.mul_lt_mul_of_pos_right hab hc') hcd
  exact Z.lt_congr (Z.eq_symm h1) (Z.eq_symm h2) hm

theorem mul_lt_mul_of_pos_left {a b c : Q} (hab : lt a b) (hc : lt zero c) :
    lt (mul c a) (mul c b) :=
  lt_congr (mul_comm a c) (mul_comm b c) (mul_lt_mul_of_pos_right hab hc)

theorem mul_nonneg {a b : Q} (ha : le zero a) (hb : le zero b) : le zero (mul a b) :=
  nonneg_iff_num_nonneg.mpr (Z.mul_nonneg (nonneg_iff_num_nonneg.mp ha) (nonneg_iff_num_nonneg.mp hb))

theorem mul_pos {a b : Q} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) :=
  pos_iff_num_pos.mpr (Z.mul_pos (pos_iff_num_pos.mp ha) (pos_iff_num_pos.mp hb))

theorem sq_nonneg (a : Q) : le zero (mul a a) :=
  nonneg_iff_num_nonneg.mpr (Z.sq_nonneg a.num)

theorem mul_right_cancel {a b c : Q} (hc : ¬ eq c zero) (h : eq (mul a c) (mul b c)) : eq a b := by
  have hc' : ¬ Z.eq c.num Z.zero := fun h0 => hc (eq_zero_iff_num_eq_zero.mpr h0)
  unfold eq at h ⊢; unfold mul at h; dsimp only at h
  have h1 : Z.eq (Z.mul (Z.mul a.num c.num) (Z.ofNat (b.den * c.den)))
                 (Z.mul (Z.mul (Z.mul a.num (Z.ofNat b.den)) c.num) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul b.den c.den))
    apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
    exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  have h2 : Z.eq (Z.mul (Z.mul b.num c.num) (Z.ofNat (a.den * c.den)))
                 (Z.mul (Z.mul (Z.mul b.num (Z.ofNat a.den)) c.num) (Z.ofNat c.den)) := by
    apply Z.eq_trans (Z.mul_congr (Z.eq_refl _) (ofNat_mul a.den c.den))
    apply Z.eq_trans (Z.eq_symm (Z.mul_assoc _ _ _))
    exact Z.mul_congr (z_mul_swap _ _ _) (Z.eq_refl _)
  have h3 := Z.eq_trans (Z.eq_symm h1) (Z.eq_trans h h2)
  have h4 := Z.mul_right_cancel (ofNat_ne_zero c.den_pos) h3
  exact Z.mul_right_cancel hc' h4

theorem eq_zero_or_eq_zero_of_mul_eq_zero {a b : Q} (h : eq (mul a b) zero) :
    eq a zero ∨ eq b zero := by
  have h' : Z.eq (Z.mul a.num b.num) Z.zero := eq_zero_iff_num_eq_zero.mp h
  cases Z.eq_zero_or_eq_zero_of_mul_eq_zero h' with
  | inl ha => exact Or.inl (eq_zero_iff_num_eq_zero.mpr ha)
  | inr hb => exact Or.inr (eq_zero_iff_num_eq_zero.mpr hb)

/-! ### Absolute value and `max` on `Q` -/

theorem abs_nonneg (a : Q) : le zero (abs a) :=
  nonneg_iff_num_nonneg.mpr (Z.abs_nonneg a.num)

theorem le_abs (a : Q) : le a (abs a) := by
  unfold le abs; dsimp only
  exact Z.mul_le_mul_of_nonneg_right (Z.le_abs a.num) (Z.le_of_lt (ofNat_pos a.den_pos))

theorem neg_le_abs (a : Q) : le (neg a) (abs a) := by
  unfold le neg abs; dsimp only
  exact Z.mul_le_mul_of_nonneg_right (Z.neg_le_abs a.num) (Z.le_of_lt (ofNat_pos a.den_pos))

theorem abs_le_of_le_of_neg_le {a b : Q} (h1 : le a b) (h2 : le (neg a) b) : le (abs a) b := by
  unfold le at h1 h2 ⊢; unfold neg at h2; unfold abs; dsimp only at h1 h2 ⊢
  have hbd : Z.le Z.zero (Z.ofNat b.den) := Z.le_of_lt (ofNat_pos b.den_pos)
  have h2' : Z.le (Z.neg (Z.mul a.num (Z.ofNat b.den))) (Z.mul b.num (Z.ofNat a.den)) :=
    Z.le_congr (Z.neg_mul a.num (Z.ofNat b.den)) (Z.eq_refl _) h2
  have h3 := Z.abs_le_of_le_of_neg_le h1 h2'
  have h4 : Z.eq (Z.abs (Z.mul a.num (Z.ofNat b.den)))
                 (Z.mul (Z.abs a.num) (Z.ofNat b.den)) :=
    Z.eq_trans (Z.abs_mul a.num (Z.ofNat b.den))
      (Z.mul_congr (Z.eq_refl _) (Z.abs_eq_self_of_nonneg hbd))
  exact Z.le_congr h4 (Z.eq_refl _) h3

theorem abs_congr {a b : Q} (h : eq a b) : eq (abs a) (abs b) := by
  apply le_antisymm
  · apply abs_le_of_le_of_neg_le
    · exact le_congr (eq_symm h) (eq_refl _) (le_abs b)
    · exact le_congr (neg_congr (eq_symm h)) (eq_refl _) (neg_le_abs b)
  · apply abs_le_of_le_of_neg_le
    · exact le_congr h (eq_refl _) (le_abs a)
    · exact le_congr (neg_congr h) (eq_refl _) (neg_le_abs a)

theorem abs_neg (a : Q) : eq (abs (neg a)) (abs a) := by
  unfold eq abs neg; dsimp only
  exact Z.mul_congr (Z.abs_neg a.num) (Z.eq_refl _)

theorem abs_add_le (a b : Q) : le (abs (add a b)) (add (abs a) (abs b)) := by
  apply abs_le_of_le_of_neg_le
  · exact add_le_add (le_abs a) (le_abs b)
  · exact le_congr (eq_symm (neg_add a b)) (eq_refl _) (add_le_add (neg_le_abs a) (neg_le_abs b))

theorem abs_sub_comm (a b : Q) : eq (abs (sub a b)) (abs (sub b a)) := by
  have h : eq (neg (sub a b)) (sub b a) := by
    apply eq_trans (neg_add a (neg b))
    apply eq_trans (add_comm (neg a) (neg (neg b)))
    exact add_congr (neg_neg b) (eq_refl _)
  exact eq_trans (eq_symm (abs_neg (sub a b))) (abs_congr h)

theorem abs_sub_le (a b c : Q) : le (abs (sub a c)) (add (abs (sub a b)) (abs (sub b c))) := by
  have h : eq (sub a c) (add (sub a b) (sub b c)) := by
    apply eq_symm
    apply eq_trans (add_assoc a (neg b) (sub b c))
    apply eq_trans (add_congr (eq_refl a) (eq_symm (add_assoc (neg b) b (neg c))))
    have hnb : eq (add (neg b) b) zero := eq_trans (add_comm (neg b) b) (add_neg b)
    exact add_congr (eq_refl a) (eq_trans (add_congr hnb (eq_refl _)) (zero_add (neg c)))
  exact le_congr (eq_symm (abs_congr h)) (eq_refl _) (abs_add_le (sub a b) (sub b c))

theorem abs_mul (a b : Q) : eq (abs (mul a b)) (mul (abs a) (abs b)) := by
  unfold eq abs mul; dsimp only
  exact Z.mul_congr (Z.abs_mul a.num b.num) (Z.eq_refl _)

theorem eq_zero_of_abs_eq_zero {a : Q} (h : eq (abs a) zero) : eq a zero := by
  have h' := eq_zero_iff_num_eq_zero.mp h
  exact eq_zero_iff_num_eq_zero.mpr (Z.eq_zero_of_abs_eq_zero h')

theorem abs_eq_self_of_nonneg {a : Q} (h : le zero a) : eq (abs a) a := by
  unfold eq abs; dsimp only
  exact Z.mul_congr (Z.abs_eq_self_of_nonneg (nonneg_iff_num_nonneg.mp h)) (Z.eq_refl _)

theorem neg_zero_eq_zero : eq (neg zero) zero := Z.eq_refl _

theorem abs_eq_neg_of_le_zero {a : Q} (h : le a zero) : eq (abs a) (neg a) := by
  have h' : Z.le a.num Z.zero := by
    have h1 : le zero (neg a) := le_congr neg_zero_eq_zero (eq_refl _) (neg_le_neg h)
    have h2 : Z.le Z.zero (Z.neg a.num) := nonneg_iff_num_nonneg.mp h1
    exact Z.neg_le_neg h2
  unfold eq abs neg; dsimp only
  rw [Z.abs_eq_neg_of_le_zero h']
  exact Z.eq_refl _

theorem le_iff_max_cond (a b : Q) :
    le a b ↔ a.num.p * b.den + b.num.n * a.den ≤ b.num.p * a.den + a.num.n * b.den := by
  unfold le Z.le Z.mul Z.ofNat; dsimp only
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.zero_add,
      Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.zero_add]

theorem le_max_left (a b : Q) : le a (max a b) := by
  unfold max
  split
  · rename_i h
    exact (le_iff_max_cond a b).mpr h
  · exact le_refl a

theorem le_max_right (a b : Q) : le b (max a b) := by
  unfold max
  split
  · exact le_refl b
  · rename_i h
    cases le_total a b with
    | inl hab => exact False.elim (h ((le_iff_max_cond a b).mp hab))
    | inr hba => exact hba

theorem max_le {a b c : Q} (ha : le a c) (hb : le b c) : le (max a b) c := by
  unfold max
  split
  · exact hb
  · exact ha

theorem max_nonneg {a b : Q} (ha : le zero a) : le zero (max a b) :=
  le_trans ha (le_max_left a b)

theorem max_congr {a1 a2 b1 b2 : Q} (ha : eq a1 a2) (hb : eq b1 b2) :
    eq (max a1 b1) (max a2 b2) := by
  apply le_antisymm
  · apply max_le
    · exact le_trans (le_of_eq ha) (le_max_left a2 b2)
    · exact le_trans (le_of_eq hb) (le_max_right a2 b2)
  · apply max_le
    · exact le_trans (le_of_eq (eq_symm ha)) (le_max_left a1 b1)
    · exact le_trans (le_of_eq (eq_symm hb)) (le_max_right a1 b1)

theorem max_add_le (a b c d : Q) : le (max (add a c) (add b d)) (add (max a b) (max c d)) := by
  apply max_le
  · exact add_le_add (le_max_left a b) (le_max_left c d)
  · exact add_le_add (le_max_right a b) (le_max_right c d)

theorem max_mul_of_nonneg_left {c : Q} (hc : le zero c) (a b : Q) :
    eq (mul c (max a b)) (max (mul c a) (mul c b)) := by
  apply le_antisymm
  · unfold max
    split
    · exact le_max_right (mul c a) (mul c b)
    · exact le_max_left (mul c a) (mul c b)
  · apply max_le
    · exact mul_le_mul_of_nonneg_left (le_max_left a b) hc
    · exact mul_le_mul_of_nonneg_left (le_max_right a b) hc

/-! ### Exact rational powers and geometric sum bound -/

theorem pow_zero (a : Q) : pow a 0 = one := rfl

theorem pow_succ (a : Q) (n : Nat) : pow a (Nat.succ n) = mul (pow a n) a := rfl

theorem pow_nonneg {a : Q} (ha : le zero a) (n : Nat) : le zero (pow a n) := by
  induction n with
  | zero => exact le_of_lt (pos_iff_num_pos.mpr (ofNat_pos (Nat.zero_lt_succ 0)))
  | succ k ih => exact mul_nonneg ih ha

theorem pow_le_one {a : Q} (h0 : le zero a) (h1 : le a one) (n : Nat) : le (pow a n) one := by
  induction n with
  | zero => exact le_refl one
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_right ih h0
    have hmul' : le (mul (pow a k) a) a := le_congr (eq_refl _) (one_mul a) hmul
    exact le_trans hmul' h1

/-- Finite geometric sum `1 + q + ... + q^(m-1)`. -/
def geomSum (q : Q) : Nat → Q
  | 0 => zero
  | Nat.succ m => add (geomSum q m) (pow q m)

theorem geomSum_mul_one_sub (q : Q) (m : Nat) :
    eq (mul (geomSum q m) (sub one q)) (sub one (pow q m)) := by
  induction m with
  | zero =>
    unfold geomSum pow
    exact eq_trans (zero_mul _) (eq_symm (sub_self one))
  | succ k ih =>
    change eq (mul (add (geomSum q k) (pow q k)) (sub one q)) (sub one (mul (pow q k) q))
    apply eq_trans (right_distrib (geomSum q k) (pow q k) (sub one q))
    apply eq_trans (add_congr ih (mul_sub (pow q k) one q))
    have h1 : eq (mul (pow q k) one) (pow q k) := mul_one _
    have h2 : eq (add (sub one (pow q k)) (sub (pow q k) (mul (pow q k) q)))
                 (sub one (mul (pow q k) q)) := by
      apply eq_trans (add_assoc one (neg (pow q k)) (sub (pow q k) (mul (pow q k) q)))
      apply eq_trans (add_congr (eq_refl one) (eq_symm (add_assoc (neg (pow q k)) (pow q k) _)))
      have hc : eq (add (neg (pow q k)) (pow q k)) zero :=
        eq_trans (add_comm _ _) (add_neg _)
      exact add_congr (eq_refl one) (eq_trans (add_congr hc (eq_refl _)) (zero_add _))
    exact eq_trans (add_congr (eq_refl _) (sub_congr h1 (eq_refl _))) h2

theorem geomSum_mul_one_sub_le_one {q : Q} (h0 : le zero q) (m : Nat) :
    le (mul (geomSum q m) (sub one q)) one := by
  have hEq := geomSum_mul_one_sub q m
  have hp : le zero (pow q m) := pow_nonneg h0 m
  have hneg : le (neg (pow q m)) zero := le_congr (eq_refl _) neg_zero_eq_zero (neg_le_neg hp)
  have hsub : le (sub one (pow q m)) one :=
    le_congr (eq_refl _) (add_zero one) (add_le_add_left hneg one)
  exact le_congr (eq_symm hEq) (eq_refl one) hsub

end Q

end HarmonicPoincareHopf
