/-
  IntRing.lean
  Pure-Init, `[propext]`-only reflection solver for multivariate integer polynomial
  identities (`PExpr`, `normExpr`, `evalExpr_eq_of_normExpr_eq`) using direct `List.rec`
  and `PExpr.rec` (zero `List.brecOn`, zero `omega`, zero `Quot.sound`, zero `Classical.choice`),
  plus pure-Init `Int` and `Nat` order helpers.
-/

namespace WilkinsonRigidityGuard

/-! ### Pure-Init Multivariate Integer Polynomial Reflection Normalizer -/

/-- Sorted list of variable indices representing a monomial (`[]` = `1`). -/
abbrev Monomial := List Nat

/-- Sorted association list `(monomial, non-zero coefficient)` representing a polynomial. -/
abbrev Poly := List (Monomial × Int)

/-- Compare two `Nat` values. -/
def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if b < a then .gt else .eq

theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq → a = b := by
  unfold cmpNat
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · rename_i h1 h2
      intro _
      exact Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)

noncomputable section

/-- Lexicographic order on monomials (direct `List.rec`, zero `brecOn`). -/
def cmpMon (m1 : Monomial) : Monomial → Ordering :=
  List.rec
    (fun m2 => match m2 with | [] => .eq | _ :: _ => .lt)
    (fun x _ ih m2 =>
      match m2 with
      | [] => .gt
      | y :: ys =>
        match cmpNat x y with
        | .lt => .lt
        | .gt => .gt
        | .eq => ih ys)
    m1

theorem cmpMon_eq_iff : ∀ (m1 m2 : Monomial), cmpMon m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    change (match cmpNat x y with | Ordering.lt => Ordering.lt | Ordering.gt => Ordering.gt | Ordering.eq => cmpMon xs ys) = Ordering.eq at h
    cases hxy : cmpNat x y with
    | lt => rw [hxy] at h; cases h
    | gt => rw [hxy] at h; cases h
    | eq =>
      rw [hxy] at h
      have hx : x = y := cmpNat_eq_iff x y hxy
      have hxs : xs = ys := cmpMon_eq_iff xs ys h
      rw [hx, hxs]

/-- Evaluate a monomial under variable assignment `env`. -/
def evalMon (env : Nat → Int) (m : Monomial) : Int :=
  List.rec (1 : Int) (fun v _ ih => env v * ih) m

/-- Insert a variable index into a sorted monomial (direct `List.rec`, zero `brecOn`). -/
def insertVar (x : Nat) (m : Monomial) : Monomial :=
  List.rec [x] (fun y ys ih => if x ≤ y then x :: y :: ys else y :: ih) m

theorem evalMon_insertVar (env : Nat → Int) (x : Nat) :
    ∀ (m : Monomial), evalMon env (insertVar x m) = env x * evalMon env m
  | [] => by simp [insertVar, evalMon]
  | y :: ys => by
    change evalMon env (if x ≤ y then x :: y :: ys else y :: insertVar x ys) =
           env x * (env y * evalMon env ys)
    split
    · rfl
    · change env y * evalMon env (insertVar x ys) = env x * (env y * evalMon env ys)
      rw [evalMon_insertVar env x ys, Int.mul_left_comm]

/-- Multiply two sorted monomials (direct `List.rec`, zero `brecOn`). -/
def mulMon (m1 m2 : Monomial) : Monomial :=
  List.rec m2 (fun x _ ih => insertVar x ih) m1

theorem evalMon_mulMon (env : Nat → Int) :
    ∀ (m1 m2 : Monomial), evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2
  | [], m2 => by simp [mulMon, evalMon]
  | x :: xs, m2 => by
    change evalMon env (insertVar x (mulMon xs m2)) = (env x * evalMon env xs) * evalMon env m2
    rw [evalMon_insertVar, evalMon_mulMon env xs m2, Int.mul_assoc]

/-- Evaluate a polynomial under variable assignment `env`. -/
def evalPoly (env : Nat → Int) (p : Poly) : Int :=
  List.rec (0 : Int) (fun h _ ih => h.2 * evalMon env h.1 + ih) p

/-- Insert a term `(m, c)` into a sorted polynomial (direct `List.rec`, zero `brecOn`). -/
def insertTerm (m : Monomial) (c : Int) (p : Poly) : Poly :=
  List.rec
    (if c = 0 then [] else [(m, c)])
    (fun h ps ih =>
      match cmpMon m h.1 with
      | .lt => if c = 0 then h :: ps else (m, c) :: h :: ps
      | .gt => h :: ih
      | .eq =>
        let s := c + h.2
        if s = 0 then ps else (h.1, s) :: ps)
    p

theorem evalPoly_insertTerm (env : Nat → Int) (m : Monomial) (c : Int) :
    ∀ (p : Poly), evalPoly env (insertTerm m c p) = c * evalMon env m + evalPoly env p
  | [] => by
    change evalPoly env (if c = 0 then [] else [(m, c)]) = c * evalMon env m + 0
    by_cases hz : c = 0
    · subst hz; simp [evalPoly]
    · simp [hz, evalPoly]
  | h :: ps => by
    rcases h with ⟨m', c'⟩
    change evalPoly env (match cmpMon m m' with
      | .lt => if c = 0 then (m', c') :: ps else (m, c) :: (m', c') :: ps
      | .gt => (m', c') :: insertTerm m c ps
      | .eq => if c + c' = 0 then ps else (m', c + c') :: ps) =
      c * evalMon env m + (c' * evalMon env m' + evalPoly env ps)
    cases hcmp : cmpMon m m' with
    | lt =>
      by_cases hz : c = 0
      · subst hz; simp [evalPoly]
      · simp [hz, evalPoly]
    | gt =>
      change c' * evalMon env m' + evalPoly env (insertTerm m c ps) =
             c * evalMon env m + (c' * evalMon env m' + evalPoly env ps)
      rw [evalPoly_insertTerm env m c ps]
      rw [Int.add_left_comm (c' * evalMon env m') (c * evalMon env m) (evalPoly env ps)]
    | eq =>
      have hm : m = m' := cmpMon_eq_iff m m' hcmp
      subst hm
      by_cases hz : c + c' = 0
      · simp only [hz, ↓reduceIte]
        rw [← Int.add_assoc, ← Int.add_mul, hz, Int.zero_mul, Int.zero_add]
      · simp only [hz, ↓reduceIte]
        change (c + c') * evalMon env m + evalPoly env ps =
               c * evalMon env m + (c' * evalMon env m + evalPoly env ps)
        rw [Int.add_mul, Int.add_assoc]

/-- Add two polynomials (direct `List.rec`, zero `brecOn`). -/
def addPoly (p1 p2 : Poly) : Poly :=
  List.rec p2 (fun h _ ih => insertTerm h.1 h.2 ih) p1

private theorem add_assoc_swap (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d)]
  rw [Int.add_left_comm b c d]
  rw [← Int.add_assoc a c (b + d)]

theorem evalPoly_addPoly (env : Nat → Int) :
    ∀ (p1 p2 : Poly), evalPoly env (addPoly p1 p2) = evalPoly env p1 + evalPoly env p2
  | [], p2 => by simp [addPoly, evalPoly]
  | h :: ps, p2 => by
    change evalPoly env (insertTerm h.1 h.2 (addPoly ps p2)) =
           (h.2 * evalMon env h.1 + evalPoly env ps) + evalPoly env p2
    rw [evalPoly_insertTerm, evalPoly_addPoly env ps p2, Int.add_assoc]

/-- Negate a polynomial (direct `List.rec`, zero `brecOn`). -/
def negPoly (p : Poly) : Poly :=
  List.rec [] (fun h _ ih => (h.1, -h.2) :: ih) p

theorem evalPoly_negPoly (env : Nat → Int) :
    ∀ (p : Poly), evalPoly env (negPoly p) = -evalPoly env p
  | [] => rfl
  | h :: ps => by
    change -h.2 * evalMon env h.1 + evalPoly env (negPoly ps) =
           -(h.2 * evalMon env h.1 + evalPoly env ps)
    rw [evalPoly_negPoly env ps, Int.neg_mul, ← Int.neg_add]

/-- Multiply a polynomial by a single term `(m, c)` (direct `List.rec`, zero `brecOn`). -/
def mulTerm (m : Monomial) (c : Int) (p : Poly) : Poly :=
  List.rec [] (fun h _ ih => insertTerm (mulMon m h.1) (c * h.2) ih) p

theorem evalPoly_mulTerm (env : Nat → Int) (m : Monomial) (c : Int) :
    ∀ (p : Poly), evalPoly env (mulTerm m c p) = c * evalMon env m * evalPoly env p
  | [] => by simp [mulTerm, evalPoly]
  | h :: ps => by
    rcases h with ⟨m', c'⟩
    change evalPoly env (insertTerm (mulMon m m') (c * c') (mulTerm m c ps)) =
           c * evalMon env m * (c' * evalMon env m' + evalPoly env ps)
    rw [evalPoly_insertTerm, evalPoly_mulTerm env m c ps, evalMon_mulMon, Int.mul_add]
    congr 1
    rw [Int.mul_assoc c c' (evalMon env m * evalMon env m')]
    rw [Int.mul_left_comm c' (evalMon env m) (evalMon env m')]
    rw [← Int.mul_assoc c (evalMon env m) (c' * evalMon env m')]

/-- Multiply two polynomials (direct `List.rec`, zero `brecOn`). -/
def mulPoly (p q : Poly) : Poly :=
  List.rec [] (fun h _ ih => addPoly (mulTerm h.1 h.2 q) ih) p

theorem evalPoly_mulPoly (env : Nat → Int) :
    ∀ (p q : Poly), evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q
  | [], q => by simp [mulPoly, evalPoly]
  | h :: ps, q => by
    change evalPoly env (addPoly (mulTerm h.1 h.2 q) (mulPoly ps q)) =
           (h.2 * evalMon env h.1 + evalPoly env ps) * evalPoly env q
    rw [evalPoly_addPoly, evalPoly_mulTerm, evalPoly_mulPoly env ps q]
    exact (Int.add_mul (h.2 * evalMon env h.1) (evalPoly env ps) (evalPoly env q)).symm

/-- Integer polynomial AST for reflection proofs. -/
inductive PExpr where
  | const (c : Int)
  | var (i : Nat)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | neg (a : PExpr)
  | mul (a b : PExpr)

instance : Add PExpr := ⟨PExpr.add⟩
instance : Sub PExpr := ⟨PExpr.sub⟩
instance : Neg PExpr := ⟨PExpr.neg⟩
instance : Mul PExpr := ⟨PExpr.mul⟩
instance (n : Nat) : OfNat PExpr n := ⟨PExpr.const (Int.ofNat n)⟩

/-- Direct evaluation of `PExpr` in `Int`. -/
def evalExpr (env : Nat → Int) (e : PExpr) : Int :=
  PExpr.rec
    (fun c => c)
    (fun i => env i)
    (fun _ _ iha ihb => iha + ihb)
    (fun _ _ iha ihb => iha - ihb)
    (fun _ iha => -iha)
    (fun _ _ iha ihb => iha * ihb)
    e

/-- Compile `PExpr` to canonical sorted `Poly` (direct `PExpr.rec`, zero `brecOn`). -/
def normExpr (e : PExpr) : Poly :=
  PExpr.rec
    (fun c => if c = 0 then [] else [([], c)])
    (fun i => [([i], 1)])
    (fun _ _ iha ihb => addPoly iha ihb)
    (fun _ _ iha ihb => addPoly iha (negPoly ihb))
    (fun _ iha => negPoly iha)
    (fun _ _ iha ihb => mulPoly iha ihb)
    e

theorem evalPoly_normExpr (env : Nat → Int) :
    ∀ (e : PExpr), evalPoly env (normExpr e) = evalExpr env e
  | .const c => by
    change evalPoly env (if c = 0 then [] else [([], c)]) = c
    by_cases hz : c = 0
    · subst hz; simp [evalPoly]
    · simp [hz, evalPoly, evalMon]
  | .var i => by
    simp [normExpr, evalExpr, evalPoly, evalMon]
  | .add a b => by
    change evalPoly env (addPoly (normExpr a) (normExpr b)) = evalExpr env a + evalExpr env b
    rw [evalPoly_addPoly, evalPoly_normExpr env a, evalPoly_normExpr env b]
  | .sub a b => by
    change evalPoly env (addPoly (normExpr a) (negPoly (normExpr b))) = evalExpr env a - evalExpr env b
    rw [evalPoly_addPoly, evalPoly_negPoly, evalPoly_normExpr env a, evalPoly_normExpr env b]
    exact (@Int.sub_eq_add_neg (evalExpr env a) (evalExpr env b)).symm
  | .neg a => by
    change evalPoly env (negPoly (normExpr a)) = -evalExpr env a
    rw [evalPoly_negPoly, evalPoly_normExpr env a]
  | .mul a b => by
    change evalPoly env (mulPoly (normExpr a) (normExpr b)) = evalExpr env a * evalExpr env b
    rw [evalPoly_mulPoly, evalPoly_normExpr env a, evalPoly_normExpr env b]

/-- Pure-Init polynomial reflection theorem (`axioms ⊆ {propext}`): if two `PExpr`s normalize
    to the same canonical polynomial, their evaluations are equal for ALL `env : Nat → Int`. -/
theorem evalExpr_eq_of_normExpr_eq (env : Nat → Int) (e1 e2 : PExpr)
    (h : normExpr e1 = normExpr e2) :
    evalExpr env e1 = evalExpr env e2 := by
  rw [← evalPoly_normExpr env e1, ← evalPoly_normExpr env e2, h]

end

/-! ### Pure-Init Zero-`omega` `Int` and `Nat` Order Helpers -/

theorem int_ne_of_lt {a b : Int} (h : a < b) : a ≠ b :=
  fun heq => Int.lt_irrefl b (heq ▸ h)

theorem int_ne_of_gt {a b : Int} (h : a > b) : a ≠ b :=
  fun heq => Int.lt_irrefl b (heq ▸ h)

theorem int_le_of_not_lt {a b : Int} (h : ¬ b < a) : a ≤ b :=
  match Int.lt_trichotomy a b with
  | Or.inl hlt => Int.le_of_lt hlt
  | Or.inr (Or.inl heq) => heq ▸ Int.le_refl a
  | Or.inr (Or.inr hgt) => absurd hgt h

theorem int_lt_or_ge (a b : Int) : a < b ∨ b ≤ a :=
  match Int.lt_trichotomy a b with
  | Or.inl hlt => Or.inl hlt
  | Or.inr (Or.inl heq) => Or.inr (heq ▸ Int.le_refl a)
  | Or.inr (Or.inr hgt) => Or.inr (Int.le_of_lt hgt)

theorem int_lt_of_not_le {a b : Int} (h : ¬ b ≤ a) : a < b :=
  match int_lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge => absurd hge h

theorem int_not_lt_of_le {a b : Int} (h : a ≤ b) : ¬ b < a :=
  fun hlt => Int.lt_irrefl a (Int.lt_of_le_of_lt h hlt)

theorem int_not_le_of_lt {a b : Int} (h : a < b) : ¬ b ≤ a :=
  fun hle => Int.lt_irrefl a (Int.lt_of_lt_of_le h hle)

theorem int_neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  have h1 : -b + a ≤ -b + b := Int.add_le_add_left h (-b)
  rw [Int.add_left_neg] at h1
  have h2 : (-b + a) + (-a) ≤ 0 + (-a) := Int.add_le_add_right h1 (-a)
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.zero_add] at h2
  exact h2

theorem int_neg_lt_neg {a b : Int} (h : a < b) : -b < -a := by
  have h1 : -b + a < -b + b := Int.add_lt_add_left h (-b)
  rw [Int.add_left_neg] at h1
  have h2 : (-b + a) + (-a) < 0 + (-a) := Int.add_lt_add_right h1 (-a)
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.zero_add] at h2
  exact h2

theorem int_neg_pos_of_neg {a : Int} (h : a < 0) : -a > 0 :=
  int_neg_lt_neg h

theorem int_neg_neg_of_pos {a : Int} (h : a > 0) : -a < 0 :=
  int_neg_lt_neg h

theorem int_neg_nonneg_of_nonpos {a : Int} (h : a ≤ 0) : -a ≥ 0 :=
  int_neg_le_neg h

theorem int_add_pos_of_nonneg_of_pos {a b : Int} (ha : a ≥ 0) (hb : b > 0) : a + b > 0 := by
  have h1 : 0 + b ≤ a + b := Int.add_le_add_right ha b
  rw [Int.zero_add] at h1
  exact Int.lt_of_lt_of_le hb h1

theorem int_add_pos_of_pos_of_nonneg {a b : Int} (ha : a > 0) (hb : b ≥ 0) : a + b > 0 := by
  rw [Int.add_comm]
  exact int_add_pos_of_nonneg_of_pos hb ha

theorem int_add_nonneg {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a + b ≥ 0 := by
  have h1 : 0 + 0 ≤ a + b := Int.add_le_add ha hb
  rw [Int.zero_add] at h1
  exact h1

theorem int_pos_of_sub_ge_neg_of_gt {x y e : Int} (hlo : -e ≤ x - y) (hgt : y > e) : x > 0 := by
  have h1 : -e + y ≤ (x - y) + y := Int.add_le_add_right hlo y
  rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
  have h2 : -e + e < -e + y := Int.add_lt_add_left hgt (-e)
  rw [Int.add_left_neg] at h2
  exact Int.lt_of_lt_of_le h2 h1

theorem int_neg_of_sub_le_of_lt_neg {x y e : Int} (hhi : x - y ≤ e) (hlt : y < -e) : x < 0 := by
  have h1 : (x - y) + y ≤ e + y := Int.add_le_add_right hhi y
  rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
  have h2 : e + y < e + (-e) := Int.add_lt_add_left hlt e
  rw [Int.add_right_neg] at h2
  exact Int.lt_of_le_of_lt h1 h2

theorem int_nonneg_of_neg_le_self {a : Int} (h : -a ≤ a) : a ≥ 0 := by
  match int_lt_or_ge a 0 with
  | Or.inr hge => exact hge
  | Or.inl hlt =>
    have hpos : 0 < -a := int_neg_pos_of_neg hlt
    exact absurd (Int.lt_trans hlt hpos) (int_not_lt_of_le h)

theorem int_eq_zero_of_eq_neg {a : Int} (h : a = -a) : a = 0 := by
  match Int.lt_trichotomy a 0 with
  | Or.inl hlt =>
    have hpos : -a > 0 := int_neg_pos_of_neg hlt
    rw [← h] at hpos
    exact absurd (Int.lt_trans hlt hpos) (Int.lt_irrefl a)
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hgt) =>
    have hneg : -a < 0 := int_neg_neg_of_pos hgt
    rw [← h] at hneg
    exact absurd (Int.lt_trans hneg hgt) (Int.lt_irrefl a)

theorem int_eq_neg_of_add_eq_zero {a b : Int} (h : a + b = 0) : a = -b := by
  have h1 : (a + b) + (-b) = 0 + (-b) := congrArg (· + (-b)) h
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.zero_add] at h1
  exact h1

theorem int_pos_of_sub_pos {a b : Int} (hb : b ≥ 0) (h : a - b > 0) : a > 0 := by
  have h1 : 0 + b < (a - b) + b := Int.add_lt_add_right h b
  rw [Int.zero_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
  exact Int.lt_of_le_of_lt hb h1

theorem int_sub_eq_zero_iff {a b : Int} : a - b = 0 → a = b := by
  intro h
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.zero_add] at h1
  exact h1

theorem int_add_four_swap (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) :=
  add_assoc_swap a b c d

theorem nat_lt_of_not_lt_of_ne {a b : Nat} (h1 : ¬ a < b) (h2 : a ≠ b) : b < a :=
  match Nat.lt_or_ge b a with
  | Or.inl hlt => hlt
  | Or.inr hge =>
    match Nat.eq_or_lt_of_le hge with
    | Or.inl heq => absurd heq h2
    | Or.inr hlt => absurd hlt h1

theorem nat_pred_lt_of_lt_succ {a n : Nat} (hpos : 0 < a) (hlt : a < n + 1) : a - 1 < n := by
  cases a with
  | zero => exact absurd hpos (Nat.lt_irrefl 0)
  | succ a' => exact Nat.lt_of_succ_lt_succ hlt

theorem nat_pred_add_one {a : Nat} (hpos : 0 < a) : (a - 1) + 1 = a := by
  cases a with
  | zero => exact absurd hpos (Nat.lt_irrefl 0)
  | succ a' => rfl

end WilkinsonRigidityGuard
