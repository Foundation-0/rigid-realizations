/-
  Krawczyk.lean
  Exact rational 3D Krawczyk contraction certification theorem in pure Lean 4 `Init`
  (`0` Mathlib, `AXIOMS = []`):
  - `Vec3` / `Mat3` over constructive exact `Q` with `ℓ_∞` norms & operator submultiplicativity
  - Constructive `3×3` adjugate identity `adj(M) * (M * v) = det(M) • v` and injectivity of
    non-singular preconditioners (`det Y ≠ 0 ⇒ Y` injective)
  - Krawczyk operator `K(x) = x - Y F(x)`: fixed point ↔ root, contraction, self-map,
    explicit geometric Cauchy iterate bound `‖K^{n+m}(x0) - K^n(x0)‖_∞ ≤ q^n r`,
    uniqueness in `B_∞(x0, r)`, pairwise box separation → distinct roots,
    and combined Hessian determinant sign preservation → certified Morse index `1` or `2`.
-/

import HarmonicPoincareHopf.ExactArith
import HarmonicPoincareHopf.SphericalHarmonics

namespace HarmonicPoincareHopf

/-! ## Section 1: Exact Rational `Vec3` and `ℓ_∞` Norm -/

structure Vec3 where
  x : Q
  y : Q
  z : Q

namespace Vec3

def zero : Vec3 := ⟨Q.zero, Q.zero, Q.zero⟩
def add (u v : Vec3) : Vec3 := ⟨Q.add u.x v.x, Q.add u.y v.y, Q.add u.z v.z⟩
def neg (u : Vec3) : Vec3 := ⟨Q.neg u.x, Q.neg u.y, Q.neg u.z⟩
def sub (u v : Vec3) : Vec3 := ⟨Q.sub u.x v.x, Q.sub u.y v.y, Q.sub u.z v.z⟩
def scale (s : Q) (u : Vec3) : Vec3 := ⟨Q.mul s u.x, Q.mul s u.y, Q.mul s u.z⟩
def dot (u v : Vec3) : Q :=
  Q.add (Q.add (Q.mul u.x v.x) (Q.mul u.y v.y)) (Q.mul u.z v.z)

def eq (u v : Vec3) : Prop := Q.eq u.x v.x ∧ Q.eq u.y v.y ∧ Q.eq u.z v.z

def normInf (u : Vec3) : Q := Q.max (Q.abs u.x) (Q.max (Q.abs u.y) (Q.abs u.z))

def norm1 (u : Vec3) : Q := Q.add (Q.add (Q.abs u.x) (Q.abs u.y)) (Q.abs u.z)

def inBox (x0 : Vec3) (r : Q) (x : Vec3) : Prop := Q.le (normInf (sub x x0)) r

theorem eq_refl (u : Vec3) : eq u u := ⟨Q.eq_refl _, Q.eq_refl _, Q.eq_refl _⟩

theorem eq_symm {u v : Vec3} (h : eq u v) : eq v u :=
  ⟨Q.eq_symm h.1, Q.eq_symm h.2.1, Q.eq_symm h.2.2⟩

theorem eq_trans {u v w : Vec3} (h1 : eq u v) (h2 : eq v w) : eq u w :=
  ⟨Q.eq_trans h1.1 h2.1, Q.eq_trans h1.2.1 h2.2.1, Q.eq_trans h1.2.2 h2.2.2⟩

theorem normInf_nonneg (u : Vec3) : Q.le Q.zero (normInf u) :=
  Q.max_nonneg (Q.abs_nonneg u.x)

theorem normInf_zero : Q.eq (normInf zero) Q.zero := by
  have hz : Q.eq (Q.abs Q.zero) Q.zero := Q.abs_eq_self_of_nonneg (Q.le_refl Q.zero)
  apply Q.le_antisymm
  · exact Q.max_le (Q.le_of_eq hz) (Q.max_le (Q.le_of_eq hz) (Q.le_of_eq hz))
  · exact normInf_nonneg zero

theorem abs_x_le_normInf (u : Vec3) : Q.le (Q.abs u.x) (normInf u) :=
  Q.le_max_left _ _

theorem abs_y_le_normInf (u : Vec3) : Q.le (Q.abs u.y) (normInf u) :=
  Q.le_trans (Q.le_max_left _ _) (Q.le_max_right _ _)

theorem abs_z_le_normInf (u : Vec3) : Q.le (Q.abs u.z) (normInf u) :=
  Q.le_trans (Q.le_max_right _ _) (Q.le_max_right _ _)

theorem normInf_le {u : Vec3} {b : Q}
    (hx : Q.le (Q.abs u.x) b) (hy : Q.le (Q.abs u.y) b) (hz : Q.le (Q.abs u.z) b) :
    Q.le (normInf u) b :=
  Q.max_le hx (Q.max_le hy hz)

theorem normInf_congr {u v : Vec3} (h : eq u v) : Q.eq (normInf u) (normInf v) :=
  Q.max_congr (Q.abs_congr h.1) (Q.max_congr (Q.abs_congr h.2.1) (Q.abs_congr h.2.2))

theorem normInf_add_le (u v : Vec3) : Q.le (normInf (add u v)) (Q.add (normInf u) (normInf v)) := by
  apply normInf_le
  · exact Q.le_trans (Q.abs_add_le u.x v.x) (Q.add_le_add (abs_x_le_normInf u) (abs_x_le_normInf v))
  · exact Q.le_trans (Q.abs_add_le u.y v.y) (Q.add_le_add (abs_y_le_normInf u) (abs_y_le_normInf v))
  · exact Q.le_trans (Q.abs_add_le u.z v.z) (Q.add_le_add (abs_z_le_normInf u) (abs_z_le_normInf v))

theorem normInf_sub_comm (u v : Vec3) : Q.eq (normInf (sub u v)) (normInf (sub v u)) :=
  Q.max_congr (Q.abs_sub_comm u.x v.x)
    (Q.max_congr (Q.abs_sub_comm u.y v.y) (Q.abs_sub_comm u.z v.z))

theorem normInf_sub_triangle (u v w : Vec3) :
    Q.le (normInf (sub u w)) (Q.add (normInf (sub u v)) (normInf (sub v w))) := by
  apply normInf_le
  · exact Q.le_trans (Q.abs_sub_le u.x v.x w.x)
      (Q.add_le_add (abs_x_le_normInf (sub u v)) (abs_x_le_normInf (sub v w)))
  · exact Q.le_trans (Q.abs_sub_le u.y v.y w.y)
      (Q.add_le_add (abs_y_le_normInf (sub u v)) (abs_y_le_normInf (sub v w)))
  · exact Q.le_trans (Q.abs_sub_le u.z v.z w.z)
      (Q.add_le_add (abs_z_le_normInf (sub u v)) (abs_z_le_normInf (sub v w)))

theorem eq_zero_of_normInf_eq_zero {u : Vec3} (h : Q.eq (normInf u) Q.zero) : eq u zero := by
  have hx : Q.eq (Q.abs u.x) Q.zero :=
    Q.le_antisymm (Q.le_trans (abs_x_le_normInf u) (Q.le_of_eq h)) (Q.abs_nonneg u.x)
  have hy : Q.eq (Q.abs u.y) Q.zero :=
    Q.le_antisymm (Q.le_trans (abs_y_le_normInf u) (Q.le_of_eq h)) (Q.abs_nonneg u.y)
  have hz : Q.eq (Q.abs u.z) Q.zero :=
    Q.le_antisymm (Q.le_trans (abs_z_le_normInf u) (Q.le_of_eq h)) (Q.abs_nonneg u.z)
  exact ⟨Q.eq_zero_of_abs_eq_zero hx, Q.eq_zero_of_abs_eq_zero hy, Q.eq_zero_of_abs_eq_zero hz⟩

theorem eq_of_sub_eq_zero {u v : Vec3} (h : eq (sub u v) zero) : eq u v := by
  have aux : ∀ a b : Q, Q.eq (Q.sub a b) Q.zero → Q.eq a b := fun a b hab => by
    have h1 := Q.add_congr hab (Q.eq_refl b)
    have hL : Q.eq (Q.add (Q.sub a b) b) a := by
      apply Q.eq_trans (Q.add_assoc a (Q.neg b) b)
      apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_comm (Q.neg b) b))
      exact Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_neg b)) (Q.add_zero a)
    exact Q.eq_trans (Q.eq_symm hL) (Q.eq_trans h1 (Q.zero_add b))
  exact ⟨aux u.x v.x h.1, aux u.y v.y h.2.1, aux u.z v.z h.2.2⟩

theorem sub_eq_zero_of_eq {u v : Vec3} (h : eq u v) : eq (sub u v) zero :=
  ⟨Q.eq_trans (Q.sub_congr h.1 (Q.eq_refl _)) (Q.sub_self _),
   Q.eq_trans (Q.sub_congr h.2.1 (Q.eq_refl _)) (Q.sub_self _),
   Q.eq_trans (Q.sub_congr h.2.2 (Q.eq_refl _)) (Q.sub_self _)⟩

theorem abs_dot_le_norm1_mul_normInf (r v : Vec3) :
    Q.le (Q.abs (dot r v)) (Q.mul (norm1 r) (normInf v)) := by
  unfold dot norm1
  have htri : Q.le (Q.abs (Q.add (Q.add (Q.mul r.x v.x) (Q.mul r.y v.y)) (Q.mul r.z v.z)))
                   (Q.add (Q.add (Q.abs (Q.mul r.x v.x)) (Q.abs (Q.mul r.y v.y))) (Q.abs (Q.mul r.z v.z))) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add_right (Q.abs_add_le _ _) _)
  have hx : Q.le (Q.abs (Q.mul r.x v.x)) (Q.mul (Q.abs r.x) (normInf v)) :=
    Q.le_congr (Q.eq_symm (Q.abs_mul r.x v.x)) (Q.eq_refl _)
      (Q.mul_le_mul_of_nonneg_left (abs_x_le_normInf v) (Q.abs_nonneg r.x))
  have hy : Q.le (Q.abs (Q.mul r.y v.y)) (Q.mul (Q.abs r.y) (normInf v)) :=
    Q.le_congr (Q.eq_symm (Q.abs_mul r.y v.y)) (Q.eq_refl _)
      (Q.mul_le_mul_of_nonneg_left (abs_y_le_normInf v) (Q.abs_nonneg r.y))
  have hz : Q.le (Q.abs (Q.mul r.z v.z)) (Q.mul (Q.abs r.z) (normInf v)) :=
    Q.le_congr (Q.eq_symm (Q.abs_mul r.z v.z)) (Q.eq_refl _)
      (Q.mul_le_mul_of_nonneg_left (abs_z_le_normInf v) (Q.abs_nonneg r.z))
  have hsum : Q.le (Q.add (Q.add (Q.abs (Q.mul r.x v.x)) (Q.abs (Q.mul r.y v.y))) (Q.abs (Q.mul r.z v.z)))
                   (Q.add (Q.add (Q.mul (Q.abs r.x) (normInf v)) (Q.mul (Q.abs r.y) (normInf v)))
                          (Q.mul (Q.abs r.z) (normInf v))) :=
    Q.add_le_add (Q.add_le_add hx hy) hz
  have hdist : Q.eq
      (Q.mul (Q.add (Q.add (Q.abs r.x) (Q.abs r.y)) (Q.abs r.z)) (normInf v))
      (Q.add (Q.add (Q.mul (Q.abs r.x) (normInf v)) (Q.mul (Q.abs r.y) (normInf v)))
             (Q.mul (Q.abs r.z) (normInf v))) :=
    Q.eq_trans (Q.right_distrib _ _ _) (Q.add_congr (Q.right_distrib _ _ _) (Q.eq_refl _))
  exact Q.le_trans htri (Q.le_congr (Q.eq_refl _) (Q.eq_symm hdist) hsum)

end Vec3

/-! ## Section 2: Exact Rational `Mat3`, Operator Norm, and Constructive Adjugate -/

structure Mat3 where
  r0 : Vec3
  r1 : Vec3
  r2 : Vec3

namespace Mat3

def id : Mat3 :=
  ⟨⟨Q.one, Q.zero, Q.zero⟩, ⟨Q.zero, Q.one, Q.zero⟩, ⟨Q.zero, Q.zero, Q.one⟩⟩

def sub (A B : Mat3) : Mat3 :=
  ⟨Vec3.sub A.r0 B.r0, Vec3.sub A.r1 B.r1, Vec3.sub A.r2 B.r2⟩

def mulVec (A : Mat3) (v : Vec3) : Vec3 :=
  ⟨Vec3.dot A.r0 v, Vec3.dot A.r1 v, Vec3.dot A.r2 v⟩

def col0 (A : Mat3) : Vec3 := ⟨A.r0.x, A.r1.x, A.r2.x⟩
def col1 (A : Mat3) : Vec3 := ⟨A.r0.y, A.r1.y, A.r2.y⟩
def col2 (A : Mat3) : Vec3 := ⟨A.r0.z, A.r1.z, A.r2.z⟩

def mul (A B : Mat3) : Mat3 :=
  ⟨⟨Vec3.dot A.r0 (col0 B), Vec3.dot A.r0 (col1 B), Vec3.dot A.r0 (col2 B)⟩,
   ⟨Vec3.dot A.r1 (col0 B), Vec3.dot A.r1 (col1 B), Vec3.dot A.r1 (col2 B)⟩,
   ⟨Vec3.dot A.r2 (col0 B), Vec3.dot A.r2 (col1 B), Vec3.dot A.r2 (col2 B)⟩⟩

/-- Induced `ℓ_∞` operator norm: maximum `ℓ_1` row sum. -/
def normInf (A : Mat3) : Q :=
  Q.max (Vec3.norm1 A.r0) (Q.max (Vec3.norm1 A.r1) (Vec3.norm1 A.r2))

/-- Exact `3×3` determinant via column-0 cofactor expansion. -/
def det (A : Mat3) : Q :=
  let c00 := Q.sub (Q.mul A.r1.y A.r2.z) (Q.mul A.r1.z A.r2.y)
  let c10 := Q.sub (Q.mul A.r0.z A.r2.y) (Q.mul A.r0.y A.r2.z)
  let c20 := Q.sub (Q.mul A.r0.y A.r1.z) (Q.mul A.r0.z A.r1.y)
  Q.add (Q.add (Q.mul A.r0.x c00) (Q.mul A.r1.x c10)) (Q.mul A.r2.x c20)

/-- Exact `3×3` classical adjugate matrix `adj(A)`. -/
def adj (A : Mat3) : Mat3 :=
  let m00 := Q.sub (Q.mul A.r1.y A.r2.z) (Q.mul A.r1.z A.r2.y)
  let m01 := Q.sub (Q.mul A.r0.z A.r2.y) (Q.mul A.r0.y A.r2.z)
  let m02 := Q.sub (Q.mul A.r0.y A.r1.z) (Q.mul A.r0.z A.r1.y)
  let m10 := Q.sub (Q.mul A.r1.z A.r2.x) (Q.mul A.r1.x A.r2.z)
  let m11 := Q.sub (Q.mul A.r0.x A.r2.z) (Q.mul A.r0.z A.r2.x)
  let m12 := Q.sub (Q.mul A.r0.z A.r1.x) (Q.mul A.r0.x A.r1.z)
  let m20 := Q.sub (Q.mul A.r1.x A.r2.y) (Q.mul A.r1.y A.r2.x)
  let m21 := Q.sub (Q.mul A.r0.y A.r2.x) (Q.mul A.r0.x A.r2.y)
  let m22 := Q.sub (Q.mul A.r0.x A.r1.y) (Q.mul A.r0.y A.r1.x)
  ⟨⟨m00, m01, m02⟩, ⟨m10, m11, m12⟩, ⟨m20, m21, m22⟩⟩

/-- Induced `ℓ_∞` operator submultiplicativity: `‖A v‖_∞ ≤ ‖A‖_∞ * ‖v‖_∞`. -/
theorem normInf_mulVec_le (A : Mat3) (v : Vec3) :
    Q.le (Vec3.normInf (A.mulVec v)) (Q.mul A.normInf (Vec3.normInf v)) := by
  have hv : Q.le Q.zero (Vec3.normInf v) := Vec3.normInf_nonneg v
  apply Vec3.normInf_le
  · exact Q.le_trans (Vec3.abs_dot_le_norm1_mul_normInf A.r0 v)
      (Q.mul_le_mul_of_nonneg_right (Q.le_max_left _ _) hv)
  · exact Q.le_trans (Vec3.abs_dot_le_norm1_mul_normInf A.r1 v)
      (Q.mul_le_mul_of_nonneg_right (Q.le_trans (Q.le_max_left _ _) (Q.le_max_right _ _)) hv)
  · exact Q.le_trans (Vec3.abs_dot_le_norm1_mul_normInf A.r2 v)
      (Q.mul_le_mul_of_nonneg_right (Q.le_trans (Q.le_max_right _ _) (Q.le_max_right _ _)) hv)

private theorem dot_sub_right (r u v : Vec3) :
    Q.eq (Vec3.dot r (Vec3.sub u v)) (Q.sub (Vec3.dot r u) (Vec3.dot r v)) := by
  unfold Vec3.dot Vec3.sub; dsimp only
  apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_sub _ _ _) (Q.mul_sub _ _ _)) (Q.mul_sub _ _ _))
  -- ((a - b) + (c - d)) + (e - f) = ((a + c) + e) - ((b + d) + f)
  have aux : ∀ a b c d : Q, Q.eq (Q.add (Q.sub a b) (Q.sub c d)) (Q.sub (Q.add a c) (Q.add b d)) := by
    intro a b c d
    unfold Q.sub
    apply Q.eq_trans (Q.add_assoc a (Q.neg b) (Q.add c (Q.neg d)))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.eq_symm (Q.add_assoc (Q.neg b) c (Q.neg d))))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_congr (Q.add_comm (Q.neg b) c) (Q.eq_refl _)))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_assoc c (Q.neg b) (Q.neg d)))
    apply Q.eq_trans (Q.eq_symm (Q.add_assoc a c (Q.add (Q.neg b) (Q.neg d))))
    exact Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.neg_add b d))
  exact Q.eq_trans (Q.add_congr (aux _ _ _ _) (Q.eq_refl _)) (aux _ _ _ _)

private theorem dot_sub_left (r1 r2 v : Vec3) :
    Q.eq (Vec3.dot (Vec3.sub r1 r2) v) (Q.sub (Vec3.dot r1 v) (Vec3.dot r2 v)) := by
  unfold Vec3.dot Vec3.sub; dsimp only
  apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.sub_mul _ _ _) (Q.sub_mul _ _ _)) (Q.sub_mul _ _ _))
  have aux : ∀ a b c d : Q, Q.eq (Q.add (Q.sub a b) (Q.sub c d)) (Q.sub (Q.add a c) (Q.add b d)) := by
    intro a b c d
    unfold Q.sub
    apply Q.eq_trans (Q.add_assoc a (Q.neg b) (Q.add c (Q.neg d)))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.eq_symm (Q.add_assoc (Q.neg b) c (Q.neg d))))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_congr (Q.add_comm (Q.neg b) c) (Q.eq_refl _)))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_assoc c (Q.neg b) (Q.neg d)))
    apply Q.eq_trans (Q.eq_symm (Q.add_assoc a c (Q.add (Q.neg b) (Q.neg d))))
    exact Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.neg_add b d))
  exact Q.eq_trans (Q.add_congr (aux _ _ _ _) (Q.eq_refl _)) (aux _ _ _ _)

theorem mulVec_sub (A : Mat3) (u v : Vec3) :
    Vec3.eq (A.mulVec (Vec3.sub u v)) (Vec3.sub (A.mulVec u) (A.mulVec v)) :=
  ⟨dot_sub_right A.r0 u v, dot_sub_right A.r1 u v, dot_sub_right A.r2 u v⟩

theorem sub_mulVec (A B : Mat3) (v : Vec3) :
    Vec3.eq ((sub A B).mulVec v) (Vec3.sub (A.mulVec v) (B.mulVec v)) :=
  ⟨dot_sub_left A.r0 B.r0 v, dot_sub_left A.r1 B.r1 v, dot_sub_left A.r2 B.r2 v⟩

theorem id_mulVec (v : Vec3) : Vec3.eq (id.mulVec v) v := by
  unfold id mulVec Vec3.dot Vec3.eq; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.one_mul v.x) (Q.zero_mul v.y)) (Q.add_zero _))
        (Q.zero_mul v.z)) (Q.add_zero v.x)
  · exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.zero_mul v.x) (Q.one_mul v.y)) (Q.zero_add _))
        (Q.zero_mul v.z)) (Q.add_zero v.y)
  · exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.zero_mul v.x) (Q.zero_mul v.y)) (Q.add_zero _))
        (Q.one_mul v.z)) (Q.zero_add v.z)

theorem mulVec_zero (A : Mat3) : Vec3.eq (A.mulVec Vec3.zero) Vec3.zero := by
  have aux : ∀ r : Vec3, Q.eq (Vec3.dot r Vec3.zero) Q.zero := fun r => by
    unfold Vec3.dot Vec3.zero; dsimp only
    exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_congr (Q.mul_zero _) (Q.mul_zero _)) (Q.add_zero _))
      (Q.mul_zero _)) (Q.add_zero _)
  exact ⟨aux A.r0, aux A.r1, aux A.r2⟩

theorem mulVec_congr_right (A : Mat3) {u v : Vec3} (h : Vec3.eq u v) :
    Vec3.eq (A.mulVec u) (A.mulVec v) := by
  have aux : ∀ r : Vec3, Q.eq (Vec3.dot r u) (Vec3.dot r v) := fun r =>
    Q.add_congr (Q.add_congr (Q.mul_congr (Q.eq_refl _) h.1) (Q.mul_congr (Q.eq_refl _) h.2.1))
      (Q.mul_congr (Q.eq_refl _) h.2.2)
  exact ⟨aux A.r0, aux A.r1, aux A.r2⟩

/-- Helper for associativity `(A * B) v = A (B v)`. -/
private theorem q_sum3_reassoc (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Q) :
    Q.eq
      (Q.add (Q.add (Q.add (Q.add a1 a2) a3) (Q.add (Q.add b1 b2) b3)) (Q.add (Q.add c1 c2) c3))
      (Q.add (Q.add (Q.add (Q.add a1 b1) c1) (Q.add (Q.add a2 b2) c2)) (Q.add (Q.add a3 b3) c3)) := by
  have swap4 : ∀ p q r s : Q, Q.eq (Q.add (Q.add p q) (Q.add r s)) (Q.add (Q.add p r) (Q.add q s)) := by
    intro p q r s
    apply Q.eq_trans (Q.add_assoc p q (Q.add r s))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl p) (Q.eq_symm (Q.add_assoc q r s)))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl p) (Q.add_congr (Q.add_comm q r) (Q.eq_refl s)))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl p) (Q.add_assoc r q s))
    exact Q.eq_symm (Q.add_assoc p r (Q.add q s))
  -- First group (a, b): ((a1+a2)+a3) + ((b1+b2)+b3) = ((a1+b1)+(a2+b2)) + (a3+b3)
  have hab : Q.eq (Q.add (Q.add (Q.add a1 a2) a3) (Q.add (Q.add b1 b2) b3))
                  (Q.add (Q.add (Q.add a1 b1) (Q.add a2 b2)) (Q.add a3 b3)) :=
    Q.eq_trans (swap4 (Q.add a1 a2) a3 (Q.add b1 b2) b3)
      (Q.add_congr (swap4 a1 a2 b1 b2) (Q.eq_refl _))
  -- Now add ((c1+c2)+c3)
  apply Q.eq_trans (Q.add_congr hab (Q.eq_refl _))
  apply Q.eq_trans (swap4 (Q.add (Q.add a1 b1) (Q.add a2 b2)) (Q.add a3 b3) (Q.add c1 c2) c3)
  exact Q.add_congr (swap4 (Q.add a1 b1) (Q.add a2 b2) c1 c2) (Q.eq_refl _)

private theorem dot_mul_eq (r : Vec3) (B : Mat3) (v : Vec3) :
    Q.eq
      (Vec3.dot ⟨Vec3.dot r (col0 B), Vec3.dot r (col1 B), Vec3.dot r (col2 B)⟩ v)
      (Vec3.dot r (B.mulVec v)) := by
  unfold Vec3.dot mulVec col0 col1 col2; dsimp only
  -- Expand LHS: ((r.x*B0x + r.y*B1x + r.z*B2x)*v.x) + ...
  have expandL : ∀ p q s t : Q,
      Q.eq (Q.mul (Q.add (Q.add p q) s) t) (Q.add (Q.add (Q.mul p t) (Q.mul q t)) (Q.mul s t)) := fun p q s t =>
    Q.eq_trans (Q.right_distrib (Q.add p q) s t) (Q.add_congr (Q.right_distrib p q t) (Q.eq_refl _))
  have expandR : ∀ t p q s : Q,
      Q.eq (Q.mul t (Q.add (Q.add p q) s)) (Q.add (Q.add (Q.mul t p) (Q.mul t q)) (Q.mul t s)) := fun t p q s =>
    Q.eq_trans (Q.left_distrib t (Q.add p q) s) (Q.add_congr (Q.left_distrib t p q) (Q.eq_refl _))
  apply Q.eq_trans (Q.add_congr (Q.add_congr (expandL _ _ _ _) (expandL _ _ _ _)) (expandL _ _ _ _))
  apply Q.eq_trans (q_sum3_reassoc _ _ _ _ _ _ _ _ _)
  apply Q.eq_trans _ (Q.eq_symm (Q.add_congr (Q.add_congr (expandR _ _ _ _) (expandR _ _ _ _)) (expandR _ _ _ _)))
  exact Q.add_congr
    (Q.add_congr
      (Q.add_congr (Q.add_congr (Q.mul_assoc _ _ _) (Q.mul_assoc _ _ _)) (Q.mul_assoc _ _ _))
      (Q.add_congr (Q.add_congr (Q.mul_assoc _ _ _) (Q.mul_assoc _ _ _)) (Q.mul_assoc _ _ _)))
    (Q.add_congr (Q.add_congr (Q.mul_assoc _ _ _) (Q.mul_assoc _ _ _)) (Q.mul_assoc _ _ _))

theorem mul_mulVec (A B : Mat3) (v : Vec3) :
    Vec3.eq ((mul A B).mulVec v) (A.mulVec (B.mulVec v)) :=
  ⟨dot_mul_eq A.r0 B v, dot_mul_eq A.r1 B v, dot_mul_eq A.r2 B v⟩

/-! ### Constructive `3×3` Adjugate Identity `adj(A) * A = det(A) * I` -/

/-- Telescoping 3-pair cancellation: `(u - v) + (w - u) + (v - w) = 0`. -/
private theorem q_cancel_3pair (u v w : Q) :
    Q.eq (Q.add (Q.add (Q.sub u v) (Q.sub w u)) (Q.sub v w)) Q.zero := by
  have h1 : Q.eq (Q.add (Q.sub u v) (Q.sub w u)) (Q.sub w v) := by
    unfold Q.sub
    apply Q.eq_trans (Q.add_comm (Q.add u (Q.neg v)) (Q.add w (Q.neg u)))
    apply Q.eq_trans (Q.add_assoc w (Q.neg u) (Q.add u (Q.neg v)))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl w) (Q.eq_symm (Q.add_assoc (Q.neg u) u (Q.neg v))))
    have hu : Q.eq (Q.add (Q.neg u) u) Q.zero := Q.eq_trans (Q.add_comm _ _) (Q.add_neg u)
    exact Q.add_congr (Q.eq_refl w) (Q.eq_trans (Q.add_congr hu (Q.eq_refl _)) (Q.zero_add _))
  have h2 : Q.eq (Q.add (Q.sub w v) (Q.sub v w)) Q.zero := by
    unfold Q.sub
    apply Q.eq_trans (Q.add_assoc w (Q.neg v) (Q.add v (Q.neg w)))
    apply Q.eq_trans (Q.add_congr (Q.eq_refl w) (Q.eq_symm (Q.add_assoc (Q.neg v) v (Q.neg w))))
    have hv : Q.eq (Q.add (Q.neg v) v) Q.zero := Q.eq_trans (Q.add_comm _ _) (Q.add_neg v)
    exact Q.eq_trans (Q.add_congr (Q.eq_refl w) (Q.eq_trans (Q.add_congr hv (Q.eq_refl _)) (Q.zero_add _)))
      (Q.add_neg w)
  exact Q.eq_trans (Q.add_congr h1 (Q.eq_refl _)) h2

private theorem q_triple_eq_perm1 (a b c : Q) :
    Q.eq (Q.mul a (Q.mul b c)) (Q.mul b (Q.mul a c)) := by
  apply Q.eq_trans (Q.eq_symm (Q.mul_assoc a b c))
  apply Q.eq_trans (Q.mul_congr (Q.mul_comm a b) (Q.eq_refl c))
  exact Q.mul_assoc b a c

private theorem q_triple_eq_perm2 (a b c : Q) :
    Q.eq (Q.mul a (Q.mul b c)) (Q.mul c (Q.mul a b)) :=
  Q.eq_trans (Q.eq_symm (Q.mul_assoc a b c)) (Q.mul_comm (Q.mul a b) c)

/-- Generic 3-term cofactor zero-cancellation for identical columns `(p, q, s)` against `(u, v, w)`:
    `p*(q*w - s*v) + q*(s*u - p*w) + s*(p*v - q*u) = 0`. -/
private theorem q_cofactor_zero (p q s u v w : Q) :
    Q.eq
      (Q.add (Q.add (Q.mul p (Q.sub (Q.mul q w) (Q.mul s v)))
                    (Q.mul q (Q.sub (Q.mul s u) (Q.mul p w))))
             (Q.mul s (Q.sub (Q.mul p v) (Q.mul q u))))
      Q.zero := by
  apply Q.eq_trans
    (Q.add_congr (Q.add_congr (Q.mul_sub _ _ _) (Q.mul_sub _ _ _)) (Q.mul_sub _ _ _))
  -- Normalize each triple product to match `q_cancel_3pair (p*q*w) (p*s*v) (q*s*u)`
  let t1 := Q.mul p (Q.mul q w)
  let t2 := Q.mul p (Q.mul s v)
  let t3 := Q.mul q (Q.mul s u)
  have h2 : Q.eq (Q.mul q (Q.mul p w)) t1 := q_triple_eq_perm1 q p w
  have h3a : Q.eq (Q.mul s (Q.mul p v)) t2 := q_triple_eq_perm1 s p v
  have h3b : Q.eq (Q.mul s (Q.mul q u)) t3 := q_triple_eq_perm1 s q u
  apply Q.eq_trans
    (Q.add_congr
      (Q.add_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_refl t3) h2))
      (Q.sub_congr h3a h3b))
  exact q_cancel_3pair t1 t2 t3

/-- Generic 3-term determinant permutation identity:
    expanding along column 1 or column 2 yields the exact same `det(A)`. -/
private theorem q_det_expand_eq (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Q) :
    Q.eq
      (Q.add (Q.add (Q.mul b0 (Q.sub (Q.mul c1 a2) (Q.mul a1 c2)))
                    (Q.mul b1 (Q.sub (Q.mul a0 c2) (Q.mul c0 a2))))
             (Q.mul b2 (Q.sub (Q.mul c0 a1) (Q.mul a0 c1))))
      (Q.add (Q.add (Q.mul a0 (Q.sub (Q.mul b1 c2) (Q.mul c1 b2)))
                    (Q.mul a1 (Q.sub (Q.mul c0 b2) (Q.mul b0 c2))))
             (Q.mul a2 (Q.sub (Q.mul b0 c1) (Q.mul c0 b1)))) := by
  -- Expand both sides into `+(p1+p2+p3) - (n1+n2+n3)` and compare terms.
  have aux : ∀ u1 v1 u2 v2 u3 v3 : Q,
      Q.eq (Q.add (Q.add (Q.sub u1 v1) (Q.sub u2 v2)) (Q.sub u3 v3))
           (Q.sub (Q.add (Q.add u1 u2) u3) (Q.add (Q.add v1 v2) v3)) := by
    intro u1 v1 u2 v2 u3 v3
    have pair : ∀ p q r s : Q, Q.eq (Q.add (Q.sub p q) (Q.sub r s)) (Q.sub (Q.add p r) (Q.add q s)) := by
      intro p q r s; unfold Q.sub
      apply Q.eq_trans (Q.add_assoc p (Q.neg q) (Q.add r (Q.neg s)))
      apply Q.eq_trans (Q.add_congr (Q.eq_refl p) (Q.eq_symm (Q.add_assoc (Q.neg q) r (Q.neg s))))
      apply Q.eq_trans (Q.add_congr (Q.eq_refl p) (Q.add_congr (Q.add_comm (Q.neg q) r) (Q.eq_refl _)))
      apply Q.eq_trans (Q.add_congr (Q.eq_refl p) (Q.add_assoc r (Q.neg q) (Q.neg s)))
      apply Q.eq_trans (Q.eq_symm (Q.add_assoc p r (Q.add (Q.neg q) (Q.neg s))))
      exact Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.neg_add q s))
    exact Q.eq_trans (Q.add_congr (pair u1 v1 u2 v2) (Q.eq_refl _)) (pair (Q.add u1 u2) (Q.add v1 v2) u3 v3)
  have hL : Q.eq
      (Q.add (Q.add (Q.mul b0 (Q.sub (Q.mul c1 a2) (Q.mul a1 c2)))
                    (Q.mul b1 (Q.sub (Q.mul a0 c2) (Q.mul c0 a2))))
             (Q.mul b2 (Q.sub (Q.mul c0 a1) (Q.mul a0 c1))))
      (Q.sub (Q.add (Q.add (Q.mul b0 (Q.mul c1 a2)) (Q.mul b1 (Q.mul a0 c2))) (Q.mul b2 (Q.mul c0 a1)))
             (Q.add (Q.add (Q.mul b0 (Q.mul a1 c2)) (Q.mul b1 (Q.mul c0 a2))) (Q.mul b2 (Q.mul a0 c1)))) :=
    Q.eq_trans
      (Q.add_congr (Q.add_congr (Q.mul_sub b0 _ _) (Q.mul_sub b1 _ _)) (Q.mul_sub b2 _ _))
      (aux _ _ _ _ _ _)
  have hR : Q.eq
      (Q.add (Q.add (Q.mul a0 (Q.sub (Q.mul b1 c2) (Q.mul c1 b2)))
                    (Q.mul a1 (Q.sub (Q.mul c0 b2) (Q.mul b0 c2))))
             (Q.mul a2 (Q.sub (Q.mul b0 c1) (Q.mul c0 b1))))
      (Q.sub (Q.add (Q.add (Q.mul a0 (Q.mul b1 c2)) (Q.mul a1 (Q.mul c0 b2))) (Q.mul a2 (Q.mul b0 c1)))
             (Q.add (Q.add (Q.mul a0 (Q.mul c1 b2)) (Q.mul a1 (Q.mul b0 c2))) (Q.mul a2 (Q.mul c0 b1)))) :=
    Q.eq_trans
      (Q.add_congr (Q.add_congr (Q.mul_sub a0 _ _) (Q.mul_sub a1 _ _)) (Q.mul_sub a2 _ _))
      (aux _ _ _ _ _ _)
  apply Q.eq_trans hL
  apply Q.eq_trans _ (Q.eq_symm hR)
  have rot3 : ∀ x y z : Q, Q.eq (Q.add (Q.add x y) z) (Q.add (Q.add y z) x) := fun x y z =>
    Q.eq_trans (Q.add_assoc x y z) (Q.add_comm x (Q.add y z))
  apply Q.sub_congr
  · -- Positives: (b0*c1*a2 + b1*a0*c2) + b2*c0*a1  vs  (a0*b1*c2 + a1*c0*b2) + a2*b0*c1
    apply Q.eq_trans (rot3 _ _ _)
    exact Q.add_congr
      (Q.add_congr (q_triple_eq_perm1 b1 a0 c2)
        (Q.eq_trans (q_triple_eq_perm2 b2 c0 a1) (Q.mul_congr (Q.eq_refl _) (Q.mul_comm b2 c0))))
      (q_triple_eq_perm2 b0 c1 a2)
  · -- Negatives: (b0*a1*c2 + b1*c0*a2) + b2*a0*c1  vs  (a0*c1*b2 + a1*b0*c2) + a2*c0*b1
    apply Q.eq_trans (Q.add_comm _ _)
    apply Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _))
    exact Q.add_congr
      (Q.add_congr
        (Q.eq_trans (q_triple_eq_perm1 b2 a0 c1) (Q.mul_congr (Q.eq_refl _) (Q.mul_comm b2 c1)))
        (q_triple_eq_perm1 b0 a1 c2))
      (Q.eq_trans (q_triple_eq_perm2 b1 c0 a2) (Q.mul_congr (Q.eq_refl _) (Q.mul_comm b1 c0)))

/-- **Constructive `3×3` Adjugate Identity**:
    For every `A : Mat3` and `v : Vec3`, `adj(A) (A v) = det(A) • v`. -/
theorem adj_mulVec_mulVec (A : Mat3) (v : Vec3) :
    Vec3.eq (A.adj.mulVec (A.mulVec v)) (Vec3.scale A.det v) := by
  have hmul : Vec3.eq ((mul A.adj A).mulVec v) (A.adj.mulVec (A.mulVec v)) := mul_mulVec A.adj A v
  apply Vec3.eq_trans (Vec3.eq_symm hmul)
  unfold mul mulVec adj col0 col1 col2 Vec3.dot Vec3.scale det Vec3.eq; dsimp only
  -- Row 0 of `adj(A) * A`: `[det A, 0, 0]`
  have d00 : Q.eq (Q.add (Q.add (Q.mul (Q.sub (Q.mul A.r1.y A.r2.z) (Q.mul A.r1.z A.r2.y)) A.r0.x)
                                (Q.mul (Q.sub (Q.mul A.r0.z A.r2.y) (Q.mul A.r0.y A.r2.z)) A.r1.x))
                         (Q.mul (Q.sub (Q.mul A.r0.y A.r1.z) (Q.mul A.r0.z A.r1.y)) A.r2.x))
                  A.det := by
    unfold det; dsimp only
    exact Q.add_congr (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.mul_comm _ _)
  have d01 : Q.eq (Q.add (Q.add (Q.mul (Q.sub (Q.mul A.r1.y A.r2.z) (Q.mul A.r1.z A.r2.y)) A.r0.y)
                                (Q.mul (Q.sub (Q.mul A.r0.z A.r2.y) (Q.mul A.r0.y A.r2.z)) A.r1.y))
                         (Q.mul (Q.sub (Q.mul A.r0.y A.r1.z) (Q.mul A.r0.z A.r1.y)) A.r2.y))
                  Q.zero := by
    apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.mul_comm _ _))
    apply Q.eq_trans
      (Q.add_congr
        (Q.add_congr
          (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _)))
          (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.mul_comm _ _) (Q.eq_refl _))))
        (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _))))
    exact q_cofactor_zero A.r0.y A.r1.y A.r2.y A.r0.z A.r1.z A.r2.z
  have d02 : Q.eq (Q.add (Q.add (Q.mul (Q.sub (Q.mul A.r1.y A.r2.z) (Q.mul A.r1.z A.r2.y)) A.r0.z)
                                (Q.mul (Q.sub (Q.mul A.r0.z A.r2.y) (Q.mul A.r0.y A.r2.z)) A.r1.z))
                         (Q.mul (Q.sub (Q.mul A.r0.y A.r1.z) (Q.mul A.r0.z A.r1.y)) A.r2.z))
                  Q.zero := by
    apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.mul_comm _ _))
    -- Negate the `q_cofactor_zero` arguments via `sub (b*a) (d*c) = neg (sub (d*c) (b*a))`
    have hflip : ∀ u v : Q, Q.eq (Q.sub u v) (Q.neg (Q.sub v u)) := fun u v => by
      apply Q.eq_symm
      apply Q.eq_trans (Q.neg_add v (Q.neg u))
      apply Q.eq_trans (Q.add_comm (Q.neg v) (Q.neg (Q.neg u)))
      exact Q.add_congr (Q.neg_neg u) (Q.eq_refl _)
    have hz := q_cofactor_zero A.r0.z A.r1.z A.r2.z A.r0.y A.r1.y A.r2.y
    have hneg : Q.eq
        (Q.add (Q.add (Q.mul A.r0.z (Q.sub (Q.mul A.r1.y A.r2.z) (Q.mul A.r1.z A.r2.y)))
                      (Q.mul A.r1.z (Q.sub (Q.mul A.r0.z A.r2.y) (Q.mul A.r0.y A.r2.z))))
               (Q.mul A.r2.z (Q.sub (Q.mul A.r0.y A.r1.z) (Q.mul A.r0.z A.r1.y))))
        (Q.neg (Q.add (Q.add (Q.mul A.r0.z (Q.sub (Q.mul A.r1.z A.r2.y) (Q.mul A.r2.z A.r1.y)))
                             (Q.mul A.r1.z (Q.sub (Q.mul A.r2.z A.r0.y) (Q.mul A.r0.z A.r2.y))))
                      (Q.mul A.r2.z (Q.sub (Q.mul A.r0.z A.r1.y) (Q.mul A.r1.z A.r0.y))))) := by
      apply Q.eq_trans _ (Q.eq_symm (Q.eq_trans (Q.neg_add _ _) (Q.add_congr (Q.neg_add _ _) (Q.eq_refl _))))
      refine Q.add_congr (Q.add_congr ?_ ?_) ?_
      · apply Q.eq_trans _ (Q.mul_neg _ _)
        apply Q.mul_congr (Q.eq_refl _)
        exact Q.eq_trans (hflip _ _) (Q.neg_congr (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _)))
      · apply Q.eq_trans _ (Q.mul_neg _ _)
        apply Q.mul_congr (Q.eq_refl _)
        exact Q.eq_trans (hflip _ _) (Q.neg_congr (Q.sub_congr (Q.mul_comm _ _) (Q.eq_refl _)))
      · apply Q.eq_trans _ (Q.mul_neg _ _)
        apply Q.mul_congr (Q.eq_refl _)
        exact Q.eq_trans (hflip _ _) (Q.neg_congr (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _)))
    exact Q.eq_trans hneg (Q.neg_congr hz)
  -- Row 1 of `adj(A) * A`: `[0, det A, 0]`
  have d10 : Q.eq (Q.add (Q.add (Q.mul (Q.sub (Q.mul A.r1.z A.r2.x) (Q.mul A.r1.x A.r2.z)) A.r0.x)
                                (Q.mul (Q.sub (Q.mul A.r0.x A.r2.z) (Q.mul A.r0.z A.r2.x)) A.r1.x))
                         (Q.mul (Q.sub (Q.mul A.r0.z A.r1.x) (Q.mul A.r0.x A.r1.z)) A.r2.x))
                  Q.zero := by
    apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.mul_comm _ _))
    have hflip : ∀ u v : Q, Q.eq (Q.sub u v) (Q.neg (Q.sub v u)) := fun u v => by
      apply Q.eq_symm
      apply Q.eq_trans (Q.neg_add v (Q.neg u))
      apply Q.eq_trans (Q.add_comm (Q.neg v) (Q.neg (Q.neg u)))
      exact Q.add_congr (Q.neg_neg u) (Q.eq_refl _)
    have hz := q_cofactor_zero A.r0.x A.r1.x A.r2.x A.r0.z A.r1.z A.r2.z
    have hneg : Q.eq
        (Q.add (Q.add (Q.mul A.r0.x (Q.sub (Q.mul A.r1.z A.r2.x) (Q.mul A.r1.x A.r2.z)))
                      (Q.mul A.r1.x (Q.sub (Q.mul A.r0.x A.r2.z) (Q.mul A.r0.z A.r2.x))))
               (Q.mul A.r2.x (Q.sub (Q.mul A.r0.z A.r1.x) (Q.mul A.r0.x A.r1.z))))
        (Q.neg (Q.add (Q.add (Q.mul A.r0.x (Q.sub (Q.mul A.r1.x A.r2.z) (Q.mul A.r2.x A.r1.z)))
                             (Q.mul A.r1.x (Q.sub (Q.mul A.r2.x A.r0.z) (Q.mul A.r0.x A.r2.z))))
                      (Q.mul A.r2.x (Q.sub (Q.mul A.r0.x A.r1.z) (Q.mul A.r1.x A.r0.z))))) := by
      apply Q.eq_trans _ (Q.eq_symm (Q.eq_trans (Q.neg_add _ _) (Q.add_congr (Q.neg_add _ _) (Q.eq_refl _))))
      refine Q.add_congr (Q.add_congr ?_ ?_) ?_
      · apply Q.eq_trans _ (Q.mul_neg _ _)
        apply Q.mul_congr (Q.eq_refl _)
        exact Q.eq_trans (hflip _ _) (Q.neg_congr (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _)))
      · apply Q.eq_trans _ (Q.mul_neg _ _)
        apply Q.mul_congr (Q.eq_refl _)
        exact Q.eq_trans (hflip _ _) (Q.neg_congr (Q.sub_congr (Q.mul_comm _ _) (Q.eq_refl _)))
      · apply Q.eq_trans _ (Q.mul_neg _ _)
        apply Q.mul_congr (Q.eq_refl _)
        exact Q.eq_trans (hflip _ _) (Q.neg_congr (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _)))
    exact Q.eq_trans hneg (Q.neg_congr hz)
  have d11 : Q.eq (Q.add (Q.add (Q.mul (Q.sub (Q.mul A.r1.z A.r2.x) (Q.mul A.r1.x A.r2.z)) A.r0.y)
                                (Q.mul (Q.sub (Q.mul A.r0.x A.r2.z) (Q.mul A.r0.z A.r2.x)) A.r1.y))
                         (Q.mul (Q.sub (Q.mul A.r0.z A.r1.x) (Q.mul A.r0.x A.r1.z)) A.r2.y))
                  A.det := by
    unfold det; dsimp only
    apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.mul_comm _ _))
    exact q_det_expand_eq A.r0.x A.r1.x A.r2.x A.r0.y A.r1.y A.r2.y A.r0.z A.r1.z A.r2.z
  have d12 : Q.eq (Q.add (Q.add (Q.mul (Q.sub (Q.mul A.r1.z A.r2.x) (Q.mul A.r1.x A.r2.z)) A.r0.z)
                                (Q.mul (Q.sub (Q.mul A.r0.x A.r2.z) (Q.mul A.r0.z A.r2.x)) A.r1.z))
                         (Q.mul (Q.sub (Q.mul A.r0.z A.r1.x) (Q.mul A.r0.x A.r1.z)) A.r2.z))
                  Q.zero := by
    apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.mul_comm _ _))
    apply Q.eq_trans
      (Q.add_congr
        (Q.add_congr
          (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _)))
          (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.mul_comm _ _) (Q.eq_refl _))))
        (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _))))
    exact q_cofactor_zero A.r0.z A.r1.z A.r2.z A.r0.x A.r1.x A.r2.x
  -- Row 2 of `adj(A) * A`: `[0, 0, det A]`
  have d20 : Q.eq (Q.add (Q.add (Q.mul (Q.sub (Q.mul A.r1.x A.r2.y) (Q.mul A.r1.y A.r2.x)) A.r0.x)
                                (Q.mul (Q.sub (Q.mul A.r0.y A.r2.x) (Q.mul A.r0.x A.r2.y)) A.r1.x))
                         (Q.mul (Q.sub (Q.mul A.r0.x A.r1.y) (Q.mul A.r0.y A.r1.x)) A.r2.x))
                  Q.zero := by
    apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.mul_comm _ _))
    apply Q.eq_trans
      (Q.add_congr
        (Q.add_congr
          (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _)))
          (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.mul_comm _ _) (Q.eq_refl _))))
        (Q.mul_congr (Q.eq_refl _) (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _))))
    exact q_cofactor_zero A.r0.x A.r1.x A.r2.x A.r0.y A.r1.y A.r2.y
  have d21 : Q.eq (Q.add (Q.add (Q.mul (Q.sub (Q.mul A.r1.x A.r2.y) (Q.mul A.r1.y A.r2.x)) A.r0.y)
                                (Q.mul (Q.sub (Q.mul A.r0.y A.r2.x) (Q.mul A.r0.x A.r2.y)) A.r1.y))
                         (Q.mul (Q.sub (Q.mul A.r0.x A.r1.y) (Q.mul A.r0.y A.r1.x)) A.r2.y))
                  Q.zero := by
    apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.mul_comm _ _))
    have hflip : ∀ u v : Q, Q.eq (Q.sub u v) (Q.neg (Q.sub v u)) := fun u v => by
      apply Q.eq_symm
      apply Q.eq_trans (Q.neg_add v (Q.neg u))
      apply Q.eq_trans (Q.add_comm (Q.neg v) (Q.neg (Q.neg u)))
      exact Q.add_congr (Q.neg_neg u) (Q.eq_refl _)
    have hz := q_cofactor_zero A.r0.y A.r1.y A.r2.y A.r0.x A.r1.x A.r2.x
    have hneg : Q.eq
        (Q.add (Q.add (Q.mul A.r0.y (Q.sub (Q.mul A.r1.x A.r2.y) (Q.mul A.r1.y A.r2.x)))
                      (Q.mul A.r1.y (Q.sub (Q.mul A.r0.y A.r2.x) (Q.mul A.r0.x A.r2.y))))
               (Q.mul A.r2.y (Q.sub (Q.mul A.r0.x A.r1.y) (Q.mul A.r0.y A.r1.x))))
        (Q.neg (Q.add (Q.add (Q.mul A.r0.y (Q.sub (Q.mul A.r1.y A.r2.x) (Q.mul A.r2.y A.r1.x)))
                             (Q.mul A.r1.y (Q.sub (Q.mul A.r2.y A.r0.x) (Q.mul A.r0.y A.r2.x))))
                      (Q.mul A.r2.y (Q.sub (Q.mul A.r0.y A.r1.x) (Q.mul A.r1.y A.r0.x))))) := by
      apply Q.eq_trans _ (Q.eq_symm (Q.eq_trans (Q.neg_add _ _) (Q.add_congr (Q.neg_add _ _) (Q.eq_refl _))))
      refine Q.add_congr (Q.add_congr ?_ ?_) ?_
      · apply Q.eq_trans _ (Q.mul_neg _ _)
        apply Q.mul_congr (Q.eq_refl _)
        exact Q.eq_trans (hflip _ _) (Q.neg_congr (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _)))
      · apply Q.eq_trans _ (Q.mul_neg _ _)
        apply Q.mul_congr (Q.eq_refl _)
        exact Q.eq_trans (hflip _ _) (Q.neg_congr (Q.sub_congr (Q.mul_comm _ _) (Q.eq_refl _)))
      · apply Q.eq_trans _ (Q.mul_neg _ _)
        apply Q.mul_congr (Q.eq_refl _)
        exact Q.eq_trans (hflip _ _) (Q.neg_congr (Q.sub_congr (Q.eq_refl _) (Q.mul_comm _ _)))
    exact Q.eq_trans hneg (Q.neg_congr hz)
  have d22 : Q.eq (Q.add (Q.add (Q.mul (Q.sub (Q.mul A.r1.x A.r2.y) (Q.mul A.r1.y A.r2.x)) A.r0.z)
                                (Q.mul (Q.sub (Q.mul A.r0.y A.r2.x) (Q.mul A.r0.x A.r2.y)) A.r1.z))
                         (Q.mul (Q.sub (Q.mul A.r0.x A.r1.y) (Q.mul A.r0.y A.r1.x)) A.r2.z))
                  A.det := by
    unfold det; dsimp only
    apply Q.eq_trans (Q.add_congr (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)) (Q.mul_comm _ _))
    have hstep1 := q_det_expand_eq A.r0.y A.r1.y A.r2.y A.r0.z A.r1.z A.r2.z A.r0.x A.r1.x A.r2.x
    have hstep2 := q_det_expand_eq A.r0.x A.r1.x A.r2.x A.r0.y A.r1.y A.r2.y A.r0.z A.r1.z A.r2.z
    exact Q.eq_trans hstep1 hstep2
  -- Assemble the 3 coordinates of `(adj(A) * A) v = det(A) • v`.
  refine ⟨?_, ?_, ?_⟩
  · apply Q.eq_trans
      (Q.add_congr
        (Q.add_congr (Q.mul_congr d00 (Q.eq_refl v.x)) (Q.eq_trans (Q.mul_congr d01 (Q.eq_refl v.y)) (Q.zero_mul v.y)))
        (Q.eq_trans (Q.mul_congr d02 (Q.eq_refl v.z)) (Q.zero_mul v.z)))
    exact Q.eq_trans (Q.add_congr (Q.add_zero _) (Q.eq_refl _)) (Q.add_zero _)
  · apply Q.eq_trans
      (Q.add_congr
        (Q.add_congr (Q.eq_trans (Q.mul_congr d10 (Q.eq_refl v.x)) (Q.zero_mul v.x)) (Q.mul_congr d11 (Q.eq_refl v.y)))
        (Q.eq_trans (Q.mul_congr d12 (Q.eq_refl v.z)) (Q.zero_mul v.z)))
    exact Q.eq_trans (Q.add_congr (Q.zero_add _) (Q.eq_refl _)) (Q.add_zero _)
  · apply Q.eq_trans
      (Q.add_congr
        (Q.add_congr (Q.eq_trans (Q.mul_congr d20 (Q.eq_refl v.x)) (Q.zero_mul v.x))
                     (Q.eq_trans (Q.mul_congr d21 (Q.eq_refl v.y)) (Q.zero_mul v.y)))
        (Q.mul_congr d22 (Q.eq_refl v.z)))
    exact Q.eq_trans (Q.add_congr (Q.add_zero _) (Q.eq_refl _)) (Q.zero_add _)

/-- **Non-singular `3×3` Preconditioner Injectivity**:
    If `det(Y) ≠ 0`, then `Y v = 0 ⇒ v = 0`. -/
theorem eq_zero_of_mulVec_eq_zero {Y : Mat3} {v : Vec3}
    (hdet : ¬ Q.eq Y.det Q.zero)
    (hYv : Vec3.eq (Y.mulVec v) Vec3.zero) :
    Vec3.eq v Vec3.zero := by
  have hadj := adj_mulVec_mulVec Y v
  have hzero : Vec3.eq (Y.adj.mulVec (Y.mulVec v)) Vec3.zero :=
    Vec3.eq_trans (mulVec_congr_right Y.adj hYv) (mulVec_zero Y.adj)
  have hsc : Vec3.eq (Vec3.scale Y.det v) Vec3.zero := Vec3.eq_trans (Vec3.eq_symm hadj) hzero
  have cancel : ∀ a : Q, Q.eq (Q.mul Y.det a) Q.zero → Q.eq a Q.zero := fun a ha => by
    cases Q.eq_zero_or_eq_zero_of_mul_eq_zero ha with
    | inl hd => exact False.elim (hdet hd)
    | inr h0 => exact h0
  exact ⟨cancel v.x hsc.1, cancel v.y hsc.2.1, cancel v.z hsc.2.2⟩

end Mat3

/-! ## Section 3: Exact Rational Krawczyk Contraction & Certification Theorems -/

/-- Krawczyk operator `K(x) = x - Y F(x)`. -/
def krawczykOp (Y : Mat3) (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  Vec3.sub x (Y.mulVec (F x))

/-- Krawczyk iterates `K^n(x0)`. -/
def krawczykIter (Y : Mat3) (F : Vec3 → Vec3) (x0 : Vec3) : Nat → Vec3
  | 0 => x0
  | Nat.succ n => krawczykOp Y F (krawczykIter Y F x0 n)

/-- Exact rational Krawczyk certificate hypotheses for `F : Vec3 → Vec3` on `B_∞(x0, r)`. -/
structure KrawczykHyp (F : Vec3 → Vec3) (x0 : Vec3) (r q : Q) (Y : Mat3) where
  r_nonneg : Q.le Q.zero r
  q_nonneg : Q.le Q.zero q
  q_lt_one : Q.lt q Q.one
  det_ne_zero : ¬ Q.eq Y.det Q.zero
  /-- Mean-value secant contraction bound: on `B_∞(x0, r)`, `F(x) - F(y) = J_xy (x - y)`
      with `‖I - Y J_xy‖_∞ ≤ q`. -/
  secant_contract : ∀ x y : Vec3, Vec3.inBox x0 r x → Vec3.inBox x0 r y →
    ∃ J : Mat3,
      Vec3.eq (Vec3.sub (F x) (F y)) (J.mulVec (Vec3.sub x y)) ∧
      Q.le (Mat3.sub Mat3.id (Mat3.mul Y J)).normInf q
  /-- Residual condition: `‖Y F(x0)‖_∞ + q * r ≤ r` (equivalently `‖Y F(x0)‖_∞ ≤ (1 - q) * r`). -/
  residual_bound : Q.le (Q.add (Vec3.normInf (Y.mulVec (F x0))) (Q.mul q r)) r

/-- **Fixed Point ↔ Root Equivalence**:
    For any non-singular `Y` (`det Y ≠ 0`), `K(x) = x ↔ F(x) = 0`. -/
theorem krawczyk_fixed_iff_root {Y : Mat3} {F : Vec3 → Vec3} {x : Vec3}
    (hdet : ¬ Q.eq Y.det Q.zero) :
    Vec3.eq (krawczykOp Y F x) x ↔ Vec3.eq (F x) Vec3.zero := by
  constructor
  · intro hfix
    have hsub : Vec3.eq (Vec3.sub x (krawczykOp Y F x)) Vec3.zero :=
      Vec3.sub_eq_zero_of_eq (Vec3.eq_symm hfix)
    -- `x - (x - Y F x) = Y F x`
    have hid : ∀ a b : Q, Q.eq (Q.sub a (Q.sub a b)) b := fun a b => by
      unfold Q.sub
      apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.neg_add a (Q.neg b)))
      apply Q.eq_trans (Q.eq_symm (Q.add_assoc a (Q.neg a) (Q.neg (Q.neg b))))
      exact Q.eq_trans (Q.add_congr (Q.add_neg a) (Q.neg_neg b)) (Q.zero_add b)
    have hYF : Vec3.eq (Y.mulVec (F x)) Vec3.zero :=
      ⟨Q.eq_trans (Q.eq_symm (hid x.x _)) hsub.1,
       Q.eq_trans (Q.eq_symm (hid x.y _)) hsub.2.1,
       Q.eq_trans (Q.eq_symm (hid x.z _)) hsub.2.2⟩
    exact Mat3.eq_zero_of_mulVec_eq_zero hdet hYF
  · intro hroot
    have hYF : Vec3.eq (Y.mulVec (F x)) Vec3.zero :=
      Vec3.eq_trans (Mat3.mulVec_congr_right Y hroot) (Mat3.mulVec_zero Y)
    have aux : ∀ a b : Q, Q.eq b Q.zero → Q.eq (Q.sub a b) a := fun a b hb => by
      unfold Q.sub
      exact Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.neg_congr hb)) (Q.add_zero a)
    exact ⟨aux x.x _ hYF.1, aux x.y _ hYF.2.1, aux x.z _ hYF.2.2⟩

/-- **Krawczyk Lipschitz Contraction Theorem**:
    For all `x, y ∈ B_∞(x0, r)`, `‖K(x) - K(y)‖_∞ ≤ q * ‖x - y‖_∞`. -/
theorem krawczyk_contraction {F : Vec3 → Vec3} {x0 : Vec3} {r q : Q} {Y : Mat3}
    (H : KrawczykHyp F x0 r q Y) {x y : Vec3}
    (hx : Vec3.inBox x0 r x) (hy : Vec3.inBox x0 r y) :
    Q.le (Vec3.normInf (Vec3.sub (krawczykOp Y F x) (krawczykOp Y F y)))
         (Q.mul q (Vec3.normInf (Vec3.sub x y))) := by
  cases H.secant_contract x y hx hy with
  | intro J hJ =>
    -- K(x) - K(y) = (x - y) - Y (F(x) - F(y)) = (I - Y J) (x - y)
    have h1 : Vec3.eq (Vec3.sub (krawczykOp Y F x) (krawczykOp Y F y))
                      (Vec3.sub (Vec3.sub x y) (Vec3.sub (Y.mulVec (F x)) (Y.mulVec (F y)))) := by
      have aux : ∀ a b c d : Q, Q.eq (Q.sub (Q.sub a b) (Q.sub c d)) (Q.sub (Q.sub a c) (Q.sub b d)) := by
        intro a b c d; unfold Q.sub
        apply Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.neg_add c (Q.neg d)))
        apply Q.eq_trans (Q.add_assoc a (Q.neg b) (Q.add (Q.neg c) (Q.neg (Q.neg d))))
        apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.eq_symm (Q.add_assoc (Q.neg b) (Q.neg c) _)))
        apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_congr (Q.add_comm (Q.neg b) (Q.neg c)) (Q.eq_refl _)))
        apply Q.eq_trans (Q.add_congr (Q.eq_refl a) (Q.add_assoc (Q.neg c) (Q.neg b) _))
        apply Q.eq_trans (Q.eq_symm (Q.add_assoc a (Q.neg c) (Q.add (Q.neg b) _)))
        exact Q.add_congr (Q.eq_refl _) (Q.eq_symm (Q.neg_add b (Q.neg d)))
      exact ⟨aux _ _ _ _, aux _ _ _ _, aux _ _ _ _⟩
    have h2 : Vec3.eq (Vec3.sub (Y.mulVec (F x)) (Y.mulVec (F y)))
                      ((Mat3.mul Y J).mulVec (Vec3.sub x y)) := by
      apply Vec3.eq_trans (Vec3.eq_symm (Mat3.mulVec_sub Y (F x) (F y)))
      apply Vec3.eq_trans (Mat3.mulVec_congr_right Y hJ.1)
      exact Vec3.eq_symm (Mat3.mul_mulVec Y J (Vec3.sub x y))
    have hidv := Mat3.id_mulVec (Vec3.sub x y)
    have h3 : Vec3.eq (Vec3.sub (krawczykOp Y F x) (krawczykOp Y F y))
                      ((Mat3.sub Mat3.id (Mat3.mul Y J)).mulVec (Vec3.sub x y)) := by
      apply Vec3.eq_trans h1
      have hmid : Vec3.eq
          (Vec3.sub (Vec3.sub x y) (Vec3.sub (Y.mulVec (F x)) (Y.mulVec (F y))))
          (Vec3.sub (Mat3.id.mulVec (Vec3.sub x y)) ((Mat3.mul Y J).mulVec (Vec3.sub x y))) :=
        ⟨Q.sub_congr (Q.eq_symm hidv.1) h2.1,
         Q.sub_congr (Q.eq_symm hidv.2.1) h2.2.1,
         Q.sub_congr (Q.eq_symm hidv.2.2) h2.2.2⟩
      exact Vec3.eq_trans hmid (Vec3.eq_symm (Mat3.sub_mulVec Mat3.id (Mat3.mul Y J) (Vec3.sub x y)))
    have hnorm := Mat3.normInf_mulVec_le (Mat3.sub Mat3.id (Mat3.mul Y J)) (Vec3.sub x y)
    have hq := Q.mul_le_mul_of_nonneg_right hJ.2 (Vec3.normInf_nonneg (Vec3.sub x y))
    exact Q.le_congr (Q.eq_symm (Vec3.normInf_congr h3)) (Q.eq_refl _) (Q.le_trans hnorm hq)

/-- **Krawczyk Self-Map Theorem**:
    `x ∈ B_∞(x0, r) ⇒ K(x) ∈ B_∞(x0, r)`. -/
theorem krawczyk_self_map {F : Vec3 → Vec3} {x0 : Vec3} {r q : Q} {Y : Mat3}
    (H : KrawczykHyp F x0 r q Y) {x : Vec3} (hx : Vec3.inBox x0 r x) :
    Vec3.inBox x0 r (krawczykOp Y F x) := by
  unfold Vec3.inBox
  have hx0 : Vec3.inBox x0 r x0 := by
    unfold Vec3.inBox
    have hz : Vec3.eq (Vec3.sub x0 x0) Vec3.zero := Vec3.sub_eq_zero_of_eq (Vec3.eq_refl x0)
    have hn : Q.eq (Vec3.normInf (Vec3.sub x0 x0)) Q.zero :=
      Q.eq_trans (Vec3.normInf_congr hz) Vec3.normInf_zero
    exact Q.le_congr (Q.eq_symm hn) (Q.eq_refl r) H.r_nonneg
  have htri := Vec3.normInf_sub_triangle (krawczykOp Y F x) (krawczykOp Y F x0) x0
  have hstep1 : Q.le (Vec3.normInf (Vec3.sub (krawczykOp Y F x) (krawczykOp Y F x0))) (Q.mul q r) :=
    Q.le_trans (krawczyk_contraction H hx hx0) (Q.mul_le_mul_of_nonneg_left hx H.q_nonneg)
  -- `K(x0) - x0 = - Y F(x0)`, so `‖K(x0) - x0‖_∞ = ‖Y F(x0)‖_∞`
  have hk0 : Q.eq (Vec3.normInf (Vec3.sub (krawczykOp Y F x0) x0))
                  (Vec3.normInf (Y.mulVec (F x0))) := by
    have hsub : ∀ a b : Q, Q.eq (Q.sub (Q.sub a b) a) (Q.neg b) := fun a b => by
      unfold Q.sub
      apply Q.eq_trans (Q.add_comm (Q.add a (Q.neg b)) (Q.neg a))
      apply Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.neg a) a (Q.neg b)))
      exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_comm _ _) (Q.add_neg a)) (Q.eq_refl _)) (Q.zero_add _)
    exact Q.max_congr
      (Q.eq_trans (Q.abs_congr (hsub x0.x _)) (Q.abs_neg _))
      (Q.max_congr
        (Q.eq_trans (Q.abs_congr (hsub x0.y _)) (Q.abs_neg _))
        (Q.eq_trans (Q.abs_congr (hsub x0.z _)) (Q.abs_neg _)))
  have htot := Q.add_le_add hstep1 (Q.le_of_eq hk0)
  have hcomm : Q.eq (Q.add (Q.mul q r) (Vec3.normInf (Y.mulVec (F x0))))
                    (Q.add (Vec3.normInf (Y.mulVec (F x0))) (Q.mul q r)) := Q.add_comm _ _
  exact Q.le_trans htri (Q.le_trans (Q.le_congr (Q.eq_refl _) hcomm htot) H.residual_bound)

/-- Every Krawczyk iterate remains inside the certified box `B_∞(x0, r)`. -/
theorem krawczyk_iter_in_box {F : Vec3 → Vec3} {x0 : Vec3} {r q : Q} {Y : Mat3}
    (H : KrawczykHyp F x0 r q Y) (n : Nat) :
    Vec3.inBox x0 r (krawczykIter Y F x0 n) := by
  induction n with
  | zero =>
    unfold krawczykIter Vec3.inBox
    have hz : Vec3.eq (Vec3.sub x0 x0) Vec3.zero := Vec3.sub_eq_zero_of_eq (Vec3.eq_refl x0)
    have hn : Q.eq (Vec3.normInf (Vec3.sub x0 x0)) Q.zero :=
      Q.eq_trans (Vec3.normInf_congr hz) Vec3.normInf_zero
    exact Q.le_congr (Q.eq_symm hn) (Q.eq_refl r) H.r_nonneg
  | succ k ih =>
    exact krawczyk_self_map H ih

/-- **Exact Geometric Step Decay**:
    `‖K^{n+1}(x0) - K^n(x0)‖_∞ ≤ q^n * ‖Y F(x0)‖_∞`. -/
theorem krawczyk_iter_step_bound {F : Vec3 → Vec3} {x0 : Vec3} {r q : Q} {Y : Mat3}
    (H : KrawczykHyp F x0 r q Y) (n : Nat) :
    Q.le (Vec3.normInf (Vec3.sub (krawczykIter Y F x0 (Nat.succ n)) (krawczykIter Y F x0 n)))
         (Q.mul (Q.pow q n) (Vec3.normInf (Y.mulVec (F x0)))) := by
  induction n with
  | zero =>
    unfold krawczykIter Q.pow
    have hk0 : Q.eq (Vec3.normInf (Vec3.sub (krawczykOp Y F x0) x0))
                    (Vec3.normInf (Y.mulVec (F x0))) := by
      have hsub : ∀ a b : Q, Q.eq (Q.sub (Q.sub a b) a) (Q.neg b) := fun a b => by
        unfold Q.sub
        apply Q.eq_trans (Q.add_comm (Q.add a (Q.neg b)) (Q.neg a))
        apply Q.eq_trans (Q.eq_symm (Q.add_assoc (Q.neg a) a (Q.neg b)))
        exact Q.eq_trans (Q.add_congr (Q.eq_trans (Q.add_comm _ _) (Q.add_neg a)) (Q.eq_refl _)) (Q.zero_add _)
      exact Q.max_congr
        (Q.eq_trans (Q.abs_congr (hsub x0.x _)) (Q.abs_neg _))
        (Q.max_congr
          (Q.eq_trans (Q.abs_congr (hsub x0.y _)) (Q.abs_neg _))
          (Q.eq_trans (Q.abs_congr (hsub x0.z _)) (Q.abs_neg _)))
    exact Q.le_of_eq (Q.eq_trans hk0 (Q.eq_symm (Q.one_mul _)))
  | succ k ih =>
    have hcon := krawczyk_contraction H (krawczyk_iter_in_box H (Nat.succ k)) (krawczyk_iter_in_box H k)
    have hmul := Q.mul_le_mul_of_nonneg_left ih H.q_nonneg
    have hre : Q.eq (Q.mul q (Q.mul (Q.pow q k) (Vec3.normInf (Y.mulVec (F x0)))))
                    (Q.mul (Q.pow q (Nat.succ k)) (Vec3.normInf (Y.mulVec (F x0)))) := by
      change Q.eq (Q.mul q (Q.mul (Q.pow q k) (Vec3.normInf (Y.mulVec (F x0)))))
                  (Q.mul (Q.mul (Q.pow q k) q) (Vec3.normInf (Y.mulVec (F x0))))
      exact Q.eq_trans (Q.eq_symm (Q.mul_assoc q (Q.pow q k) _))
        (Q.mul_congr (Q.mul_comm q (Q.pow q k)) (Q.eq_refl _))
    exact Q.le_trans hcon (Q.le_congr (Q.eq_refl _) hre hmul)

private theorem q_pow_add (q : Q) (a b : Nat) :
    Q.eq (Q.pow q (a + b)) (Q.mul (Q.pow q a) (Q.pow q b)) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    change Q.eq (Q.pow q a) (Q.mul (Q.pow q a) Q.one)
    exact Q.eq_symm (Q.mul_one _)
  | succ j ihj =>
    rw [Nat.add_succ]
    change Q.eq (Q.mul (Q.pow q (a + j)) q) (Q.mul (Q.pow q a) (Q.mul (Q.pow q j) q))
    exact Q.eq_trans (Q.mul_congr ihj (Q.eq_refl q)) (Q.mul_assoc _ _ _)

private theorem q_geomSum_nonneg {q : Q} (hq : Q.le Q.zero q) (m : Nat) :
    Q.le Q.zero (Q.geomSum q m) := by
  induction m with
  | zero => exact Q.le_refl Q.zero
  | succ k ihk =>
    change Q.le Q.zero (Q.add (Q.geomSum q k) (Q.pow q k))
    exact Q.le_congr (Q.eq_symm (Q.add_zero Q.zero)) (Q.eq_refl _)
      (Q.add_le_add ihk (Q.pow_nonneg hq k))

/-- **Constructive Geometric Cauchy Convergence Bound**:
    For all `n, m : Nat`, `‖K^{n+m}(x0) - K^n(x0)‖_∞ ≤ q^n * r`.
    (Combined with completeness of the compact real box `B_∞(x0, r) ⊂ ℝ^3`, this yields
    an exact certified real root `x* ∈ B_∞(x0, r)`.) -/
theorem krawczyk_iter_cauchy_bound {F : Vec3 → Vec3} {x0 : Vec3} {r q : Q} {Y : Mat3}
    (H : KrawczykHyp F x0 r q Y) (n m : Nat) :
    Q.le (Vec3.normInf (Vec3.sub (krawczykIter Y F x0 (n + m)) (krawczykIter Y F x0 n)))
         (Q.mul (Q.pow q n) r) := by
  -- First show `‖K^{n+m}(x0) - K^n(x0)‖_∞ ≤ q^n * geomSum q m * ‖Y F(x0)‖_∞`.
  have hsum : Q.le (Vec3.normInf (Vec3.sub (krawczykIter Y F x0 (n + m)) (krawczykIter Y F x0 n)))
                   (Q.mul (Q.mul (Q.pow q n) (Q.geomSum q m)) (Vec3.normInf (Y.mulVec (F x0)))) := by
    induction m with
    | zero =>
      rw [Nat.add_zero]
      change Q.le (Vec3.normInf (Vec3.sub (krawczykIter Y F x0 n) (krawczykIter Y F x0 n)))
                  (Q.mul (Q.mul (Q.pow q n) Q.zero) (Vec3.normInf (Y.mulVec (F x0))))
      have hz : Vec3.eq (Vec3.sub (krawczykIter Y F x0 n) (krawczykIter Y F x0 n)) Vec3.zero :=
        Vec3.sub_eq_zero_of_eq (Vec3.eq_refl _)
      have hL : Q.eq (Vec3.normInf (Vec3.sub (krawczykIter Y F x0 n) (krawczykIter Y F x0 n))) Q.zero :=
        Q.eq_trans (Vec3.normInf_congr hz) Vec3.normInf_zero
      have hR : Q.eq (Q.mul (Q.mul (Q.pow q n) Q.zero) (Vec3.normInf (Y.mulVec (F x0)))) Q.zero :=
        Q.eq_trans (Q.mul_congr (Q.mul_zero _) (Q.eq_refl _)) (Q.zero_mul _)
      exact Q.le_of_eq (Q.eq_trans hL (Q.eq_symm hR))
    | succ k ih =>
      rw [Nat.add_succ]
      have htri := Vec3.normInf_sub_triangle
        (krawczykIter Y F x0 (Nat.succ (n + k)))
        (krawczykIter Y F x0 (n + k))
        (krawczykIter Y F x0 n)
      have hstep := krawczyk_iter_step_bound H (n + k)
      have hstep' : Q.le (Vec3.normInf (Vec3.sub (krawczykIter Y F x0 (Nat.succ (n + k))) (krawczykIter Y F x0 (n + k))))
                         (Q.mul (Q.mul (Q.pow q n) (Q.pow q k)) (Vec3.normInf (Y.mulVec (F x0)))) :=
        Q.le_congr (Q.eq_refl _) (Q.mul_congr (q_pow_add q n k) (Q.eq_refl _)) hstep
      have hcomb := Q.add_le_add hstep' ih
      have hdist : Q.eq
          (Q.add (Q.mul (Q.mul (Q.pow q n) (Q.pow q k)) (Vec3.normInf (Y.mulVec (F x0))))
                 (Q.mul (Q.mul (Q.pow q n) (Q.geomSum q k)) (Vec3.normInf (Y.mulVec (F x0)))))
          (Q.mul (Q.mul (Q.pow q n) (Q.geomSum q (Nat.succ k))) (Vec3.normInf (Y.mulVec (F x0)))) := by
        change Q.eq
          (Q.add (Q.mul (Q.mul (Q.pow q n) (Q.pow q k)) (Vec3.normInf (Y.mulVec (F x0))))
                 (Q.mul (Q.mul (Q.pow q n) (Q.geomSum q k)) (Vec3.normInf (Y.mulVec (F x0)))))
          (Q.mul (Q.mul (Q.pow q n) (Q.add (Q.geomSum q k) (Q.pow q k))) (Vec3.normInf (Y.mulVec (F x0))))
        apply Q.eq_trans (Q.add_comm _ _)
        apply Q.eq_trans (Q.eq_symm (Q.right_distrib _ _ _))
        exact Q.mul_congr (Q.eq_symm (Q.left_distrib _ _ _)) (Q.eq_refl _)
      exact Q.le_trans htri (Q.le_congr (Q.eq_refl _) hdist hcomb)
  -- From `‖Y F(x0)‖_∞ + q*r ≤ r`, deduce `‖Y F(x0)‖_∞ ≤ (1 - q) * r`.
  have hres : Q.le (Vec3.normInf (Y.mulVec (F x0))) (Q.mul (Q.sub Q.one q) r) := by
    have h1 := Q.add_le_add_right H.residual_bound (Q.neg (Q.mul q r))
    have hL : Q.eq (Q.add (Q.add (Vec3.normInf (Y.mulVec (F x0))) (Q.mul q r)) (Q.neg (Q.mul q r)))
                   (Vec3.normInf (Y.mulVec (F x0))) :=
      Q.eq_trans (Q.add_assoc _ _ _) (Q.eq_trans (Q.add_congr (Q.eq_refl _) (Q.add_neg _)) (Q.add_zero _))
    have hR : Q.eq (Q.sub r (Q.mul q r)) (Q.mul (Q.sub Q.one q) r) :=
      Q.eq_trans (Q.sub_congr (Q.eq_symm (Q.one_mul r)) (Q.eq_refl _)) (Q.eq_symm (Q.sub_mul Q.one q r))
    exact Q.le_congr hL hR h1
  have hgs_nn : Q.le Q.zero (Q.geomSum q m) := q_geomSum_nonneg H.q_nonneg m
  have hqn_nn : Q.le Q.zero (Q.pow q n) := Q.pow_nonneg H.q_nonneg n
  have hmul1 := Q.mul_le_mul_of_nonneg_left hres (Q.mul_nonneg hqn_nn hgs_nn)
  -- `q^n * geomSum q m * ((1 - q) * r) = q^n * (geomSum q m * (1 - q)) * r ≤ q^n * 1 * r = q^n * r`
  have hre : Q.eq (Q.mul (Q.mul (Q.pow q n) (Q.geomSum q m)) (Q.mul (Q.sub Q.one q) r))
                  (Q.mul (Q.pow q n) (Q.mul (Q.mul (Q.geomSum q m) (Q.sub Q.one q)) r)) := by
    apply Q.eq_trans (Q.mul_assoc (Q.pow q n) (Q.geomSum q m) (Q.mul (Q.sub Q.one q) r))
    exact Q.mul_congr (Q.eq_refl _) (Q.eq_symm (Q.mul_assoc (Q.geomSum q m) (Q.sub Q.one q) r))
  have hgs1 := Q.geomSum_mul_one_sub_le_one H.q_nonneg m
  have hmul2 : Q.le (Q.mul (Q.pow q n) (Q.mul (Q.mul (Q.geomSum q m) (Q.sub Q.one q)) r))
                    (Q.mul (Q.pow q n) r) := by
    have hstep := Q.mul_le_mul_of_nonneg_right hgs1 H.r_nonneg
    have hstep' : Q.le (Q.mul (Q.mul (Q.geomSum q m) (Q.sub Q.one q)) r) r :=
      Q.le_congr (Q.eq_refl _) (Q.one_mul r) hstep
    exact Q.mul_le_mul_of_nonneg_left hstep' hqn_nn
  exact Q.le_trans hsum (Q.le_trans (Q.le_congr (Q.eq_refl _) hre hmul1) hmul2)

/-- **Krawczyk Uniqueness Theorem**:
    Any two roots `x, y ∈ B_∞(x0, r)` of `F` are equal (`Vec3.eq x y`). -/
theorem krawczyk_root_unique {F : Vec3 → Vec3} {x0 : Vec3} {r q : Q} {Y : Mat3}
    (H : KrawczykHyp F x0 r q Y) {x y : Vec3}
    (hx : Vec3.inBox x0 r x) (hy : Vec3.inBox x0 r y)
    (hFx : Vec3.eq (F x) Vec3.zero) (hFy : Vec3.eq (F y) Vec3.zero) :
    Vec3.eq x y := by
  have hKx := (krawczyk_fixed_iff_root H.det_ne_zero).mpr hFx
  have hKy := (krawczyk_fixed_iff_root H.det_ne_zero).mpr hFy
  have hcon := krawczyk_contraction H hx hy
  have hsub : Vec3.eq (Vec3.sub (krawczykOp Y F x) (krawczykOp Y F y)) (Vec3.sub x y) :=
    ⟨Q.sub_congr hKx.1 hKy.1, Q.sub_congr hKx.2.1 hKy.2.1, Q.sub_congr hKx.2.2 hKy.2.2⟩
  have hd_le : Q.le (Vec3.normInf (Vec3.sub x y)) (Q.mul q (Vec3.normInf (Vec3.sub x y))) :=
    Q.le_congr (Vec3.normInf_congr hsub) (Q.eq_refl _) hcon
  let d := Vec3.normInf (Vec3.sub x y)
  have hd_nn : Q.le Q.zero d := Vec3.normInf_nonneg _
  cases Q.lt_trichotomy Q.zero d with
  | inl hd_pos =>
    have hlt : Q.lt (Q.mul q d) (Q.mul Q.one d) := Q.mul_lt_mul_of_pos_right H.q_lt_one hd_pos
    have hlt' : Q.lt (Q.mul q d) d := Q.lt_congr (Q.eq_refl _) (Q.one_mul d) hlt
    exact False.elim (Q.not_lt_of_le hd_le hlt')
  | inr hd_le0 =>
    have hd0 : Q.eq d Q.zero := by
      cases hd_le0 with
      | inl heq => exact Q.eq_symm heq
      | inr hneg => exact False.elim (Q.not_lt_of_le hd_nn hneg)
    exact Vec3.eq_of_sub_eq_zero (Vec3.eq_zero_of_normInf_eq_zero hd0)

/-- **Pairwise Box Separation → Distinct Roots**:
    If `r0 + r1 < ‖x0 - x1‖_∞`, then no point can lie in both `B_∞(x0, r0)` and `B_∞(x1, r1)`,
    so roots certified in disjoint boxes are strictly distinct. -/
theorem krawczyk_disjoint_boxes_distinct_roots {x0 x1 u v : Vec3} {r0 r1 : Q}
    (hsep : Q.lt (Q.add r0 r1) (Vec3.normInf (Vec3.sub x0 x1)))
    (hu : Vec3.inBox x0 r0 u) (hv : Vec3.inBox x1 r1 v) :
    ¬ Vec3.eq u v := by
  intro huv
  have hux1 : Q.le (Vec3.normInf (Vec3.sub u x1)) r1 :=
    Q.le_congr
      (Vec3.normInf_congr ⟨Q.sub_congr (Q.eq_symm huv.1) (Q.eq_refl _),
                           Q.sub_congr (Q.eq_symm huv.2.1) (Q.eq_refl _),
                           Q.sub_congr (Q.eq_symm huv.2.2) (Q.eq_refl _)⟩)
      (Q.eq_refl r1) hv
  have hx0u : Q.le (Vec3.normInf (Vec3.sub x0 u)) r0 :=
    Q.le_congr (Vec3.normInf_sub_comm u x0) (Q.eq_refl r0) hu
  have htri : Q.le (Vec3.normInf (Vec3.sub x0 x1)) (Q.add r0 r1) :=
    Q.le_trans (Vec3.normInf_sub_triangle x0 u x1) (Q.add_le_add hx0u hux1)
  exact Q.not_lt_of_le htri hsep

/-- **Certified Unique Harmonic Saddle + Exact Morse Index Theorem**:
    Given a Krawczyk hypothesis `H` on `B_∞(x0, r)`, a root `x* ∈ B_∞(x0, r)` with
    `F(x*) = 0`, a traceless Hessian `H_hess(x*)`, and a strict determinant enclosure
    `|det H(x*) - det H(x0)| < |det H(x0)|`:
    1. `x*` is the **unique** root of `F` in `B_∞(x0, r)`.
    2. `det H(x*)` strictly retains the sign of `det H(x0)`.
    3. Every rational eigenvalue triple `(l1, l2, l3)` matching Vieta's trace/determinant
       identities for `H_hess(x*)` has exact Morse index `1` (`det < 0`) or `2` (`det > 0`). -/
theorem krawczyk_certifies_morse_index_1 {F : Vec3 → Vec3} {H_hess : Vec3 → SymMat3}
    {x0 x_star : Vec3} {r q : Q} {Y : Mat3}
    (H : KrawczykHyp F x0 r q Y)
    (hx : Vec3.inBox x0 r x_star)
    (hroot : Vec3.eq (F x_star) Vec3.zero)
    (htrace : (H_hess x_star).isTraceless)
    (hdet0 : Q.lt (H_hess x0).det Q.zero)
    (henc : Q.lt (Q.abs (Q.sub (H_hess x_star).det (H_hess x0).det)) (Q.abs (H_hess x0).det)) :
    (∀ y : Vec3, Vec3.inBox x0 r y → Vec3.eq (F y) Vec3.zero → Vec3.eq y x_star) ∧
    Q.lt (H_hess x_star).det Q.zero ∧
    (∀ l1 l2 l3 : Q,
      Q.eq (Q.add (Q.add l1 l2) l3) (H_hess x_star).trace →
      Q.eq (Q.mul (Q.mul l1 l2) l3) (H_hess x_star).det →
      qIsIndex1 l1 l2 l3) := by
  have hdet_star : Q.lt (H_hess x_star).det Q.zero := det_neg_preserved hdet0 henc
  refine ⟨fun y hy hFy => krawczyk_root_unique H hy hx hFy hroot, hdet_star, ?_⟩
  intro l1 l2 l3 hsum hprod
  exact traceless_symMat3_q_index1 (H_hess x_star) htrace l1 l2 l3 hsum hprod hdet_star

theorem krawczyk_certifies_morse_index_2 {F : Vec3 → Vec3} {H_hess : Vec3 → SymMat3}
    {x0 x_star : Vec3} {r q : Q} {Y : Mat3}
    (H : KrawczykHyp F x0 r q Y)
    (hx : Vec3.inBox x0 r x_star)
    (hroot : Vec3.eq (F x_star) Vec3.zero)
    (htrace : (H_hess x_star).isTraceless)
    (hdet0 : Q.lt Q.zero (H_hess x0).det)
    (henc : Q.lt (Q.abs (Q.sub (H_hess x_star).det (H_hess x0).det)) (Q.abs (H_hess x0).det)) :
    (∀ y : Vec3, Vec3.inBox x0 r y → Vec3.eq (F y) Vec3.zero → Vec3.eq y x_star) ∧
    Q.lt Q.zero (H_hess x_star).det ∧
    (∀ l1 l2 l3 : Q,
      Q.eq (Q.add (Q.add l1 l2) l3) (H_hess x_star).trace →
      Q.eq (Q.mul (Q.mul l1 l2) l3) (H_hess x_star).det →
      qIsIndex2 l1 l2 l3) := by
  have hdet_star : Q.lt Q.zero (H_hess x_star).det := det_pos_preserved hdet0 henc
  refine ⟨fun y hy hFy => krawczyk_root_unique H hy hx hFy hroot, hdet_star, ?_⟩
  intro l1 l2 l3 hsum hprod
  exact traceless_symMat3_q_index2 (H_hess x_star) htrace l1 l2 l3 hsum hprod hdet_star

end HarmonicPoincareHopf
