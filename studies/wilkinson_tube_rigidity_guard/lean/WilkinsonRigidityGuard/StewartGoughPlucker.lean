/-
  StewartGoughPlucker.lean
  Pure-Init Lean 4.36.0 (`axioms ⊆ {propext}`) formalization of 3D Stewart-Gough
  parallel-robot Plucker-line Jacobian identities, architectural singularities,
  and exact rigidity certificates:
    1. Exact Plucker cross-difference identity `A × B = A × (B - A)` (proving overflow-free
       world-frame Plucker assembly equals the exact definition identically).
    2. Exact Euclidean translation law `(A + T) × (B + T) = A × B + T × (B - A)`.
    3. Universal Merlet 6-6 linear-complex screw singularity theorem:
       for ALL 6-leg platforms satisfying `k*(z_B - z_A) + (x_A y_B - y_A x_B) = 0`,
       the non-zero screw twist `ξ = (0, 0, k, 0, 0, 1)` lies in `ker J` and `det 6 J = 0`!
    4. Universal Hunt 3-3 median-dual octahedral singularity theorem:
       for ALL scalene base triangles `U0, U1, U2` (`U0 + U1 + U2 = 0`) and ALL heights `h`,
       the exact helical yaw-heave twist `ξ = (0, 0, Δ, 0, 0, h)` lies in `ker J`
       and `det 6 J = 0` identically!
    5. Concrete off-singularity 6-leg Stewart-Gough exact rigidity certificate:
       `det 6 J = -5 ≠ 0` and exact adjugate `B * J = -5 * I_6` proving `ker J = {0}`.
-/

import WilkinsonRigidityGuard.ExactDet

namespace WilkinsonRigidityGuard

/-- 3D integer point `(x, y, z) ∈ Z^3`. -/
abbrev Pt3 := Int × Int × Int

def vecSub3 (a b : Pt3) : Pt3 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def vecAdd3 (a b : Pt3) : Pt3 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def cross3 (a b : Pt3) : Pt3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

/-- Exact Plucker moment identity `A × B = A × (B - A)` over `Z^3`. -/
theorem plucker_cross_diff_identity (a b : Pt3) :
    cross3 a b = cross3 a (vecSub3 b a) := by
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, by_, bz⟩
  let env : Nat → Int := fun i =>
    match i with | 0 => ax | 1 => ay | 2 => az | 3 => bx | 4 => by_ | _ => bz
  let vax := PExpr.var 0; let vay := PExpr.var 1; let vaz := PExpr.var 2
  let vbx := PExpr.var 3; let vby := PExpr.var 4; let vbz := PExpr.var 5
  unfold cross3 vecSub3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact evalExpr_eq_of_normExpr_eq env
      (vay * vbz - vaz * vby) (vay * (vbz - vaz) - vaz * (vby - vay)) rfl
  · exact evalExpr_eq_of_normExpr_eq env
      (vaz * vbx - vax * vbz) (vaz * (vbx - vax) - vax * (vbz - vaz)) rfl
  · exact evalExpr_eq_of_normExpr_eq env
      (vax * vby - vay * vbx) (vax * (vby - vay) - vay * (vbx - vax)) rfl

/-- Exact Euclidean translation law `(A + T) × (B + T) = A × B + T × (B - A)` over `Z^3`. -/
theorem plucker_moment_translate (a b t : Pt3) :
    cross3 (vecAdd3 a t) (vecAdd3 b t) = vecAdd3 (cross3 a b) (cross3 t (vecSub3 b a)) := by
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, by_, bz⟩
  rcases t with ⟨tx, ty, tz⟩
  let env : Nat → Int := fun i =>
    match i with
    | 0 => ax | 1 => ay | 2 => az
    | 3 => bx | 4 => by_ | 5 => bz
    | 6 => tx | 7 => ty | _ => tz
  let vax := PExpr.var 0; let vay := PExpr.var 1; let vaz := PExpr.var 2
  let vbx := PExpr.var 3; let vby := PExpr.var 4; let vbz := PExpr.var 5
  let vtx := PExpr.var 6; let vty := PExpr.var 7; let vtz := PExpr.var 8
  unfold cross3 vecAdd3 vecSub3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact evalExpr_eq_of_normExpr_eq env
      ((vay + vty) * (vbz + vtz) - (vaz + vtz) * (vby + vty))
      ((vay * vbz - vaz * vby) + (vty * (vbz - vaz) - vtz * (vby - vay))) rfl
  · exact evalExpr_eq_of_normExpr_eq env
      ((vaz + vtz) * (vbx + vtx) - (vax + vtx) * (vbz + vtz))
      ((vaz * vbx - vax * vbz) + (vtz * (vbx - vax) - vtx * (vbz - vaz))) rfl
  · exact evalExpr_eq_of_normExpr_eq env
      ((vax + vtx) * (vby + vty) - (vay + vty) * (vbx + vtx))
      ((vax * vby - vay * vbx) + (vtx * (vby - vay) - vty * (vbx - vax))) rfl

/-- 6x6 Stewart-Gough Plucker-line Jacobian `J[i] = [B_i - A_i, A_i × B_i]`. -/
def sgPluckerMatrix (A B : Fin 6 → Pt3) : Fin 6 → Fin 6 → Int :=
  fun r c =>
    let a := A r
    let b := B r
    let d := vecSub3 b a
    let m := cross3 a b
    match c.val with
    | 0 => d.1
    | 1 => d.2.1
    | 2 => d.2.2
    | 3 => m.1
    | 4 => m.2.1
    | _ => m.2.2

/-- UNIVERSAL MERLET 6-6 LINEAR-COMPLEX SCREW SINGULARITY THEOREM:
    If all 6 legs lie in the linear complex `k*(z_B - z_A) + (x_A y_B - y_A x_B) = 0`,
    then the non-zero screw twist `ξ = (0, 0, k, 0, 0, 1)` lies in `ker J`
    and `det 6 (sgPluckerMatrix A B) = 0` identically! -/
theorem merlet_linear_complex_det6_zero
    (k : Int) (A B : Fin 6 → Pt3)
    (hcomplex : ∀ i : Fin 6,
      k * ((B i).2.2 - (A i).2.2) + ((A i).1 * (B i).2.1 - (A i).2.1 * (B i).1) = 0) :
    det 6 (sgPluckerMatrix A B) = 0 := by
  let xi : Fin 6 → Int := fun c =>
    match c.val with
    | 2 => k
    | 5 => 1
    | _ => 0
  let k5 : Fin 6 := ⟨5, by decide⟩
  have hxi5 : xi k5 ≠ 0 := by show (1 : Int) ≠ 0; decide
  apply det_eq_zero_of_col_nullvec (sgPluckerMatrix A B) xi k5 hxi5
  intro i
  have hi := hcomplex i
  unfold matVec
  rw [finSum_six]
  simp only [sgPluckerMatrix, vecSub3, cross3, xi, Int.mul_zero, Int.zero_add, Int.mul_one]
  rw [Int.mul_comm ((B i).2.2 - (A i).2.2) k]
  exact hi

/-- UNIVERSAL HUNT 3-3 MEDIAN-DUAL OCTAHEDRAL SINGULARITY THEOREM:
    For ANY centered base triangle `U0 = (x0, y0, 0)`, `U1 = (x1, y1, 0)`,
    `U2 = (-x0-x1, -y0-y1, 0)` and ANY platform height `h : Int` (with `h ≠ 0` or `Δ ≠ 0`),
    placing platform vertices `V0 = U1 - U2`, `V1 = U2 - U0`, `V2 = U0 - U1` in `z = h`
    (so platform edges are parallel to the base medians) forces the pure vertical
    helical screw twist `ξ = (0, 0, Δ, 0, 0, h)` into `ker J` and `det 6 J = 0` identically! -/
theorem hunt_33_octahedral_det6_zero
    (x0 y0 x1 y1 h : Int)
    (hnontriv : h ≠ 0 ∨ x0 * y1 - y0 * x1 ≠ 0) :
    let u0 : Pt3 := (x0, y0, 0)
    let u1 : Pt3 := (x1, y1, 0)
    let u2 : Pt3 := (-x0 - x1, -y0 - y1, 0)
    let v0 : Pt3 := (x1 - (-x0 - x1), y1 - (-y0 - y1), h)
    let v1 : Pt3 := ((-x0 - x1) - x0, (-y0 - y1) - y0, h)
    let v2 : Pt3 := (x0 - x1, y0 - y1, h)
    let A : Fin 6 → Pt3 := fun r =>
      match r.val with
      | 0 => u0 | 1 => u0 | 2 => u1 | 3 => u1 | 4 => u2 | _ => u2
    let B : Fin 6 → Pt3 := fun r =>
      match r.val with
      | 0 => v1 | 1 => v2 | 2 => v2 | 3 => v0 | 4 => v0 | _ => v1
    det 6 (sgPluckerMatrix A B) = 0 := by
  intro u0 u1 u2 v0 v1 v2 A B
  let delta : Int := x0 * y1 - y0 * x1
  let xi : Fin 6 → Int := fun c =>
    match c.val with
    | 2 => delta
    | 5 => h
    | _ => 0
  let env : Nat → Int := fun i =>
    match i with | 0 => x0 | 1 => y0 | 2 => x1 | 3 => y1 | _ => h
  let vx0 := PExpr.var 0; let vy0 := PExpr.var 1
  let vx1 := PExpr.var 2; let vy1 := PExpr.var 3; let vh := PExpr.var 4
  let vd := vx0 * vy1 - vy0 * vx1
  have hnull : ∀ i : Fin 6, matVec (sgPluckerMatrix A B) xi i = 0 := by
    intro i
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      unfold matVec; rw [finSum_six]
      simp only [sgPluckerMatrix, vecSub3, cross3, xi, delta, A, B, u0, u1, u2, v0, v1, v2,
        Int.mul_zero, Int.zero_add, Int.sub_zero]
      exact evalExpr_eq_of_normExpr_eq env
        (vh * vd + (vx0 * ((-vy0 - vy1) - vy0) - vy0 * ((-vx0 - vx1) - vx0)) * vh) 0 rfl
    | 1 =>
      unfold matVec; rw [finSum_six]
      simp only [sgPluckerMatrix, vecSub3, cross3, xi, delta, A, B, u0, u1, u2, v0, v1, v2,
        Int.mul_zero, Int.zero_add, Int.sub_zero]
      exact evalExpr_eq_of_normExpr_eq env
        (vh * vd + (vx0 * (vy0 - vy1) - vy0 * (vx0 - vx1)) * vh) 0 rfl
    | 2 =>
      unfold matVec; rw [finSum_six]
      simp only [sgPluckerMatrix, vecSub3, cross3, xi, delta, A, B, u0, u1, u2, v0, v1, v2,
        Int.mul_zero, Int.zero_add, Int.sub_zero]
      exact evalExpr_eq_of_normExpr_eq env
        (vh * vd + (vx1 * (vy0 - vy1) - vy1 * (vx0 - vx1)) * vh) 0 rfl
    | 3 =>
      unfold matVec; rw [finSum_six]
      simp only [sgPluckerMatrix, vecSub3, cross3, xi, delta, A, B, u0, u1, u2, v0, v1, v2,
        Int.mul_zero, Int.zero_add, Int.sub_zero]
      exact evalExpr_eq_of_normExpr_eq env
        (vh * vd + (vx1 * (vy1 - (-vy0 - vy1)) - vy1 * (vx1 - (-vx0 - vx1))) * vh) 0 rfl
    | 4 =>
      unfold matVec; rw [finSum_six]
      simp only [sgPluckerMatrix, vecSub3, cross3, xi, delta, A, B, u0, u1, u2, v0, v1, v2,
        Int.mul_zero, Int.zero_add, Int.sub_zero]
      exact evalExpr_eq_of_normExpr_eq env
        (vh * vd + ((-vx0 - vx1) * (vy1 - (-vy0 - vy1)) - (-vy0 - vy1) * (vx1 - (-vx0 - vx1))) * vh) 0 rfl
    | 5 =>
      unfold matVec; rw [finSum_six]
      simp only [sgPluckerMatrix, vecSub3, cross3, xi, delta, A, B, u0, u1, u2, v0, v1, v2,
        Int.mul_zero, Int.zero_add, Int.sub_zero]
      exact evalExpr_eq_of_normExpr_eq env
        (vh * vd + ((-vx0 - vx1) * ((-vy0 - vy1) - vy0) - (-vy0 - vy1) * ((-vx0 - vx1) - vx0)) * vh) 0 rfl
    | n + 6 =>
      exact absurd hiv (Nat.not_lt.mpr (Nat.le_add_left 6 n))
  rcases hnontriv with hh | hd
  · let k5 : Fin 6 := ⟨5, by decide⟩
    exact det_eq_zero_of_col_nullvec (sgPluckerMatrix A B) xi k5 hh hnull
  · let k2 : Fin 6 := ⟨2, by decide⟩
    exact det_eq_zero_of_col_nullvec (sgPluckerMatrix A B) xi k2 hd hnull

/-- Concrete off-singularity 6-leg Stewart-Gough platform (`det 6 J = -5 ≠ 0`). -/
def sgOffSingA : Fin 6 → Pt3 := fun r =>
  match r.val with
  | 0 => (0, 0, 0) | 1 => (1, 0, 0) | 2 => (0, 1, 0)
  | 3 => (1, 1, 0) | 4 => (2, 0, 0) | _ => (0, 2, 0)

def sgOffSingB : Fin 6 → Pt3 := fun r =>
  match r.val with
  | 0 => (0, 0, 1)  | 1 => (1, 1, 1)  | 2 => (-1, 1, 1)
  | 3 => (2, 1, 1)  | 4 => (1, -1, 2) | _ => (-1, 2, 2)

def sgOffSingAdj : Fin 6 → Fin 6 → Int := fun r c =>
  match r.val, c.val with
  | 0, 0 => -12 | 0, 1 => -2 | 0, 2 => 26  | 0, 3 => 10  | 0, 4 => -2 | 0, 5 => -9
  | 1, 0 => 20  | 1, 1 => 0  | 1, 2 => -40 | 1, 3 => -20 | 1, 4 => 5  | 1, 5 => 15
  | 2, 0 => -5  | 2, 1 => 0  | 2, 2 => 0   | 2, 3 => 0   | 2, 4 => 0  | 2, 5 => 0
  | 3, 0 => 6   | 3, 1 => 1  | 3, 2 => -8  | 3, 3 => -5  | 3, 4 => 1  | 3, 5 => 2
  | 4, 0 => 2   | 4, 1 => 2  | 4, 2 => -11 | 4, 3 => -5  | 4, 4 => 2  | 4, 5 => 4
  | 5, 0 => -13 | 5, 1 => -3 | 5, 2 => 29  | 5, 3 => 15  | 5, 4 => -3 | 5, 5 => -11
  | _, _ => 0

theorem sg_off_singularity_det6_nonzero :
    det 6 (sgPluckerMatrix sgOffSingA sgOffSingB) = -5 := by
  decide

theorem sg_off_singularity_adjugate_identity :
    ∀ i j : Fin 6, matMul sgOffSingAdj (sgPluckerMatrix sgOffSingA sgOffSingB) i j =
      if i = j then (-5 : Int) else 0 := by
  decide

theorem sg_off_singularity_infinitesimally_rigid :
    ∀ v : Fin 6 → Int,
      (∀ i, matVec (sgPluckerMatrix sgOffSingA sgOffSingB) v i = 0) → (∀ j, v j = 0) :=
  kernel_trivial_of_adjugate
    (sgPluckerMatrix sgOffSingA sgOffSingB) sgOffSingAdj (-5) (by decide)
    sg_off_singularity_adjugate_identity

end WilkinsonRigidityGuard
