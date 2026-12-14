/-
  K33ConicPureCondition.lean
  Pure-Init Lean 4.36.0 (`axioms ⊆ {propext}`) formalization of White-Whiteley /
  Bolker-Roth K_{3,3} conic pure-condition algebraic factorization & exact rigidity:
    1. Universal Bolker-Roth conic infinitesimal flex identity for ANY conic Q(x,y) = 0
       and ANY 6 points in Z^2 (bar-length differential = 2*(Q(p_i) - Q(p_j)) = 0).
    2. Exact symbolic vanishing of det 6 (conicMatrix pts) = 0 for ALL 6 points on ANY
       non-trivial conic (including universal parabola, circle, and hyperbola families).
    3. Exact pinned K_{3,3} rigidity matrix R_pinned (9x9), symbolic Bolker-Roth flex
       non-triviality (proving it is NOT an infinitesimal Euclidean rigid motion),
       and concrete off-conic rigid realization certificate with exact integer adjugate
       proving `ker R_pinned = {0}` and `det 6 M_conic = 12 ≠ 0`.
-/

import WilkinsonRigidityGuard.ExactDet

namespace WilkinsonRigidityGuard

/-- Planar point `(x, y) ∈ Z^2`. -/
abbrev Pt2 := Int × Int

/-- General conic polynomial `Q(x, y) = A x^2 + B x y + C y^2 + D x + E y + F`. -/
def conicEval (A B C D E F : Int) (p : Pt2) : Int :=
  A * p.1 * p.1 + B * p.1 * p.2 + C * p.2 * p.2 + D * p.1 + E * p.2 + F

/-- Exact gradient `∇Q(x, y) = (2Ax + By + D, Bx + 2Cy + E)`. -/
def conicGrad (A B C D E : Int) (p : Pt2) : Pt2 :=
  (2 * A * p.1 + B * p.2 + D, B * p.1 + 2 * C * p.2 + E)

/-- Infinitesimal bar-length constraint `(p_i - p_j) · (v_i - v_j)`. -/
def barDiff (pi pj vi vj : Pt2) : Int :=
  (pi.1 - pj.1) * (vi.1 - vj.1) + (pi.2 - pj.2) * (vi.2 - vj.2)

/-- UNIVERSAL BOLKER-ROTH CONIC FLEX IDENTITY:
    Assigning `v_i = +∇Q(p_i)` on one bipartition class and `v_j = -∇Q(p_j)` on the other
    yields `(p_i - p_j) · (v_i - v_j) = 2 * (Q(p_i) - Q(p_j))` identically over `Int`. -/
theorem bolker_roth_conic_flex_identity
    (A B C D E F : Int) (pi pj : Pt2) :
    let vi := conicGrad A B C D E pi
    let vj := (-(conicGrad A B C D E pj).1, -(conicGrad A B C D E pj).2)
    barDiff pi pj vi vj = 2 * (conicEval A B C D E F pi - conicEval A B C D E F pj) := by
  rcases pi with ⟨xi, yi⟩
  rcases pj with ⟨xj, yj⟩
  let env : Nat → Int := fun i =>
    match i with
    | 0 => A | 1 => B | 2 => C | 3 => D | 4 => E | 5 => F
    | 6 => xi | 7 => yi | 8 => xj | _ => yj
  let vA := PExpr.var 0; let vB := PExpr.var 1; let vC := PExpr.var 2
  let vD := PExpr.var 3; let vE := PExpr.var 4; let vF := PExpr.var 5
  let vxi := PExpr.var 6; let vyi := PExpr.var 7
  let vxj := PExpr.var 8; let vyj := PExpr.var 9
  let lhs : PExpr :=
    (vxi - vxj) * ((2 * vA * vxi + vB * vyi + vD) - -(2 * vA * vxj + vB * vyj + vD))
    + (vyi - vyj) * ((vB * vxi + 2 * vC * vyi + vE) - -(vB * vxj + 2 * vC * vyj + vE))
  let qi : PExpr := vA * vxi * vxi + vB * vxi * vyi + vC * vyi * vyi + vD * vxi + vE * vyi + vF
  let qj : PExpr := vA * vxj * vxj + vB * vxj * vyj + vC * vyj * vyj + vD * vxj + vE * vyj + vF
  let rhs : PExpr := 2 * (qi - qj)
  exact evalExpr_eq_of_normExpr_eq env lhs rhs rfl

/-- Universal K_{3,3} infinitesimal flexibility on ANY conic `Q = 0`:
    every single one of the 9 bipartite bars has exact zero first-order length change. -/
theorem k33_on_any_conic_infinitesimal_flex
    (A B C D E F : Int) (pts : Fin 6 → Pt2)
    (hconic : ∀ k : Fin 6, conicEval A B C D E F (pts k) = 0) :
    ∀ (i : Fin 3) (j : Fin 3),
      let pi := pts ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 6)⟩
      let pj := pts ⟨j.val + 3, Nat.add_lt_add_right j.isLt 3⟩
      let vi := conicGrad A B C D E pi
      let vj := (-(conicGrad A B C D E pj).1, -(conicGrad A B C D E pj).2)
      barDiff pi pj vi vj = 0 := by
  intro i j
  have hid := bolker_roth_conic_flex_identity A B C D E F
    (pts ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 6)⟩)
    (pts ⟨j.val + 3, Nat.add_lt_add_right j.isLt 3⟩)
  rw [hconic ⟨i.val, Nat.lt_trans i.isLt (by decide : 3 < 6)⟩,
      hconic ⟨j.val + 3, Nat.add_lt_add_right j.isLt 3⟩] at hid
  exact hid

/-- 6x6 White-Whiteley conic pure-condition matrix `M_conic(p)[k] = [x_k^2, x_k y_k, y_k^2, x_k, y_k, 1]`. -/
def conicMatrix (pts : Fin 6 → Pt2) : Fin 6 → Fin 6 → Int :=
  fun r c =>
    let p := pts r
    match c.val with
    | 0 => p.1 * p.1
    | 1 => p.1 * p.2
    | 2 => p.2 * p.2
    | 3 => p.1
    | 4 => p.2
    | _ => 1

/-- UNIVERSAL WHITE-WHITELEY 6x6 CONIC DETERMINANT VANISHING THEOREM:
    For ANY 6 planar points `pts : Fin 6 → Z^2` lying on ANY non-trivial conic
    `Q(x, y) = A x^2 + B x y + C y^2 + D x + E y + F = 0`, we have
    `det 6 (conicMatrix pts) = 0` identically! -/
theorem conic_det6_vanishes_on_any_conic
    (A B C D E F : Int) (pts : Fin 6 → Pt2)
    (hnontriv : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0 ∨ F ≠ 0)
    (hconic : ∀ k : Fin 6, conicEval A B C D E F (pts k) = 0) :
    det 6 (conicMatrix pts) = 0 := by
  let q : Fin 6 → Int := fun c =>
    match c.val with
    | 0 => A
    | 1 => B
    | 2 => C
    | 3 => D
    | 4 => E
    | _ => F
  have hnull : ∀ i : Fin 6, matVec (conicMatrix pts) q i = 0 := by
    intro i
    have hi := hconic i
    unfold conicEval at hi
    unfold matVec
    rw [finSum_six]
    simp only [conicMatrix, q, Int.one_mul]
    have hrew :
        (pts i).1 * (pts i).1 * A + ((pts i).1 * (pts i).2 * B + ((pts i).2 * (pts i).2 * C
          + ((pts i).1 * D + ((pts i).2 * E + F)))) =
        A * (pts i).1 * (pts i).1 + B * (pts i).1 * (pts i).2 + C * (pts i).2 * (pts i).2
          + D * (pts i).1 + E * (pts i).2 + F := by
      simp only [Int.add_assoc, Int.mul_comm, Int.mul_left_comm]
    exact hrew.trans hi
  rcases hnontriv with hA | hB | hC | hD | hE | hF
  · let k0 : Fin 6 := ⟨0, by decide⟩
    exact det_eq_zero_of_col_nullvec (conicMatrix pts) q k0 hA hnull
  · let k1 : Fin 6 := ⟨1, by decide⟩
    exact det_eq_zero_of_col_nullvec (conicMatrix pts) q k1 hB hnull
  · let k2 : Fin 6 := ⟨2, by decide⟩
    exact det_eq_zero_of_col_nullvec (conicMatrix pts) q k2 hC hnull
  · let k3 : Fin 6 := ⟨3, by decide⟩
    exact det_eq_zero_of_col_nullvec (conicMatrix pts) q k3 hD hnull
  · let k4 : Fin 6 := ⟨4, by decide⟩
    exact det_eq_zero_of_col_nullvec (conicMatrix pts) q k4 hE hnull
  · let k5 : Fin 6 := ⟨5, by decide⟩
    exact det_eq_zero_of_col_nullvec (conicMatrix pts) q k5 hF hnull

/-- Explicit symbolic conic family 1: ANY 6 points on ANY parabola `y = a x^2 + b x + c`
    have `det 6 (conicMatrix pts) = 0`. -/
theorem conic_det6_vanishes_on_any_parabola
    (a b c : Int) (xs : Fin 6 → Int) :
    det 6 (conicMatrix (fun k => (xs k, a * xs k * xs k + b * xs k + c))) = 0 := by
  apply conic_det6_vanishes_on_any_conic a 0 0 b (-1) c
  · right; right; right; right; left; decide
  · intro k
    unfold conicEval
    let env : Nat → Int := fun i =>
      match i with | 0 => a | 1 => b | 2 => c | _ => xs k
    let va := PExpr.var 0; let vb := PExpr.var 1; let vc := PExpr.var 2; let vx := PExpr.var 3
    let vy := va * vx * vx + vb * vx + vc
    let lhs : PExpr :=
      va * vx * vx + 0 * vx * vy + 0 * vy * vy + vb * vx + (-1) * vy + vc
    exact evalExpr_eq_of_normExpr_eq env lhs 0 rfl

/-- Explicit symbolic conic family 2: ANY 6 points on ANY circle `x^2 + y^2 = r^2`
    have `det 6 (conicMatrix pts) = 0`. -/
theorem conic_det6_vanishes_on_any_circle
    (r : Int) (pts : Fin 6 → Pt2)
    (hcirc : ∀ k : Fin 6, (pts k).1 * (pts k).1 + (pts k).2 * (pts k).2 = r * r) :
    det 6 (conicMatrix pts) = 0 := by
  apply conic_det6_vanishes_on_any_conic 1 0 1 0 0 (-(r * r))
  · left; decide
  · intro k
    unfold conicEval
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero]
    rw [hcirc k, Int.add_right_neg]

/-- Explicit symbolic conic family 3: ANY 6 points on ANY hyperbola `x * y = K`
    have `det 6 (conicMatrix pts) = 0`. -/
theorem conic_det6_vanishes_on_any_hyperbola
    (K : Int) (pts : Fin 6 → Pt2)
    (hhyp : ∀ k : Fin 6, (pts k).1 * (pts k).2 = K) :
    det 6 (conicMatrix pts) = 0 := by
  apply conic_det6_vanishes_on_any_conic 0 1 0 0 0 (-K)
  · right; left; decide
  · intro k
    unfold conicEval
    simp only [Int.one_mul, Int.zero_mul, Int.zero_add, Int.add_zero]
    rw [hhyp k, Int.add_right_neg]

/-- Infinitesimal 2D Euclidean rigid motion `(u, w) = (tx - θ*y, ty + θ*x)`. -/
def isRigidMotion2D (pts vel : Fin 6 → Pt2) : Prop :=
  ∃ tx ty theta : Int, ∀ k : Fin 6,
    (vel k).1 = tx - theta * (pts k).2 ∧ (vel k).2 = ty + theta * (pts k).1

/-- Exact non-triviality certificate: on the parabola `y = x^2` with vertices
    `(-2,4), (0,0), (2,4)` vs `(-1,1), (1,1), (3,9)`, the Bolker-Roth conic flex is
    NOT an infinitesimal rigid Euclidean motion (genuine internal mechanism!). -/
theorem bolker_roth_parabola_flex_nontrivial :
    let pts : Fin 6 → Pt2 := fun k =>
      match k.val with
      | 0 => (-2, 4) | 1 => (0, 0) | 2 => (2, 4)
      | 3 => (-1, 1) | 4 => (1, 1) | _ => (3, 9)
    let vel : Fin 6 → Pt2 := fun k =>
      let g := conicGrad 1 0 0 0 (-1) (pts k)
      if k.val < 3 then g else (-g.1, -g.2)
    ¬ isRigidMotion2D pts vel := by
  intro pts vel ⟨tx, ty, theta, h⟩
  have h3 := (h ⟨3, by decide⟩).1
  have h4 := (h ⟨4, by decide⟩).1
  change (2 : Int) = tx - theta * 1 at h3
  change (-2 : Int) = tx - theta * 1 at h4
  have hbad : (2 : Int) = -2 := h3.trans h4.symm
  exact absurd hbad (by decide)

/-- Exact 9x9 pinned K_{3,3} rigidity matrix (pinning `v0x, v0y, v1y`). -/
def k33PinnedMatrix (pts : Fin 6 → Pt2) : Fin 9 → Fin 9 → Int :=
  fun r c =>
    let pair : Fin 6 × Fin 6 :=
      match r.val with
      | 0 => (⟨0, by decide⟩, ⟨3, by decide⟩)
      | 1 => (⟨0, by decide⟩, ⟨4, by decide⟩)
      | 2 => (⟨0, by decide⟩, ⟨5, by decide⟩)
      | 3 => (⟨1, by decide⟩, ⟨3, by decide⟩)
      | 4 => (⟨1, by decide⟩, ⟨4, by decide⟩)
      | 5 => (⟨1, by decide⟩, ⟨5, by decide⟩)
      | 6 => (⟨2, by decide⟩, ⟨3, by decide⟩)
      | 7 => (⟨2, by decide⟩, ⟨4, by decide⟩)
      | _ => (⟨2, by decide⟩, ⟨5, by decide⟩)
    let pi := pts pair.1
    let pj := pts pair.2
    let i : Nat := pair.1.val
    let j : Nat := pair.2.val
    let dx := pi.1 - pj.1
    let dy := pi.2 - pj.2
    let colIdx : Nat :=
      match c.val with
      | 0 => 2
      | 1 => 4 | 2 => 5
      | 3 => 6 | 4 => 7
      | 5 => 8 | 6 => 9
      | 7 => 10 | _ => 11
    if colIdx = 2 * i then dx
    else if colIdx = 2 * i + 1 then dy
    else if colIdx = 2 * j then -dx
    else if colIdx = 2 * j + 1 then -dy
    else 0

/-- Concrete off-conic K_{3,3} realization `[(0,0),(1,0),(0,1),(1,1),(2,1),(1,3)]`. -/
def k33OffConicPts : Fin 6 → Pt2 := fun k =>
  match k.val with
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1)
  | 3 => (1, 1) | 4 => (2, 1) | _ => (1, 3)

/-- Exact integer adjugate of `k33PinnedMatrix k33OffConicPts` (`B * R = -12 * I_9`). -/
def k33OffConicAdj : Fin 9 → Fin 9 → Int := fun r c =>
  match r.val, c.val with
  | 0, 0 => 12  | 0, 1 => -12 | 0, 3 => -12 | 0, 4 => 12 | 0, 6 => -12 | 0, 7 => 6
  | 1, 0 => -12 | 1, 3 => 12  | 1, 6 => 12
  | 2, 0 => 6   | 2, 2 => -6  | 2, 3 => -6  | 2, 5 => 2  | 2, 6 => -6  | 2, 8 => 6
  | 3, 0 => -12 | 3, 3 => 12
  | 4, 3 => -12
  | 5, 0 => -12 | 5, 3 => 12  | 5, 6 => 12  | 5, 7 => -6
  | 6, 0 => 24  | 6, 1 => -12 | 6, 3 => -24 | 6, 6 => -24 | 6, 7 => 12
  | 7, 2 => -12 | 7, 5 => 12
  | 8, 5 => -4
  | _, _ => 0

/-- Exact off-conic K_{3,3} White-Whiteley pure-condition check:
    `det 6 (conicMatrix k33OffConicPts) = 12 ≠ 0` and
    `-(x_1 - x_0) * det 6 (conicMatrix k33OffConicPts) = -12`. -/
theorem k33_off_conic_det6_nonzero :
    det 6 (conicMatrix k33OffConicPts) = 12 := by
  decide

theorem k33_off_conic_white_whiteley_factor :
    -((k33OffConicPts ⟨1, by decide⟩).1 - (k33OffConicPts ⟨0, by decide⟩).1)
      * det 6 (conicMatrix k33OffConicPts) = -12 := by
  decide

theorem k33_off_conic_adjugate_identity :
    ∀ i j : Fin 9, matMul k33OffConicAdj (k33PinnedMatrix k33OffConicPts) i j =
      if i = j then (-12 : Int) else 0 := by
  decide

theorem k33_off_conic_infinitesimally_rigid :
    ∀ v : Fin 9 → Int,
      (∀ i, matVec (k33PinnedMatrix k33OffConicPts) v i = 0) → (∀ j, v j = 0) :=
  kernel_trivial_of_adjugate
    (k33PinnedMatrix k33OffConicPts) k33OffConicAdj (-12) (by decide)
    k33_off_conic_adjugate_identity

end WilkinsonRigidityGuard
