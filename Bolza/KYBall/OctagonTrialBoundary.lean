/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTrialColumns
import Bolza.KYBall.OctagonTrialFold

/-! Closed-face values and the odd first derivative agreement in the
vertex-axis trial chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonTrialBoundary

open Filter Topology
open OctagonTrialColumns (upsilon swapZX swapXY swapDenominator
  swapDenominator_pos swapXY_defect trialZ column trialZ_eq_polynomial column_contDiffAt)
open OctagonTrialCoordinates (inradiusSq inradiusSq_pos sideCoordinates octant_vertices_on_side)
open KleinOctagonSquare (chi)
open OctagonTrialFold (BoundaryValues closedChamber)
open ThinPartCoordinateChambers (V radiusSq)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open scoped BigOperators ContDiff

local notation "Plane" => ThinPartFermi.Plane

private theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))

private theorem chi_relation : chi ^ 2 + 2 * chi = 1 := by
  unfold chi
  nlinarith only [sqrt2_sq]

private theorem sqrt2_mul_chi : Real.sqrt 2 * chi = 1 - chi := by
  unfold chi
  nlinarith only [sqrt2_sq]

private theorem upsilon_eq : upsilon = Real.sqrt 2 * Real.sqrt chi := by
  unfold upsilon
  rw [show 1 - chi ^ 2 = 2 * chi by linarith only [chi_relation],
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

theorem swapZX_at_boundary (y : ℝ) : swapZX (Real.sqrt chi, y) = (Real.sqrt chi, y) := by
  have hs := Real.sq_sqrt chi_pos.le
  have hprod : upsilon * Real.sqrt chi = 1 - chi := by
    rw [upsilon_eq, mul_assoc, ← pow_two, hs, sqrt2_mul_chi]
  have hL : swapDenominator (Real.sqrt chi, y) = chi := by
    change 1 - upsilon * Real.sqrt chi = chi
    rw [hprod]
    ring
  have hnum : upsilon - Real.sqrt chi = chi * Real.sqrt chi := by
    rw [upsilon_eq]
    unfold chi
    ring
  unfold swapZX
  rw [hL, hnum]
  apply Prod.ext <;> dsimp only <;> field_simp [chi_pos.ne']

theorem swapXY_at_boundary (x : ℝ) : swapXY (x, chi * x) = (x, chi * x) := by
  apply Prod.ext
  · change (x + chi * x) / Real.sqrt 2 = x
    apply (div_eq_iff sqrt2_pos.ne').mpr
    unfold chi
    ring
  · change (x - chi * x) / Real.sqrt 2 = chi * x
    apply (div_eq_iff sqrt2_pos.ne').mpr
    rw [mul_comm (chi * x), ← mul_assoc, sqrt2_mul_chi]
    ring

private theorem sine_eq_chi_cos : Real.sin (Real.pi / 8) = chi * Real.cos (Real.pi / 8) := by
  let c := Real.cos (Real.pi / 8)
  let s := Real.sin (Real.pi / 8)
  have h := Real.cos_sub (Real.pi / 4) (Real.pi / 8)
  rw [show Real.pi / 4 - Real.pi / 8 = Real.pi / 8 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  change c = Real.sqrt 2 / 2 * c + Real.sqrt 2 / 2 * s at h
  change s = (Real.sqrt 2 - 1) * c
  linear_combination -(Real.sqrt 2) * h - (c + s) / 2 * sqrt2_sq

/-- The Y-column recentering sends the zero-coordinate face to the
right-octagon Dirichlet line in its side-normal chart. -/
theorem y_side_normal_eq_one (x : ℝ) (h : 0 < d ((x, 0) : Plane)) :
    let p := swapZX (swapXY (x, 0))
    (sideCoordinates p.1 p.2).1 = 1 := by
  let L := swapDenominator (swapXY (x, 0))
  let c := Real.cos (Real.pi / 8)
  let s := Real.sin (Real.pi / 8)
  let r := Real.sqrt inradiusSq
  have hr : 0 < r := Real.sqrt_pos.mpr inradiusSq_pos
  have hL : 0 < L := swapDenominator_pos (by rwa [swapXY_defect])
  have hL' : L = 1 - upsilon * (x / Real.sqrt 2) := by
    simp [L, swapDenominator, swapXY]
  have hcυ : c * upsilon = r := by
    have he := octant_vertices_on_side.1
    change (c * upsilon + s * 0) / r = 1 at he
    have hmul := (div_eq_iff hr.ne').mp he
    simpa only [mul_zero, add_zero, one_mul] using hmul
  have huSq : upsilon ^ 2 = 1 - chi ^ 2 := by
    unfold upsilon
    apply Real.sq_sqrt
    rw [show 1 - chi ^ 2 = 2 * chi by linarith only [chi_relation]]
    exact mul_nonneg (by norm_num) chi_pos.le
  have hcoeff : c - s * chi = r * upsilon := by
    change c - Real.sin (Real.pi / 8) * chi = r * upsilon
    rw [sine_eq_chi_cos, ← hcυ]
    change c - chi * c * chi = c * upsilon * upsilon
    rw [mul_assoc c, ← pow_two, huSq]
    ring
  have hfirst : (swapZX (swapXY (x, 0))).1 = (upsilon - x / Real.sqrt 2) / L := by
    simp [swapZX, swapXY, L, swapDenominator]
  have hsecond : (swapZX (swapXY (x, 0))).2 = (chi * (x / Real.sqrt 2)) / L := by
    simp [swapZX, swapXY, L, swapDenominator]
  change (sideCoordinates (swapZX (swapXY (x, 0))).1 (swapZX (swapXY (x, 0))).2).1 = 1
  rw [hfirst, hsecond]
  change (c * ((upsilon - x / Real.sqrt 2) / L) +
    s * (chi * (x / Real.sqrt 2) / L)) / r = 1
  apply (div_eq_iff hr.ne').mpr
  calc
    _ = (c * upsilon - (c - s * chi) * (x / Real.sqrt 2)) / L := by ring
    _ = r := by
      rw [hcυ, hcoeff]
      apply (div_eq_iff hL.ne').mpr
      rw [hL']
      ring
    _ = 1 * r := (one_mul r).symm

theorem column_Y_on_zero (x : ℝ) (h : 0 < d ((x, 0) : Plane)) :
    column (x, 0) 1 = 0 := by
  let p := swapZX (swapXY (x, 0))
  change trialZ p = 0
  have hx : (sideCoordinates p.1 p.2).1 = 1 := y_side_normal_eq_one x h
  unfold trialZ
  apply OctagonResidualTrial.value_eq_zero_on_side
  left
  simp only [hx, one_pow]

def axisReflection (p : Plane) : Plane := (p.1, -p.2)

private theorem trialZ_axisReflection (p : Plane) : trialZ (axisReflection p) = trialZ p := by
  rw [trialZ_eq_polynomial, trialZ_eq_polynomial]
  simp only [axisReflection, neg_sq, show (-p.2) ^ 4 = p.2 ^ 4 by ring]

theorem column_XZ_axisReflection (p : Plane) :
    column (axisReflection p) 0 = column p 0 ∧ column (axisReflection p) 2 = column p 2 := by
  have hcomm : swapZX (axisReflection p) = axisReflection (swapZX p) := by
    apply Prod.ext
    · rfl
    · change chi * -p.2 / swapDenominator p = -(chi * p.2 / swapDenominator p)
      rw [mul_neg, neg_div]
  constructor
  · change trialZ (swapZX (axisReflection p)) = trialZ (swapZX p)
    rw [hcomm, trialZ_axisReflection]
  · exact trialZ_axisReflection p

/-- Odd reflection preserves the first derivative of the Y column on its
zero face, including the two endpoints of the face in the chamber. -/
theorem column_Y_odd_reflected_jet (x : ℝ) (hd : 0 < d ((x, 0) : Plane)) :
    HasFDerivAt (fun p : Plane => -column (axisReflection p) 1)
      (fderiv ℝ (fun p : Plane => column p 1) (x, 0)) (x, 0) := by
  let f : Plane → ℝ := fun p => column p 1
  let D := fderiv ℝ f (x, 0)
  have hF : HasFDerivAt f D (x, 0) :=
    ((column_contDiffAt hd 1).differentiableAt (by norm_num)).hasFDerivAt
  let line : ℝ → Plane := fun t => (t, 0)
  have hline : HasDerivAt line ((1, 0) : Plane) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
  have hOpen : IsOpen {t : ℝ | 0 < d (line t)} := by
    apply isOpen_lt continuous_const
    unfold d line
    fun_prop
  have hNear : (f ∘ line) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hOpen.mem_nhds hd] with t ht
    exact column_Y_on_zero t ht
  have htan : D (1, 0) = 0 := by
    have he := (hF.comp_hasDerivAt x hline).deriv
    rw [hNear.deriv_eq, deriv_const] at he
    exact he.symm
  let L : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasFDerivAt axisReflection L (x, 0) := L.hasFDerivAt
  have hReflect : HasFDerivAt f D (axisReflection (x, 0)) := by
    simpa only [axisReflection, neg_zero] using hF
  have he (p : Plane) : D p = p.2 * D (0, 1) := by
    have hp : p = p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane) := by
      apply Prod.ext <;> simp [smul_eq_mul]
    calc
      D p = D (p.1 • (1, 0) + p.2 • (0, 1)) := congrArg D hp
      _ = _ := by rw [map_add, map_smul, map_smul, htan]; simp [smul_eq_mul]
  have hLinear : -(D.comp L) = D := by
    apply ContinuousLinearMap.ext
    intro p
    change -(D (L p)) = D p
    rw [he (L p), he p]
    change -(-p.2 * D (0, 1)) = p.2 * D (0, 1)
    ring
  have h := (hReflect.comp (x, 0) hL).neg
  change HasFDerivAt (fun p => -f (axisReflection p)) (-(D.comp L)) (x, 0) at h
  rw [hLinear] at h
  exact h

/-- Lift the three Klein face agreements into the boundary data needed
for reflection of the seed, in native Z,X,Y index order. -/
theorem boundaryValues_of_chart (chart : V → Plane)
    (hd : ∀ x ∈ closedChamber, radiusSq x = 1 → 0 < d (chart x))
    (hZX : ∀ x ∈ closedChamber, radiusSq x = 1 → x 0 = x 1 →
      (chart x).1 = Real.sqrt chi)
    (hXY : ∀ x ∈ closedChamber, radiusSq x = 1 → x 1 = x 2 →
      (chart x).2 = chi * (chart x).1)
    (hY : ∀ x ∈ closedChamber, radiusSq x = 1 → x 2 = 0 → (chart x).2 = 0) :
    BoundaryValues (fun x i => column (chart x) (i + 2)) := by
  have hzx (x : V) (hx : x ∈ closedChamber) (hunit : radiusSq x = 1)
      (he : x 0 = x 1) : column (chart x) 2 = column (chart x) 0 := by
    have hp : chart x = (Real.sqrt chi, (chart x).2) := Prod.ext (hZX x hx hunit he) rfl
    rw [hp]
    change trialZ _ = trialZ (swapZX _)
    rw [swapZX_at_boundary]
  have hxy (x : V) (hx : x ∈ closedChamber) (hunit : radiusSq x = 1)
      (he : x 1 = x 2) : column (chart x) 0 = column (chart x) 1 := by
    have hp : chart x = ((chart x).1, chi * (chart x).1) := Prod.ext rfl (hXY x hx hunit he)
    rw [hp]
    change trialZ (swapZX _) = trialZ (swapZX (swapXY _))
    rw [swapXY_at_boundary]
  have hy0 (x : V) (hx : x ∈ closedChamber) (hunit : radiusSq x = 1)
      (he : x 2 = 0) : column (chart x) 1 = 0 := by
    have hp : chart x = ((chart x).1, 0) := Prod.ext rfl (hY x hx hunit he)
    have hd' := hd x hx hunit
    rw [hp] at hd' ⊢
    exact column_Y_on_zero _ hd'
  have h01 (x : V) (hx : x ∈ closedChamber) : x 1 ≤ x 0 := hx.2 (by decide)
  have h12 (x : V) (hx : x ∈ closedChamber) : x 2 ≤ x 1 := hx.2 (by decide)
  constructor
  · intro x hx hu i hi
    fin_cases i
    · change x (0 : Fin 3) = 0 at hi
      have he1 : x 1 = 0 := le_antisymm ((h01 x hx).trans_eq hi) (hx.1 1)
      have he2 : x 2 = 0 := le_antisymm ((h12 x hx).trans_eq he1) (hx.1 2)
      simp [radiusSq, Fin.sum_univ_three, hi, he1, he2] at hu
    · have he2 : x 2 = 0 := le_antisymm ((h12 x hx).trans_eq hi) (hx.1 2)
      change column (chart x) 0 = 0
      rw [hxy x hx hu (hi.trans he2.symm), hy0 x hx hu he2]
    · exact hy0 x hx hu hi
  · intro x hx hu i j he
    have h02 (h : x 0 = x 2) : column (chart x) 2 = column (chart x) 1 := by
      have e01 : x 0 = x 1 := le_antisymm (h.trans_le (h12 x hx)) (h01 x hx)
      exact (hzx x hx hu e01).trans (hxy x hx hu (e01.symm.trans h))
    fin_cases i <;> fin_cases j
    · rfl
    · exact hzx x hx hu he
    · exact h02 he
    · exact (hzx x hx hu he.symm).symm
    · rfl
    · exact hxy x hx hu he
    · exact (h02 he.symm).symm
    · exact (hxy x hx hu he.symm).symm
    · rfl

end Bolza.KYBall.OctagonTrialBoundary

#print axioms Bolza.KYBall.OctagonTrialBoundary.swapZX_at_boundary
#print axioms Bolza.KYBall.OctagonTrialBoundary.swapXY_at_boundary
#print axioms Bolza.KYBall.OctagonTrialBoundary.column_Y_on_zero
#print axioms Bolza.KYBall.OctagonTrialBoundary.column_XZ_axisReflection
#print axioms Bolza.KYBall.OctagonTrialBoundary.column_Y_odd_reflected_jet
#print axioms Bolza.KYBall.OctagonTrialBoundary.boundaryValues_of_chart
