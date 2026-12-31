/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonResidualTrial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Local regularity of the octagon residual trial and vanishing normal
derivatives on its side-normal coordinate axes. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonResidualTrialRegularity

open OctagonResidualTrial

/-- The trial is twice continuously differentiable at every point
with positive Klein defect. -/
theorem value_contDiffAt (p : ℝ × ℝ) (hp : 0 < 1 - radiusSq p.1 p.2 / Real.sqrt 2) :
    ContDiffAt ℝ 2 (fun x : ℝ × ℝ => value x.1 x.2) p := by
  have hs : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => radiusSq x.1 x.2) p := by
    unfold radiusSq
    fun_prop
  have hw : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => omega x.1 x.2) p := by
    unfold omega
    fun_prop
  have hd : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => 1 - radiusSq x.1 x.2 / Real.sqrt 2) p :=
    contDiffAt_const.sub (hs.div_const _)
  unfold value
  dsimp only
  apply (hd.rpow_const_of_ne hp.ne').mul
  unfold polynomial
  have hb : ContDiffAt ℝ 2
      (fun x : ℝ × ℝ => sideFactor (radiusSq x.1 x.2) (omega x.1 x.2) / 4000000000) p := by
    unfold sideFactor
    fun_prop
  apply hb.mul
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_const.mul ((hs.sub contDiffAt_const).pow i)).mul (hw.pow j)

private theorem hasDerivAt_zero_of_even {f : ℝ → ℝ} (hEven : ∀ x, f (-x) = f x)
    (hDiff : DifferentiableAt ℝ f 0) : HasDerivAt f 0 0 := by
  have h := hDiff.hasDerivAt
  have hNeg : HasDerivAt f (-(deriv f 0)) 0 := by
    have hcomp := h.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).neg) (by simp)
    change HasDerivAt (fun x => f (-x)) (deriv f 0 * (-1)) 0 at hcomp
    simpa only [hEven, mul_neg, mul_one] using hcomp
  have hd : deriv f 0 = 0 := by linarith [h.unique hNeg]
  simpa only [hd] using h

/-- The Euclidean derivative normal to the coordinate axis `u = 0` vanishes.
These side-normal axes differ from the octant Neumann rays by `π/8`. -/
theorem value_normal_deriv_x (v : ℝ) (h : 0 < 1 - radiusSq 0 v / Real.sqrt 2) :
    HasDerivAt (fun u => value u v) 0 0 := by
  have hline : ContDiffAt ℝ 2 (fun u : ℝ => (u, v)) 0 := by fun_prop
  apply hasDerivAt_zero_of_even (fun u => (value_reflections u v).1)
  exact ((value_contDiffAt (0, v) h).comp 0 hline).differentiableAt (by norm_num)

/-- The Euclidean derivative normal to the coordinate axis `v = 0` vanishes. -/
theorem value_normal_deriv_y (u : ℝ) (h : 0 < 1 - radiusSq u 0 / Real.sqrt 2) :
    HasDerivAt (fun v => value u v) 0 0 := by
  have hline : ContDiffAt ℝ 2 (fun v : ℝ => (u, v)) 0 := by fun_prop
  apply hasDerivAt_zero_of_even (fun v => (value_reflections u v).2.1)
  exact ((value_contDiffAt (u, 0) h).comp 0 hline).differentiableAt (by norm_num)

end Bolza.KYBall.OctagonResidualTrialRegularity

#print axioms Bolza.KYBall.OctagonResidualTrialRegularity.value_contDiffAt
#print axioms Bolza.KYBall.OctagonResidualTrialRegularity.value_normal_deriv_x
#print axioms Bolza.KYBall.OctagonResidualTrialRegularity.value_normal_deriv_y
