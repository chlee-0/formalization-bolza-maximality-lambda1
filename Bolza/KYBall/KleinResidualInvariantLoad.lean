/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualSideLoad
import Bolza.KYBall.KleinResidualInvariantOperators

/-! The two coefficients of the squared-residual certificate in the invariant variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinResidualInvariantLoad

open scoped ContDiff BigOperators
open ThinPartFermi (Plane)
open KleinResidualInvariantJets (radial)
open KleinResidualInvariantOperators
open KleinResidualSideLoad (sideDefect sideLoad)
open KleinResidualSideMass (sidePolynomial)
open OctagonTrialCoordinates (inradiusSq)
open OctagonResidualTrial (polynomial sideFactor)
open KleinTrialLaplacian (euler)

/-- The literal trial polynomial as a function of its two invariant arguments. -/
def trialPolynomial (q : Plane) : ℝ := polynomial q.1 q.2

theorem trialPolynomial_smooth : ContDiff ℝ 2 trialPolynomial := by
  have hK : ContDiff ℝ 2 (fun p : Plane => sideFactor p.1 p.2 / 4000000000) := by
    unfold sideFactor
    fun_prop
  unfold trialPolynomial polynomial
  apply hK.mul
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow i)).mul (contDiff_snd.pow j)

private def eulerPart (q : Plane) : ℝ :=
  invariantEuler (invariantEuler trialPolynomial) q + 4 * invariantEuler trialPolynomial q

/-- Rational part of the shifted-load polynomial in invariant coordinates. -/
def residualA (z : ℝ) (q : Plane) : ℝ :=
  eulerPart q + q.1 * invariantLaplacian trialPolynomial q + (3 - z) * trialPolynomial q

/-- Coefficient of the quadratic-field generator in the shifted-load polynomial. -/
def residualB (q : Plane) : ℝ :=
  -invariantLaplacian trialPolynomial q - q.1 * eulerPart q / 2 -
    (15 / 8) * q.1 * trialPolynomial q

theorem sideLoad_eq (z : ℝ) (p : Plane) :
    sideLoad z p = residualA z (invariants p) + Real.sqrt 2 * residualB (invariants p) := by
  have he : sidePolynomial = trialPolynomial ∘ invariants := rfl
  have hD : sideDefect p = 1 - (invariants p).1 / Real.sqrt 2 := rfl
  have hroot : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hinv : (Real.sqrt (2 : ℝ))⁻¹ = Real.sqrt 2 / 2 := by
    rw [← one_div]
    symm
    apply (eq_div_iff hpos.ne').mpr
    calc
      Real.sqrt (2 : ℝ) / 2 * Real.sqrt 2 = Real.sqrt 2 ^ 2 / 2 := by ring
      _ = 1 := by rw [hroot]; norm_num
  unfold sideLoad
  rw [he, euler_second_invariants trialPolynomial_smooth,
    euler_invariants (trialPolynomial_smooth.differentiable (by norm_num)),
    laplacian_invariants trialPolynomial_smooth, hD, inradiusSq, one_div, inv_inv]
  simp only [Function.comp_apply]
  rw [div_eq_mul_inv, hinv]
  unfold residualA residualB eulerPart
  linear_combination
    ((invariants p).1 * invariantLaplacian trialPolynomial (invariants p) / 2) * hroot

end Bolza.KYBall.KleinResidualInvariantLoad

#print axioms Bolza.KYBall.KleinResidualInvariantLoad.trialPolynomial_smooth
#print axioms Bolza.KYBall.KleinResidualInvariantLoad.sideLoad_eq
