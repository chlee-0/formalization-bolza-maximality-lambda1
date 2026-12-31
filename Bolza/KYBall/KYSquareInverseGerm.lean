/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYSchwarzianOddGerm
import Bolza.KYBall.KYInverseSchwarzRows

/-! The squared KY inverse is regular at the marked center. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYSquareInverseGerm

open KYInverseSchwarzRows
open ThinPartVertexEulerIntegral (euler_zero euler_analytic_halfplane)

private def quotient (z : ℂ) : ℂ := upperEuler (z ^ 4) / lowerEuler (z ^ 4)

private theorem lower_zero : lowerEuler 0 = 1 :=
  euler_zero (1 / 8) (1 / 4) (7 / 8) (by norm_num) (by norm_num)

private theorem upper_zero : upperEuler 0 = 1 :=
  euler_zero (1 / 4) (3 / 8) (9 / 8) (by norm_num) (by norm_num)

private theorem quotient_analytic : AnalyticAt ℂ quotient 0 := by
  have hLower : AnalyticAt ℂ lowerEuler 0 :=
    euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8)
      (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num)
  have hUpper : AnalyticAt ℂ upperEuler 0 :=
    euler_analytic_halfplane (1 / 4) (3 / 8) (9 / 8)
      (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num)
  have hp : AnalyticAt ℂ (fun z : ℂ => z ^ (4 : ℕ)) 0 := analyticAt_id.pow _
  have hAt : AnalyticAt ℂ (fun z : ℂ => upperEuler z / lowerEuler z) ((0 : ℂ) ^ 4) := by
    rw [zero_pow (by decide : (4 : ℕ) ≠ 0)]
    exact hUpper.div hLower (by rw [lower_zero]; exact one_ne_zero)
  exact hAt.comp (f := fun z : ℂ => z ^ (4 : ℕ)) (x := (0 : ℂ)) hp

theorem analytic_at_center (C : ℝ) : AnalyticAt ℂ (squareInverse C) 0 := by
  have hc : AnalyticAt ℂ (fun _ : ℂ => (C : ℂ)⁻¹) 0 := analyticAt_const
  have hLinear : AnalyticAt ℂ (fun z : ℂ => z / (C : ℂ)) 0 := by
    simpa only [div_eq_mul_inv, Pi.mul_def, id_eq] using (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0).mul hc
  exact hLinear.mul (quotient_analytic.pow 2)

theorem hasDerivAt_center (C : ℝ) : HasDerivAt (squareInverse C) (C : ℂ)⁻¹ 0 := by
  have hQuotient : quotient 0 = 1 := by
    simp [quotient, lower_zero, upper_zero]
  have hLinear : HasDerivAt (fun z : ℂ => z / (C : ℂ)) (C : ℂ)⁻¹ 0 := by
    simpa only [id_eq, div_eq_mul_inv, one_mul] using
      (hasDerivAt_id (0 : ℂ)).mul_const ((C : ℂ)⁻¹)
  have hDerivative := hLinear.mul (quotient_analytic.pow 2).differentiableAt.hasDerivAt
  convert hDerivative using 1 <;> first | rfl | simp [hQuotient]


/-- The odd Frobenius germ in the ramified center coordinate. -/
def ramifiedInverse (u : ℂ) : ℂ := u * quotient (u ^ 2)

private theorem ramifiedQuotient_analytic :
    AnalyticAt ℂ (fun u : ℂ => quotient (u ^ 2)) 0 := by
  have hPow : AnalyticAt ℂ (fun u : ℂ => u ^ (2 : ℕ)) 0 := analyticAt_id.pow 2
  have hAt : AnalyticAt ℂ quotient ((0 : ℂ) ^ 2) := by simpa using quotient_analytic
  exact hAt.comp (f := fun u : ℂ => u ^ (2 : ℕ)) (x := (0 : ℂ)) hPow

private theorem ramified_analytic : AnalyticAt ℂ ramifiedInverse 0 :=
  (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0).mul ramifiedQuotient_analytic

private theorem ramified_derivative : deriv ramifiedInverse 0 = 1 := by
  have hProduct := (hasDerivAt_id (0 : ℂ)).mul ramifiedQuotient_analytic.differentiableAt.hasDerivAt
  have hQuotient : quotient 0 = 1 := by simp [quotient, lower_zero, upper_zero]
  have hEq : ((id : ℂ → ℂ) * fun u : ℂ => quotient (u ^ 2)) = ramifiedInverse := rfl
  rw [hEq] at hProduct
  simpa [hQuotient] using hProduct.deriv

open Filter Topology in
/-- Matching the Schwarzian near the center and the squared slope
identifies the squared marked inverse on the ramified chart. -/
theorem square_eq_of_ramified_schwarzian {f : ℂ → ℂ} {C : ℝ}
    (hf : AnalyticAt ℂ f 0) (hf₁ : deriv f 0 ≠ 0)
    (hfOdd : (fun u => f (-u)) =ᶠ[𝓝 (0 : ℂ)] fun u => -f u)
    (hSchwarz : ∃ᶠ u in 𝓝[≠] (0 : ℂ),
      KYRatioSchwarzian.schwarzian f u = KYRatioSchwarzian.schwarzian ramifiedInverse u)
    (hScale : deriv f 0 ^ 2 = (C : ℂ)⁻¹) :
    (fun u => f u ^ 2) =ᶠ[𝓝 (0 : ℂ)] fun u => squareInverse C (u ^ 2) := by
  have hOdd : (fun u => ramifiedInverse (-u)) =ᶠ[𝓝 (0 : ℂ)] fun u => -ramifiedInverse u :=
    Filter.Eventually.of_forall (fun u => by simp [ramifiedInverse])
  have hEqual := KYSchwarzianOddGerm.eq_slope_mul_of_frequently hf ramified_analytic hf₁
    (by rw [ramified_derivative]; exact one_ne_zero) hfOdd hOdd hSchwarz
  filter_upwards [hEqual] with u hu
  simp only [ramified_derivative, div_one] at hu
  rw [hu, ramifiedInverse, mul_pow, hScale, mul_pow]
  unfold squareInverse quotient
  rw [div_eq_mul_inv]
  ring

end Bolza.KYBall.KYSquareInverseGerm

#print axioms Bolza.KYBall.KYSquareInverseGerm.analytic_at_center
#print axioms Bolza.KYBall.KYSquareInverseGerm.hasDerivAt_center
#print axioms Bolza.KYBall.KYSquareInverseGerm.square_eq_of_ramified_schwarzian
