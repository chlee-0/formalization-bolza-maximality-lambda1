/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ThetaChart.MarkingAE
import Bolza.PaperSkeleton.ThetaChart.PositiveBall

/-! The measurable Beltrami coefficient of a positive comparison lift. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ThetaChart.PositiveLiftAE

open MeasureTheory Model
open PositiveBall (PositiveLift beltrami_le localBound_of_lift)
open ThetaFamily.Dumbbell.DistortionMetric (IntrinsicBilipschitz)
open WPNativeBeltramiDifferential (antiPart linearPart realDet determinant)
open WPNativeQuadraticPullback (upperExpression)
open scoped UpperHalfPlane

/-- The complex-antilinear derivative divided by the complex-linear derivative. -/
def coefficient (U : ℍ ≃ₜ ℍ) (w : ℂ) : ℂ :=
  antiPart (fderiv ℝ (upperExpression U) w) / linearPart (fderiv ℝ (upperExpression U) w)

theorem measurable_coefficient (U : ℍ ≃ₜ ℍ) : Measurable (coefficient U) := by
  have h₁ := measurable_fderiv_apply_const ℝ (upperExpression U) (1 : ℂ)
  have hᵢ : Measurable (fun w => Complex.I * fderiv ℝ (upperExpression U) w Complex.I) :=
    measurable_const.mul (measurable_fderiv_apply_const ℝ (upperExpression U) Complex.I)
  exact ((h₁.add hᵢ).div_const 2).div ((h₁.sub hᵢ).div_const 2)

/-- The positive lift satisfies the Beltrami equation almost everywhere in the
upper half-plane, with a coefficient bound that tends to zero as `k` tends to one. -/
theorem ae_beltrami_of_positiveLift {X Y : Surface} {k : ℝ} (hk : 1 ≤ k)
    {f : X.carrier ≃ₜ Y.carrier}
    (hf : IntrinsicBilipschitz (X := X) (Y := Y) k f)
    {U : ℍ ≃ₜ ℍ} (hU : PositiveLift k f U) :
    ∀ᵐ w ∂(volume : Measure ℂ), 0 < w.im →
      let D := fderiv ℝ (upperExpression U) w
      HasFDerivAt (upperExpression U) D w ∧ 0 < realDet D ∧
        antiPart D = coefficient U w * linearPart D ∧
          ‖coefficient U w‖ ≤ (k ^ 2 - 1) / (k ^ 2 + 1) := by
  have hk₀ : 0 ≤ k := le_trans zero_le_one hk
  have hmask := MarkingAE.ae_differentiableAt_of_localBound hk
    (localBound_of_lift hk₀ hf U.continuous hU.1)
  filter_upwards [hmask] with w hw hIm
  let z : ℍ := ⟨w, hIm⟩
  let D := fderiv ℝ (upperExpression U) w
  have hD : HasFDerivAt (upperExpression U) D (z : ℂ) := (hw hIm).hasFDerivAt
  have hDet := (hU.2 z D hD).1
  have hLinear : linearPart D ≠ 0 := by
    intro hZero
    rw [determinant, hZero, Complex.normSq_zero] at hDet
    linarith [Complex.normSq_nonneg (antiPart D)]
  exact ⟨hD, hDet, (div_mul_cancel₀ _ hLinear).symm, beltrami_le hk hU hD⟩

end Bolza.PaperSkeleton.ThetaChart.PositiveLiftAE

#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveLiftAE.measurable_coefficient
#print axioms Bolza.PaperSkeleton.ThetaChart.PositiveLiftAE.ae_beltrami_of_positiveLift
