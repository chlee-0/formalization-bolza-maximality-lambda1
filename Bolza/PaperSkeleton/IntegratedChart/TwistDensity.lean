/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.Calibration
import Bolza.PaperSkeleton.IntegratedChart.TwistEnergy
import Bolza.WPNativeBeltramiDifferential

/-! The shear calculation and the native Beltrami equation give the
same distortion density for an orientation-preserving differential. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TwistDensity

open Complex WPNativeBeltramiDifferential

/-- The real matrix of the differential in the frame `(1, I)` has
the distortion density used for the norm of its Beltrami coefficient. -/
theorem matrixDistortion_eq_of_coeff (D : ℂ →L[ℝ] ℂ) {μ : ℂ}
    (hμ : antiPart D = μ * linearPart D) (hdet : 0 < realDet D) :
    TwistEnergy.matrixDistortion (D 1).re (D I).re (D 1).im (D I).im =
      Calibration.distortion (‖μ‖ ^ 2) := by
  have hA : normSq (linearPart D) =
      (((D 1).re + (D I).im) / 2) ^ 2 + (((D 1).im - (D I).re) / 2) ^ 2 := by
    simp [linearPart, normSq_apply, Complex.div_re, Complex.div_im,
      Complex.mul_re, Complex.mul_im] <;> ring
  have hB : normSq (antiPart D) =
      (((D 1).re - (D I).im) / 2) ^ 2 + (((D 1).im + (D I).re) / 2) ^ 2 := by
    simp [antiPart, normSq_apply, Complex.div_re, Complex.div_im,
      Complex.mul_re, Complex.mul_im] <;> ring
  have hAne : normSq (linearPart D) ≠ 0 := by
    intro e
    rw [determinant, e, zero_sub] at hdet
    exact (not_lt_of_ge (neg_nonpos.mpr (normSq_nonneg _))) hdet
  have hDen : normSq (linearPart D) - normSq μ * normSq (linearPart D) =
      (1 - normSq μ) * normSq (linearPart D) := by ring
  rw [TwistEnergy.matrixDistortion_eq, ← hB, ← hA, hμ, normSq_mul, hDen,
    mul_div_mul_right _ _ hAne, normSq_eq_norm_sq, Calibration.distortion]

end Bolza.PaperSkeleton.IntegratedChart.TwistDensity

#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistDensity.matrixDistortion_eq_of_coeff
