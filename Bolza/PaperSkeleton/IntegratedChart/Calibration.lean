/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MassIntegral

/-! The integral and scalar estimates in KY's integrated-chart lemma.
The pointwise trace bound, the weak divergence identity and the inverse-map
energy still have to be supplied on the actual marked surface. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.Calibration

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The contracted trace estimate and the vanishing integral of the
divergence term imply the sharp inverse lower bound. -/
theorem normSq_le_inverseEnergy [IsFiniteMeasure μ] {A E tSq : ℝ}
    (hA : 0 < A) (hE : 0 ≤ E)
    (hArea : (∫ _ : X, (1 : ℝ) ∂μ) = A)
    {w S correction : X → ℝ}
    (hWL2 : MemLp (fun p => Real.sqrt (1 - w p)) 2 μ)
    (hSL2 : MemLp S 2 μ) (hCorrection : Integrable correction μ)
    (hw : Integrable w μ) (hwOne : ∀ᵐ p ∂μ, w p ≤ 1)
    (hWP : (∫ p, w p ∂μ) = tSq)
    (hInverse : (∫ p, (S p) ^ 2 ∂μ) = 4 * A + 4 * E)
    (hTrace : ∀ᵐ p ∂μ, 2 + correction p ≤ Real.sqrt (1 - w p) * S p)
    (hDiv : (∫ p, correction p ∂μ) = 0) :
    tSq ≤ A * E / (A + E) ∧ A * E / (A + E) ≤ E := by
  have hInt : (∫ p, 2 + correction p ∂μ) ≤ ∫ p, Real.sqrt (1 - w p) * S p ∂μ :=
    integral_mono_ae ((integrable_const _).add hCorrection) (hWL2.integrable_mul hSL2) hTrace
  have hTwo : (∫ _ : X, (2 : ℝ) ∂μ) = 2 * A := by
    rw [← hArea, ← integral_const_mul]
    simp
  rw [integral_add (integrable_const _) hCorrection, hTwo, hDiv, add_zero] at hInt
  have hWeight : (∫ p, (Real.sqrt (1 - w p)) ^ 2 ∂μ) = A - tSq := by
    calc
      _ = ∫ p, 1 - w p ∂μ := by
        apply integral_congr_ae
        filter_upwards [hwOne] with p hp using Real.sq_sqrt (sub_nonneg.mpr hp)
      _ = A - tSq := by rw [integral_sub (integrable_const _) hw, hArea, hWP]
  have hCS := KYBall.MassIntegral.integral_mul_sq_le hWL2 hSL2
  rw [hWeight, hInverse] at hCS
  have hSS := (pow_le_pow_left₀ (show 0 ≤ 2 * A by positivity) hInt 2).trans hCS
  have hAE : 0 < A + E := add_pos_of_pos_of_nonneg hA hE
  constructor
  · exact (le_div_iff₀ hAE).mpr (by nlinarith only [hSS])
  · exact (div_le_iff₀ hAE).mpr (by nlinarith only [mul_nonneg hE hE])

/-- The distortion density at the squared modulus of a Beltrami coefficient. -/
def distortion (w : ℝ) : ℝ := w / (1 - w)

/-- Scaling the Beltrami coefficient by s scales the distortion density
by at most s². -/
theorem distortion_smul_le {s w : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    distortion (s ^ 2 * w) ≤ s ^ 2 * distortion w := by
  have hsSq : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hs₁)]
  have hsw : s ^ 2 * w ≤ w := by nlinarith [mul_nonneg hw₀ (sub_nonneg.mpr hsSq)]
  unfold distortion
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (sub_pos.mpr (hsw.trans_lt hw₁)) (sub_pos.mpr hw₁)).mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hsw 1) (mul_nonneg (sq_nonneg _) hw₀)

/-- Integrating the density bound on the fixed native source gives the
energy estimate needed along the scaled Beltrami path. -/
theorem energy_smul_le {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) {w : X → ℝ}
    (hw : ∀ᵐ p ∂μ, 0 ≤ w p ∧ w p < 1)
    (hDist : Integrable (fun p => distortion (w p)) μ)
    (hScaled : Integrable (fun p => distortion (s ^ 2 * w p)) μ) :
    (∫ p, distortion (s ^ 2 * w p) ∂μ) ≤ s ^ 2 * (∫ p, distortion (w p) ∂μ) := by
  rw [← integral_const_mul]
  apply integral_mono_ae hScaled (hDist.const_mul _)
  filter_upwards [hw] with p hp using distortion_smul_le hs₀ hs₁ hp.1 hp.2

end Bolza.PaperSkeleton.IntegratedChart.Calibration

#print axioms Bolza.PaperSkeleton.IntegratedChart.Calibration.normSq_le_inverseEnergy
#print axioms Bolza.PaperSkeleton.IntegratedChart.Calibration.distortion_smul_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.Calibration.energy_smul_le
