/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HarmonicPointwise
import Bolza.KYBall.Inputs
import Bolza.T3NativeAnalyticInputsBoundEq

/-! The coefficient cap needed to transfer the KY first-variation rows. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.BoundCertificate.Beltrami

open Complex GluedCurve MeasureTheory WPNativeBolzaEvaluation
open scoped ComplexConjugate

private theorem axis_eq (G : Geometry) (i : Fin 3) : Inputs.mu G i = HarmonicBasis.selected G i := by
  unfold Inputs.mu Inputs.muField HarmonicBasis.selected HarmonicBasis.coordinates
  rw [T3QuadraticDictionary.field_coefficients] <;> rfl

private theorem re_mul_conj_eq_norm_sq (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The diagonal Gram identity gives the sharp axis cap from the first field. -/
theorem axis_cap (G : Geometry) (i : Fin 3)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2) :
    ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, ‖Inputs.mu G i p‖ ≤ (0.378 : ℝ) := by
  filter_upwards [hS] with p hp
  have hsum : HarmonicBasis.S G p = Inputs.S G p := by
    unfold HarmonicBasis.S Inputs.S
    simp only [axis_eq]
  have h := HarmonicPointwise.gram G p i i
  rw [hsum, ← axis_eq G i, re_mul_conj_eq_norm_sq] at h
  simp only [HarmonicCoordinates.delta, if_pos (rfl : i = i), if_true, ← pow_two] at h
  have hpos : 0 ≤ Inputs.S G p := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hprod := mul_nonneg hpos (sq_nonneg (HarmonicChart.n p i))
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (0.378 : ℝ))).mp
  nlinarith only [h, hp, hprod]

/-- The signed imaginary direction in `Inputs.alpha`, in the same frame. -/
def splittingDirection (G : Geometry) (p : Space) : ℂ := I * Inputs.mu G 2 p

theorem splitting_measurable (G : Geometry) : Measurable (splittingDirection G) := by
  have hm : Measurable (Inputs.mu G 2) := by
    rw [Inputs.mu_eq_nativeMu]
    exact T3NativeAnalyticInputsBoundEq.measurable G _ _
  exact measurable_const.mul hm

theorem splitting_cap (G : Geometry)
    (hS : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2) :
    ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, ‖splittingDirection G p‖ ≤ (0.378 : ℝ) := by
  filter_upwards [axis_cap G 2 hS] with p hp
  simpa only [splittingDirection, norm_mul, Complex.norm_I, one_mul] using hp

end Bolza.KYBall.BoundCertificate.Beltrami
