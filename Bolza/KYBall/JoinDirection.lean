/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Budgets
import Bolza.KYBall.HarmonicPointwise
import Bolza.KYBall.JoinWeightCoordinates

noncomputable section

namespace Bolza.KYBall.JoinDirection

open GluedCurve MeasureTheory WPNativeBolzaEvaluation Budgets
open scoped ENNReal

private theorem selected_axis (G : Geometry) (i : Fin 3) :
    HarmonicBasis.selected G i = Inputs.mu G i := by
  unfold HarmonicBasis.selected HarmonicBasis.coordinates Inputs.mu Inputs.muField TraceQuadSlot.e
  rw [T3QuadraticDictionary.field_coefficients]

private theorem trace_eq (G : Geometry) (p : Space) :
    HarmonicBasis.S G p = Inputs.S G p := by
  simp only [HarmonicBasis.S, Inputs.S, selected_axis]

/-- The KY real and imaginary directions in the selected native frame. -/
theorem direction_decomposition (G : Geometry) (x y : Triple) (p : Space) :
    T3NativeFullEnergy.nativeMu G x y p = HarmonicBasis.directionCoefficient G x p +
      Complex.I * HarmonicBasis.directionCoefficient G y p := by
  rw [T3NativeFullEnergy.nativeMu_field]
  exact HarmonicDirection.selected_direction G x y p

/-- The imaginary basis vector uses the orientation of the source splitting input. -/
theorem imaginary_axis (G : Geometry) (i : Fin 3) (p : Space) :
    T3NativeFullEnergy.nativeMu G 0 (TraceQuadSlot.e i) p = Complex.I * Inputs.mu G i p := by
  classical
  rw [direction_decomposition, ← selected_axis]
  simp [HarmonicBasis.directionCoefficient, TraceQuadSlot.e, Pi.single_apply, apply_ite, ite_mul]

/-- The pointwise direction identity of KY with the literal round coordinates of the budget. -/
theorem direction_square (G : Geometry) (ξ : Triple) (p : Space) :
    2 * ‖HarmonicBasis.directionCoefficient G ξ p‖ ^ 2 =
      Inputs.S G p * (TraceQuadSlot.sq ξ - dot ξ (round p) ^ 2) := by
  rw [← trace_eq]
  exact HarmonicPointwise.direction_pointwise_eq G ξ p

private theorem direction_norm_le (G : Geometry) (ξ : Triple) (p : Space)
    (hp : Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2) :
    ‖HarmonicBasis.directionCoefficient G ξ p‖ ≤ 0.378 * euclideanNorm ξ := by
  have h := HarmonicPointwise.direction_pointwise G ξ p
  change _ ≤ HarmonicBasis.S G p * TraceQuadSlot.sq ξ / 2 at h
  rw [trace_eq, ← JoinWeightCoordinates.norm_sq] at h
  have hnorm := mul_le_mul_of_nonneg_right hp (sq_nonneg (euclideanNorm ξ))
  have hsq : ‖HarmonicBasis.directionCoefficient G ξ p‖ ^ 2 ≤
      (0.378 * euclideanNorm ξ) ^ 2 := by nlinarith only [h, hnorm]
  have hh := abs_le_of_sq_le_sq hsq
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.378) (Real.sqrt_nonneg _))
  simpa only [abs_of_nonneg (norm_nonneg _)] using hh

private theorem radial_coefficient_bound {a b t : ℝ} (ht : 0 ≤ t)
    (hrad : a ^ 2 + b ^ 2 = t ^ 2) :
    0.378 * (a + b) ≤ 0.535 * t := by
  have hab : (a + b) ^ 2 ≤ 2 * t ^ 2 := by nlinarith only [hrad, sq_nonneg (a - b)]
  have hsq : (0.378 * (a + b)) ^ 2 ≤ (0.535 * t) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hab (sq_nonneg (0.378 : ℝ)), sq_nonneg t]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg (by norm_num) ht))

/-- The native essential supremum bound in KY. -/
theorem k_le (G : Geometry) {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (x y : Triple) (t : ℝ)
    (ht : 0 ≤ t) (hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2) :
    Statement.k G x y ≤ 0.535 * t := by
  have hrad' : euclideanNorm x ^ 2 + euclideanNorm y ^ 2 = t ^ 2 := by
    simpa only [JoinWeightCoordinates.norm_sq] using hrad
  have hpoint : ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G,
      ‖T3NativeFullEnergy.nativeMu G x y p‖ ≤ 0.535 * t := by
    filter_upwards [inp.beltrami] with p hp
    rw [direction_decomposition]
    calc
      _ ≤ ‖HarmonicBasis.directionCoefficient G x p‖ +
          ‖Complex.I * HarmonicBasis.directionCoefficient G y p‖ := norm_add_le _ _
      _ ≤ 0.378 * (euclideanNorm x + euclideanNorm y) := by
        rw [norm_mul, Complex.norm_I, one_mul, mul_add]
        exact add_le_add (direction_norm_le G x p hp) (direction_norm_le G y p hp)
      _ ≤ _ := radial_coefficient_bound ht hrad'
  have hcap := eLpNormEssSup_le_of_ae_bound hpoint
  have hnonneg : 0 ≤ (0.535 : ℝ) * t := mul_nonneg (by norm_num) ht
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap).trans_eq (ENNReal.toReal_ofReal hnonneg)

end Bolza.KYBall.JoinDirection
