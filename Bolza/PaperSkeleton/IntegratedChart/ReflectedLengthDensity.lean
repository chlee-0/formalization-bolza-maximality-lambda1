/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.CalibrationSum
import Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance
import Bolza.ThetaFamily.OrbitSurface.ReflectionVolume

/-! The second sheet of a doubled pant uses the imaginary-axis reflection
at both ends of the length comparison. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.ReflectedLengthDensity

open Complex Filter MeasureTheory
open ThetaFamily.Reflection (conjugation conjugation_coe)
open ThetaFamily.OrbitSurface.ReflectionVolume (conjugation_measurePreserving)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeBeltramiDifferential (antiPart linearPart realDet determinant)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open scoped UpperHalfPlane ComplexConjugate Topology

local notation "V" => ℂ →L[ℝ] ℂ

private def axis : V := -(Complex.conjCLE : V)

private theorem axis_apply (z : ℂ) : axis z = -conj z := rfl

private theorem axis_coe (z : ℍ) : axis (z : ℂ) = (conjugation z : ℂ) :=
  (conjugation_coe z).symm

/-- Conjugate a lift by the reflection used in the second sheet. -/
def reflected (U : ℍ ≃ₜ ℍ) : ℍ ≃ₜ ℍ :=
  (conjugation.toHomeomorph.trans U).trans conjugation.toHomeomorph

/-- The two complex parts of the reflected differential are conjugated. -/
theorem reflected_parts (D : V) :
    linearPart (axis.comp (D.comp axis)) = conj (linearPart D) ∧
    antiPart (axis.comp (D.comp axis)) = conj (antiPart D) := by
  have first : (axis.comp (D.comp axis)) 1 = conj (D 1) := by
    simp [ContinuousLinearMap.comp_apply, axis_apply]
  have second : (axis.comp (D.comp axis)) I = -conj (D I) := by
    simp [ContinuousLinearMap.comp_apply, axis_apply, Complex.conj_I]
  rw [linearPart, antiPart, first, second]
  constructor <;> apply Complex.ext <;>
    simp [linearPart, antiPart, Complex.div_re, Complex.div_im,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- In mirrored coordinates the determinant is unchanged and the native
Beltrami coefficient is the complex conjugate of the original. -/
theorem reflected_chart (U : ℍ ≃ₜ ℍ) (z : ℍ)
    (h : DifferentiableAt ℝ (upperExpression U) (conjugation z : ℂ)) :
    DifferentiableAt ℝ (upperExpression (reflected U)) (z : ℂ) ∧
    realDet (fderiv ℝ (upperExpression (reflected U)) (z : ℂ)) =
      realDet (fderiv ℝ (upperExpression U) (conjugation z : ℂ)) ∧
    coeff (reflected U) (z : ℂ) = conj (coeff U (conjugation z : ℂ)) := by
  let D := fderiv ℝ (upperExpression U) (conjugation z : ℂ)
  have hD : HasFDerivAt (upperExpression U) D (axis (z : ℂ)) := by
    rw [axis_coe]
    exact h.hasFDerivAt
  have hEq : upperExpression (reflected U) =ᶠ[𝓝 (z : ℂ)]
      axis ∘ upperExpression U ∘ axis := by
    have hOpen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hOpen.mem_nhds z.im_pos] with w hw
    let q : ℍ := ⟨w, hw⟩
    change upperExpression (reflected U) (q : ℂ) =
      axis (upperExpression U (axis (q : ℂ)))
    rw [axis_coe, upperExpression_apply, upperExpression_apply, axis_coe] <;> rfl
  have hRef := (axis.hasFDerivAt.comp (z : ℂ)
    (hD.comp (z : ℂ) axis.hasFDerivAt)).congr_of_eventuallyEq hEq
  obtain ⟨hLinear, hAnti⟩ := reflected_parts D
  refine ⟨hRef.differentiableAt, ?_, ?_⟩
  · simp only [hRef.fderiv, determinant, hLinear, hAnti, normSq_conj] <;> rfl
  · have coeff_quotient (F : ℍ ≃ₜ ℍ) (w : ℍ) :
        coeff F (w : ℂ) = antiPart (fderiv ℝ (upperExpression F) (w : ℂ)) /
          linearPart (fderiv ℝ (upperExpression F) (w : ℂ)) :=
      ite_eq_left w.im_pos
    rw [coeff_quotient, coeff_quotient, hRef.fderiv, hLinear, hAnti, map_div₀]

/-- Transport the analytic bounds and exact density integral from a closed
hexagon to its reflected copy in the developed chart. -/
theorem reflected_region (U : ℍ ≃ₜ ℍ) {A : Set ℍ} (hA : MeasurableSet A) {k : ℝ}
    (h : ∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict A,
      DifferentiableAt ℝ (upperExpression U) (z : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)) ∧ ‖coeff U (z : ℂ)‖ ≤ k)
    (hInt : IntegrableOn (CalibrationSum.distortion (coeff U)) A) :
    let A' := conjugation ⁻¹' A
    (∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict A',
      DifferentiableAt ℝ (upperExpression (reflected U)) (z : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression (reflected U)) (z : ℂ)) ∧
      ‖coeff (reflected U) (z : ℂ)‖ ≤ k) ∧
    IntegrableOn (CalibrationSum.distortion (coeff (reflected U))) A' ∧
    ∫ z : ℍ in A', CalibrationSum.distortion (coeff (reflected U)) z =
      ∫ z : ℍ in A, CalibrationSum.distortion (coeff U) z := by
  let A' := conjugation ⁻¹' A
  have mp : MeasurePreserving (conjugation : ℍ → ℍ)
      ((volume : Measure ℍ).restrict A') (volume.restrict A) :=
    conjugation_measurePreserving.restrict_preimage hA
  have me : MeasurableEmbedding (conjugation : ℍ → ℍ) :=
    conjugation.toHomeomorph.measurableEmbedding
  have hv := mp.quasiMeasurePreserving.ae h
  have hdensity : (fun z : ℍ => CalibrationSum.distortion (coeff (reflected U)) z) =ᵐ[
      (volume : Measure ℍ).restrict A']
      (fun z : ℍ => CalibrationSum.distortion (coeff U) (conjugation z)) := by
    filter_upwards [hv] with z hz
    rw [CalibrationSum.distortion, CalibrationSum.distortion,
      (reflected_chart U z hz.1).2.2, norm_conj]
  refine ⟨?_, ((mp.integrable_comp_emb me).mpr hInt).congr hdensity.symm, ?_⟩
  · filter_upwards [hv] with z hz
    obtain ⟨hDiff, hDet, hCoeff⟩ := reflected_chart U z hz.1
    exact ⟨hDiff, hDet.symm ▸ hz.2.1, by rw [hCoeff, norm_conj]; exact hz.2.2⟩
  · calc
      _ = ∫ z : ℍ in A', CalibrationSum.distortion (coeff U) (conjugation z) :=
        integral_congr_ae hdensity
      _ = _ := mp.integral_comp me _

end Bolza.PaperSkeleton.IntegratedChart.ReflectedLengthDensity

#print axioms Bolza.PaperSkeleton.IntegratedChart.ReflectedLengthDensity.reflected_parts
#print axioms Bolza.PaperSkeleton.IntegratedChart.ReflectedLengthDensity.reflected_chart
#print axioms Bolza.PaperSkeleton.IntegratedChart.ReflectedLengthDensity.reflected_region
