/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SphericalTransformData
import Bolza.ThinPartFermiVolume
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure

noncomputable section

open MeasureTheory Set
open scoped ENNReal UpperHalfPlane
open Bolza.SpectralTrace.SphericalTransformData
open Bolza.ThinPartFermiVolume (realCoordinates library_lintegral_real)

namespace Bolza.SpectralTrace.SphericalTransformVolume

private def density (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((q.2 ^ 2)⁻¹)

private theorem density_measurable : Measurable density := by
  unfold density
  exact ENNReal.measurable_ofReal.comp
    ((measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).pow_const 2).inv

private theorem density_toReal (q : ℝ × ℝ) : (density q).toReal = (q.2 ^ 2)⁻¹ :=
  ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))

private def coordinateMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict {q : ℝ × ℝ | 0 < q.2}).withDensity density

private theorem coordinates_embedding : MeasurableEmbedding realCoordinates :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp
    UpperHalfPlane.measurableEmbedding_coe

private theorem coordinates_preserving :
    MeasurePreserving realCoordinates (volume : Measure ℍ) coordinateMeasure := by
  refine ⟨coordinates_embedding.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f _
  rw [coordinates_embedding.lintegral_map, coordinateMeasure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ density_measurable
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  simpa only [Pi.mul_apply, density, one_div] using library_lintegral_real f

private theorem integral_coordinates (f : ℝ × ℝ → ℂ) :
    (∫ w : ℍ, f (realCoordinates w)) = ∫ q in {q : ℝ × ℝ | 0 < q.2}, (q.2 ^ 2)⁻¹ • f q := by
  rw [UpperHalfPlane.integral_eq_setIntegral_inv_im_sq_smul]
  have he := Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun q => (q.2 ^ 2)⁻¹ • f q)
    UpperHalfPlane.upperHalfPlaneSet
  have himage : Complex.measurableEquivRealProd '' UpperHalfPlane.upperHalfPlaneSet =
      {q : ℝ × ℝ | 0 < q.2} := by
    rw [← UpperHalfPlane.range_coe, Bolza.ThinPartFermiVolume.real_image_upper]
  rw [himage] at he
  refine Eq.trans (setIntegral_congr_fun UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet ?_)
    he.symm
  intro w hw
  dsimp only
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw] <;> rfl

private theorem integrable_coordinates_iff (f : ℝ × ℝ → ℂ) :
    Integrable (fun w : ℍ => f (realCoordinates w)) ↔
      IntegrableOn (fun q : ℝ × ℝ => (q.2 ^ 2)⁻¹ • f q) {q : ℝ × ℝ | 0 < q.2} := by
  calc
    Integrable (fun w : ℍ => f (realCoordinates w)) ↔ Integrable f coordinateMeasure := by
      simpa only [Function.comp_def] using
        coordinates_preserving.integrable_comp_emb coordinates_embedding (g := f)
    _ ↔ _ := by
      simpa only [coordinateMeasure, density_toReal, IntegrableOn] using
        (integrable_withDensity_iff_integrable_smul' (g := f) density_measurable
          (ae_of_all (volume.restrict {q : ℝ × ℝ | 0 < q.2})
            (fun _ => ENNReal.ofReal_lt_top)))

private theorem pointPairArgument_coordinates (z w : ℍ) :
    pointPairArgument z w =
      ((w.re - z.re) ^ 2 + (w.im - z.im) ^ 2) / (z.im * w.im) := by
  simp only [pointPairArgument, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  congr 1
  ring

/-- Coordinate integral with density `dx dy / y²` for Mathlib's native hyperbolic volume. -/
theorem integral_model_eq_planar (Φ : ℝ → ℝ) (r : ℂ) (z : ℍ) :
    (∫ w : ℍ, (radialKernel Φ z w : ℂ) * modelPower r w) =
      ∫ q in {q : ℝ × ℝ | 0 < q.2}, planarIntegrand Φ r z q := by
  simpa only [radialKernel, pointPairArgument_coordinates, modelPower, realCoordinates,
    Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    planarIntegrand] using
    (integral_coordinates fun q =>
      (Φ (((q.1 - z.re) ^ 2 + (q.2 - z.im) ^ 2) / (z.im * q.2)) : ℂ) *
        (q.2 : ℂ) ^ (1 / 2 + Complex.I * r))

/-- Absolute integrability with the same native volume and coordinate density. -/
theorem integrable_model_iff_planar (Φ : ℝ → ℝ) (r : ℂ) (z : ℍ) :
    Integrable (fun w : ℍ => (radialKernel Φ z w : ℂ) * modelPower r w) ↔
      IntegrableOn (planarIntegrand Φ r z) {q : ℝ × ℝ | 0 < q.2} := by
  delta planarIntegrand
  simpa only [radialKernel, pointPairArgument_coordinates, modelPower, realCoordinates,
    Complex.measurableEquivRealProd_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] using
    (integrable_coordinates_iff fun q =>
      (Φ (((q.1 - z.re) ^ 2 + (q.2 - z.im) ^ 2) / (z.im * q.2)) : ℂ) *
        (q.2 : ℂ) ^ (1 / 2 + Complex.I * r))

end Bolza.SpectralTrace.SphericalTransformVolume
