/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.WPDiskVolume
import Bolza.WPNativeBeltramiDifferential
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplierCayleyMeasure

open Complex Metric MeasureTheory Set
open scoped ENNReal UpperHalfPlane ComplexConjugate
open ThinPartCayleySchwarz

theorem inverseExpr_injOn (z : ℍ) : InjOn (inverseExpr z) (ball 0 1) := by
  intro u hu v hv he
  have hu' := mem_ball_zero_iff.mp hu
  have hv' := mem_ball_zero_iff.mp hv
  have h : fromDisk z u = fromDisk z v := by
    apply UpperHalfPlane.ext
    simpa only [fromDisk_coe z u hu', fromDisk_coe z v hv'] using he
  simpa only [WPDiskEmbedding.toDisk_fromDisk z u hu', WPDiskEmbedding.toDisk_fromDisk z v hv']
    using congrArg (fun w : ℍ => toDisk z (w : ℂ)) h

theorem inverseExpr_image (z : ℍ) : inverseExpr z '' ball 0 1 = UpperHalfPlane.upperHalfPlaneSet := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact inverseExpr_pos z u (mem_ball_zero_iff.mp hu)
  · intro hw
    let p : ℍ := ⟨w, hw⟩
    refine ⟨toDisk z p, mem_ball_zero_iff.mpr (toDisk_lt z p), ?_⟩
    rw [← fromDisk_coe z _ (toDisk_lt z p), fromDisk_toDisk] <;> rfl

theorem inverseExpr_jacobian (z : ℍ) {u : ℂ} (hu : ‖u‖ < 1) :
    |(fderiv ℝ (inverseExpr z) u).toLinearMap.det| =
      Complex.normSq (((z : ℂ) - conj (z : ℂ)) / (1 - u) ^ 2) := by
  let a := ((z : ℂ) - conj (z : ℂ)) / (1 - u) ^ 2
  let L := (WPDiskVolume.inverseExpr_hasDerivAt z u hu).complexToReal_fderiv
  have h := Bolza.WPNativeBeltramiDifferential.derivative_determinant _ _ _ L
  rw [h]
  change |Complex.normSq (Bolza.WPNativeBeltramiDifferential.linearPart
    (a • (1 : ℂ →L[ℝ] ℂ))) - Complex.normSq (Bolza.WPNativeBeltramiDifferential.antiPart
    (a • (1 : ℂ →L[ℝ] ℂ)))| = Complex.normSq a
  simp only [Bolza.WPNativeBeltramiDifferential.linearPart,
    Bolza.WPNativeBeltramiDifferential.antiPart, IsSMulApply.smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hi : I * (a * I) = -a := by rw [mul_left_comm I a I, I_mul_I, mul_neg_one]
  rw [hi, mul_one, add_neg_cancel, zero_div, map_zero, sub_zero]
  have ha : (a - -a) / 2 = a := by ring
  rw [ha, abs_of_nonneg (Complex.normSq_nonneg a)]

theorem fromDisk_aemeasurable (z : ℍ) : AEMeasurable (fromDisk z) (WPDiskVolume.diskMeasure 1) := by
  apply AEMeasurable.mono_ac _ (withDensity_absolutelyContinuous _ _)
  apply ContinuousOn.aemeasurable _ measurableSet_ball
  intro u hu
  exact (WPDiskVolume.fromDisk_real_analyticAt z u (mem_ball_zero_iff.mp hu)).continuousAt.continuousWithinAt

private theorem cayley_volume_density (z : ℍ) {u : ℂ} (hu : ‖u‖ < 1) :
    ENNReal.ofReal (WPDiskMeanValue.density u) =
      ENNReal.ofReal |(fderiv ℝ (inverseExpr z) u).toLinearMap.det| *
        ENNReal.ofReal ((inverseExpr z u).im ^ 2)⁻¹ := by
  rw [inverseExpr_jacobian z hu, ← fromDisk_coe z u hu, UpperHalfPlane.coe_im,
    ← WPDiskVolume.cayley_density z u hu, div_eq_mul_inv,
    ENNReal.ofReal_mul (Complex.normSq_nonneg _)]

private theorem upper_lintegral_jacobian (z : ℍ) (F : ℍ → ℝ≥0∞) :
    (∫⁻ w : ℍ, F w) =
      ∫⁻ u in ball (0 : ℂ) 1, ENNReal.ofReal |(fderiv ℝ (inverseExpr z) u).toLinearMap.det| *
        (ENNReal.ofReal ((inverseExpr z u).im ^ 2)⁻¹ *
          F (UpperHalfPlane.ofComplex (inverseExpr z u))) := by
  have hder (u : ℂ) (hu : u ∈ ball (0 : ℂ) 1) :
      HasFDerivWithinAt (inverseExpr z) (fderiv ℝ (inverseExpr z) u) (ball 0 1) u :=
    (WPDiskVolume.inverseExpr_hasDerivAt z u
      (mem_ball_zero_iff.mp hu)).complexToReal_fderiv.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  rw [UpperHalfPlane.lintegral_eq_setLIntegral_inv_im_sq_mul, ← inverseExpr_image z]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
    hder (inverseExpr_injOn z) _

/-- The native measure in Cayley coordinates on the entire open disk. -/
theorem area_map (z : ℍ) :
    Measure.map (fromDisk z) (WPDiskVolume.diskMeasure 1) = (volume : Measure ℍ) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map' hF.aemeasurable (fromDisk_aemeasurable z), upper_lintegral_jacobian z F,
    WPDiskVolume.diskMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      WPDiskVolume.density_measurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
      (fun u : ℂ => F (fromDisk z u))]
  apply setLIntegral_congr_fun measurableSet_ball
  intro u hu
  have hu' := mem_ball_zero_iff.mp hu
  have hfrom : UpperHalfPlane.ofComplex (inverseExpr z u) = fromDisk z u := by
    rw [← fromDisk_coe z u hu', UpperHalfPlane.ofComplex_apply]
  simp only [Pi.mul_apply]
  rw [hfrom, cayley_volume_density z hu', mul_assoc]

private theorem density_toReal (u : ℂ) :
    (ENNReal.ofReal (WPDiskMeanValue.density u)).toReal = WPDiskMeanValue.density u :=
  ENNReal.toReal_ofReal (div_nonneg (by norm_num) (sq_nonneg _))

set_option profiler true in
theorem integrableOn_cayley {F : ℍ → ℂ} (z : ℍ) (hF : Integrable F) :
    IntegrableOn (fun u => WPDiskMeanValue.density u • F (fromDisk z u)) (ball 0 1) := by
  have hmap : Integrable F (Measure.map (fromDisk z) (WPDiskVolume.diskMeasure 1)) := by
    rw [area_map z]
    exact hF
  have hi := hmap.comp_aemeasurable (fromDisk_aemeasurable z)
  unfold WPDiskVolume.diskMeasure at hi
  have h := (integrable_withDensity_iff_integrable_smul' WPDiskVolume.density_measurable
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hi
  change Integrable (fun u => WPDiskMeanValue.density u • F (fromDisk z u))
    (volume.restrict (ball 0 1))
  simpa only [Function.comp_apply, density_toReal] using h

set_option profiler true in
theorem integral_cayley {F : ℍ → ℂ} (z : ℍ) (hF : Integrable F) :
    (∫ w : ℍ, F w) = ∫ u in ball 0 1, WPDiskMeanValue.density u • F (fromDisk z u) := by
  rw [← area_map z] at hF ⊢
  rw [integral_map (fromDisk_aemeasurable z) hF.aestronglyMeasurable, WPDiskVolume.diskMeasure,
    integral_withDensity_eq_integral_toReal_smul WPDiskVolume.density_measurable
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  exact setIntegral_congr_fun measurableSet_ball fun u _ =>
    congrArg (fun d : ℝ => d • F (fromDisk z u)) (density_toReal u)

end Bolza.SpectralTrace.EigenfunctionMultiplierCayleyMeasure
