/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestRadialL2
import Bolza.SpectralTrace.AbelHalfTestUpperGeometry
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Transfer the triangular inverse profile to the actual hyperbolic area. -/

noncomputable section

open MeasureTheory Set Metric
open scoped UpperHalfPlane ENNReal NNReal

namespace Bolza.SpectralTrace.AbelHalfTestUpperL2

open AbelInversionTest (pointPairArg pointPairArg_nonneg)
open AbelTriangularHalfTest (triangular)
open AbelDistanceSupport (distanceProfile)
open AbelHalfTestUpperGeometry (pointPairArg_at_I cutoff_comparisons)

theorem measurable_profile {c R : ℝ} (hR : 0 ≤ R) :
    Measurable (distanceProfile (triangular c R)) := by
  obtain ⟨F, hF, he⟩ := AbelHalfTestRadialL2.exists_measurable_phi (c := c) hR
  have hu : Measurable pointPairArg :=
    (measurable_const.mul (Real.continuous_cosh.measurable.sub measurable_const))
  have hh := Complex.continuous_ofReal.measurable.comp (hF.comp hu)
  convert hh using 1
  funext s
  exact congrArg (fun x : ℝ => (x : ℂ)) (he (pointPairArg s) (pointPairArg_nonneg s)).symm

private theorem integrableOn_inv_norm (r : ℝ) :
    IntegrableOn (fun w : ℂ => ‖w - Complex.I‖⁻¹) (ball Complex.I r) := by
  have h0 : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1)
      (by rw [Complex.finrank_real_complex]; decide)
      (by rw [Complex.finrank_real_complex]; norm_num) ?_ ?_
    · exact Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          Real.rpow_neg_one, one_mul]
    · exact (continuous_norm.measurable.inv).aestronglyMeasurable
  have h := MeasurePreserving.integrableOn_comp_preimage
    (measurePreserving_add_right (volume : Measure ℂ) (-Complex.I))
    (measurableEmbedding_addRight (-Complex.I))
      (f := fun w : ℂ => ‖w‖⁻¹) (s := ball 0 r)
  have hs : ((fun w : ℂ => w + -Complex.I) ⁻¹' ball 0 r) = ball Complex.I r := by
    ext w
    simp only [mem_preimage, mem_ball, dist_eq_norm, sub_eq_add_neg, neg_zero, add_zero]
  rw [hs] at h
  simpa only [Function.comp_def, ← sub_eq_add_neg] using h.mpr h0

private theorem profile_sq_bound {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (w : ℍ) (hu : 0 < pointPairArg (dist w UpperHalfPlane.I))
    (hcut : pointPairArg (dist w UpperHalfPlane.I) < pointPairArg R) :
    ‖distanceProfile (triangular c R) (dist w UpperHalfPlane.I)‖ ^ 2 ≤
      ((c / (2 * Real.pi)) ^ 2 * 16 * (pointPairArg R) ^ (1 / 2 : ℝ) *
        Real.sqrt (pointPairArg R + 2)) * ‖(w : ℂ) - Complex.I‖⁻¹ := by
  let u := pointPairArg (dist w UpperHalfPlane.I)
  let U := pointPairArg R
  let C := c / (2 * Real.pi)
  have hC : 0 ≤ C := by positivity
  have hU : 0 ≤ U := pointPairArg_nonneg R
  have hheight := (cutoff_comparisons w hcut.le).1
  have hrpow : u ^ (-1 / 2 : ℝ) =
      Real.sqrt w.im * ‖(w : ℂ) - Complex.I‖⁻¹ := by
    dsimp only [u]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hu.le,
      ← Real.sqrt_eq_rpow, pointPairArg_at_I,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), inv_div, div_eq_mul_inv]
  have hb := AbelHalfTestIntegralBound.abs_phi_le hc hR.le hu hcut
  have hb' : ‖distanceProfile (triangular c R) (dist w UpperHalfPlane.I)‖ ≤
      C * (2 + Real.log (U / u)) := by
    rw [distanceProfile, Complex.norm_real, Real.norm_eq_abs]
    convert hb using 1
    dsimp only [C, U, u]
    ring
  calc
    _ ≤ C ^ 2 * (2 + Real.log (U / u)) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
    _ ≤ C ^ 2 * (16 * U ^ (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (AbelHalfTestLogSquare.log_square_le_rpow hu hcut.le) (sq_nonneg _)
    _ ≤ _ := by
      rw [hrpow]
      have hmul := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hheight)
        (inv_nonneg.mpr (norm_nonneg ((w : ℂ) - Complex.I)))
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hmul
          (mul_nonneg (sq_nonneg C) (mul_nonneg (by norm_num) (Real.rpow_nonneg hU _)))

/-- The literal inverse half-test is an L² radial kernel for native hyperbolic area. -/
theorem memLp_at_I {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) :
    MemLp (fun w : ℍ => distanceProfile (triangular c R) (dist w UpperHalfPlane.I))
      2 volume := by
  let U := pointPairArg R
  let u : ℍ → ℝ := fun w => pointPairArg (dist w UpperHalfPlane.I)
  let f : ℍ → ℝ := fun w => ‖distanceProfile (triangular c R) (dist w UpperHalfPlane.I)‖ ^ 2
  let S : Set ℍ := {w | 0 < u w ∧ u w < U}
  let r := Real.sqrt (U * (U + 2)) + 1
  let C := ((c / (2 * Real.pi)) ^ 2 * 16 * U ^ (1 / 2 : ℝ) * Real.sqrt (U + 2))
  let D : ℍ → ℝ≥0 := fun w => (1 / NNReal.mk w.im w.im_pos.le) ^ 2
  let μ : Measure ℍ := (volume : Measure ℂ).comap UpperHalfPlane.coe
  have hdist : Measurable (fun w : ℍ => dist w UpperHalfPlane.I) :=
    (continuous_id.dist continuous_const).measurable
  have hm := (measurable_profile (c := c) hR.le).comp hdist
  have hS : MeasurableSet S := by
    have hU' : Measurable u := by
      unfold u pointPairArg
      exact measurable_const.mul ((Real.continuous_cosh.measurable.comp
        hdist).sub measurable_const)
    have hzero : Measurable (fun _ : ℍ => (0 : ℝ)) := measurable_const
    have hcut : Measurable (fun _ : ℍ => U) := measurable_const
    exact (measurableSet_lt hzero hU').inter (measurableSet_lt hU' hcut)
  have hD : Measurable D := ((measurable_const.div
    (UpperHalfPlane.continuous_im.measurable.nnreal_mk)).pow_const 2)
  have hspec : ∀ w ∈ S, ((w : ℂ) ∈ ball Complex.I r) := by
    intro w hw
    have h := (cutoff_comparisons w hw.2.le).2.2.1
    have hU := pointPairArg_nonneg R
    rw [mem_ball, dist_eq_norm]
    exact ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr h).trans_lt (by dsimp [r]; linarith)
  have hplane := (integrableOn_inv_norm r).mono_set
    (inter_subset_left : ball Complex.I r ∩ range UpperHalfPlane.coe ⊆ ball Complex.I r)
  have henvelope := (UpperHalfPlane.measurableEmbedding_coe.integrableOn_iff_comap
    (inter_subset_right : ball Complex.I r ∩ range UpperHalfPlane.coe ⊆ _)).mp hplane
  have hupper : IntegrableOn (fun w : ℍ => ‖(w : ℂ) - Complex.I‖⁻¹) S μ :=
    henvelope.mono_set (fun w hw => ⟨hspec w hw, mem_range_self w⟩)
  have hlocal : IntegrableOn f S (volume : Measure ℍ) := by
    rw [IntegrableOn, show (volume : Measure ℍ) = μ.withDensity (fun w => (D w : ℝ≥0∞)) from rfl,
      restrict_withDensity hS, integrable_withDensity_iff_integrable_smul hD]
    refine (hupper.const_mul ((U + 2) ^ 2 * C)).mono' ?_ ?_
    · have hf : Measurable f := hm.norm.pow_const 2
      exact (hD.coe_nnreal_real.mul hf).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := μ) hS] with w hw
      have hd : (D w : ℝ) = (1 / w.im) ^ 2 := by simp [D]
      have hdle : (D w : ℝ) ≤ (U + 2) ^ 2 := by
        rw [hd]
        exact pow_le_pow_left₀ (by positivity) (cutoff_comparisons w hw.2.le).2.1 2
      have hsq : f w ≤ C * ‖(w : ℂ) - Complex.I‖⁻¹ :=
        profile_sq_bound hc hR w hw.1 hw.2
      change ‖(D w : ℝ) * f w‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))]
      exact (mul_le_mul hdle hsq (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hcenter : IntegrableOn f {UpperHalfPlane.I} (volume : Measure ℍ) :=
    integrableOn_singleton (hx := isCompact_singleton.measure_lt_top)
  have hwhole := (hlocal.union hcenter).integrable_of_forall_notMem_eq_zero (fun w hw => by
    have hn : w ≠ UpperHalfPlane.I := fun h => hw (Or.inr (mem_singleton_iff.mpr h))
    have hpos : 0 < u w := by
      dsimp only [u]
      rw [pointPairArg_at_I]
      have hne : (w : ℂ) - Complex.I ≠ 0 := by
        intro h
        apply hn
        apply UpperHalfPlane.coe_injective
        exact sub_eq_zero.mp h
      exact div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)) w.im_pos
    have hcut : U ≤ u w := le_of_not_gt (fun h => hw (Or.inl ⟨hpos, h⟩))
    have hRdist : R ≤ |dist w UpperHalfPlane.I| := by
      rw [← abs_of_nonneg hR.le, ← Real.cosh_le_cosh]
      dsimp [U, u, pointPairArg] at hcut
      linarith
    have hz := AbelDistanceSupport.distanceProfile_eq_zero hR.le
      (fun _ hs => AbelTriangularHalfTest.triangular_eq_zero (c := c) hs) hRdist
    simp [f, hz])
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hwhole

end Bolza.SpectralTrace.AbelHalfTestUpperL2

#print axioms Bolza.SpectralTrace.AbelHalfTestUpperL2.measurable_profile
#print axioms Bolza.SpectralTrace.AbelHalfTestUpperL2.memLp_at_I
