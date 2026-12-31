/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2FMetricTransport.Density

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.R2FMetricTransport.Measurability

open Set Filter Topology GluedCurve CurveAtlas
open R2FMetricTransport.Base R2FMetricTransport.Differential R2FMetricTransport.Density
open WPNativeCoverCoordinates
open scoped ContDiff Manifold UpperHalfPlane

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {Q : OctagonQuotient X} (F : BiholomorphicComparison Q)

private def formula (F : BiholomorphicComparison Q) (i : Bool) (k : Kind) (z : ℍ) : ℝ :=
  1 / (‖fderiv ℝ (coordinateMap (projection F) i k UpperHalfPlane.I) (z : ℂ) 1‖ ^ 2 * z.im ^ 2)

private theorem formula_eq_scale (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) :
    formula F i k z = chartScale F i k z hz := by
  rw [formula, coordinateMap_fderiv (projection F) (projection_real_model F)
    i k UpperHalfPlane.I z hz, chartScale]

private theorem formula_continuousAt (i : Bool) (k : Kind) (z : ℍ)
    (hz : projection F z ∈ (chart i k).source) :
    ContinuousAt (formula F i k) z := by
  let f := coordinateMap (projection F) i k UpperHalfPlane.I
  have hf : ContDiffAt ℝ ω f (z : ℂ) :=
    coordinateMap_analytic (projection F) (projection_real_model F) i k UpperHalfPlane.I z hz
  have hdf : ContinuousAt (fderiv ℝ f) (z : ℂ) := hf.continuousAt_fderiv (by simp)
  have hu : ContinuousAt (fun u : ℍ => fderiv ℝ f (u : ℂ)) z :=
    hdf.comp_of_eq UpperHalfPlane.continuous_coe.continuousAt rfl
  have hd : ContinuousAt (fun u : ℍ => fderiv ℝ f (u : ℂ) 1) z :=
    hu.clm_apply continuousAt_const
  have hD : fderiv ℝ f (z : ℂ) 1 ≠ 0 := by
    dsimp only [f]
    rw [coordinateMap_fderiv (projection F) (projection_real_model F) i k UpperHalfPlane.I z hz]
    exact coordinateDifferential_first_ne_zero F i k z hz
  change ContinuousAt (fun u : ℍ => 1 / (‖fderiv ℝ f (u : ℂ) 1‖ ^ 2 * u.im ^ 2)) z
  exact continuousAt_const.div ((hd.norm.pow 2).mul (UpperHalfPlane.continuous_im.continuousAt.pow 2))
    (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hD)) (pow_ne_zero _ (ne_of_gt z.im_pos)))

/-- The chart coefficient is continuous, by evaluating its pullback formula on an
actual local inverse of the cover. The chosen lift need only be local. -/
theorem rho_continuous (i : Bool) (k : Kind) :
    Continuous (rho F i k) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, hp⟩
  obtain ⟨z, rfl⟩ := projection_surjective F p
  let h := projection_real F z
  have hc : h.localInverse (projection F z) = z := h.localInverse_left_inv h.localInverse_mem_target
  let p₀ : FrameRegularity.Patch i k := ⟨projection F z, hp⟩
  have hval : ContinuousAt (Subtype.val : FrameRegularity.Patch i k → Space) p₀ :=
    continuous_subtypeVal.continuousAt
  have hb : ContinuousAt (fun q : FrameRegularity.Patch i k => h.localInverse q.val)
      p₀ :=
    h.continuousAt_localInverse.comp_of_eq hval rfl
  refine ((formula_continuousAt F i k z hp).comp_of_eq hb hc).congr_of_eventuallyEq ?_
  have H : ∀ᶠ q : FrameRegularity.Patch i k in 𝓝 ⟨projection F z, hp⟩,
      q.val ∈ h.localInverse.source :=
    (h.localInverse_open_source.preimage continuous_subtypeVal).mem_nhds h.localInverse_mem_source
  filter_upwards [H] with q hq
  have he := h.localInverse_right_inv hq
  have hm : projection F (h.localInverse q.val) ∈ (chart i k).source := by
    rw [he]
    exact q.property
  have hr := rho_at_projection F i k (h.localInverse q.val) hm
  have hsub : (⟨projection F (h.localInverse q.val), hm⟩ : FrameRegularity.Patch i k) = q :=
    Subtype.ext he
  rw [hsub] at hr
  exact hr.trans (formula_eq_scale F i k (h.localInverse q.val) hm).symm

theorem rho_measurable (i : Bool) (k : Kind) :
    Measurable (rho F i k) :=
  (rho_continuous F i k).measurable

end Bolza.R2FMetricTransport.Measurability
