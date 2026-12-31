/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-! A Schwarzian on the sphere is determined by the leading double-pole
coefficients at its three marked points. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYSchwarzianThreePoles

open Filter Set Topology

private def filled (r : ℂ → ℂ) (w : ℂ) : ℂ := w ^ 2 * (w - 1) ^ 2 * r w

private def Q (r : ℂ → ℂ) : ℂ → ℂ := dslope (dslope (filled r) 0) 1

set_option maxHeartbeats 1200000 in
private theorem filled_differentiable (r : ℂ → ℂ)
    (hr : ∀ w, w ≠ 0 → w ≠ 1 → DifferentiableAt ℂ r w)
    (h₀ : Tendsto (fun w => w ^ 2 * r w) (𝓝[≠] (0 : ℂ)) (𝓝 0))
    (h₁ : Tendsto (fun w => (w - 1) ^ 2 * r w) (𝓝[≠] (1 : ℂ)) (𝓝 0)) :
    Differentiable ℂ (filled r) := by
  let H := filled r
  have hH₀ : H 0 = 0 := by simp [H, filled]
  have hH₁ : H 1 = 0 := by simp [H, filled]
  have hH (w : ℂ) (hw₀ : w ≠ 0) (hw₁ : w ≠ 1) : DifferentiableAt ℂ H w := by
    have hId : DifferentiableAt ℂ (id : ℂ → ℂ) w := differentiableAt_id
    have h₀p : DifferentiableAt ℂ (fun v : ℂ => v ^ 2) w := hId.pow 2
    have h₁p : DifferentiableAt ℂ (fun v : ℂ => (v - 1) ^ 2) w := (hId.sub_const 1).pow 2
    exact (h₀p.mul h₁p).mul (hr w hw₀ hw₁)
  have hT₀ : ContinuousWithinAt H ({(0 : ℂ)}ᶜ) 0 := by
    rw [ContinuousWithinAt, hH₀]
    have hw : Tendsto (fun w : ℂ => (w - 1) ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 (((0 : ℂ) - 1) ^ 2)) :=
      ((continuous_id.sub continuous_const).pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht := hw.mul h₀
    simp only [mul_zero] at ht
    exact ht.congr' (Eventually.of_forall fun w => by dsimp [H, filled]; ring)
  have hT₁ : ContinuousWithinAt H ({(1 : ℂ)}ᶜ) 1 := by
    rw [ContinuousWithinAt, hH₁]
    have hw : Tendsto (fun w : ℂ => w ^ 2) (𝓝[≠] (1 : ℂ)) (𝓝 ((1 : ℂ) ^ 2)) :=
      (continuous_id.pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht := hw.mul h₁
    simp only [mul_zero] at ht
    exact ht.congr' (Eventually.of_forall fun w => by dsimp [H, filled]; ring)
  have hD₀ : DifferentiableAt ℂ H 0 := by
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ (continuousWithinAt_compl_self.mp hT₀)).differentiableAt
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        (isOpen_compl_singleton.mem_nhds (show (0 : ℂ) ∈ ({1} : Set ℂ)ᶜ by simp))] with w hw₀ hw₁
    exact hH w hw₀ hw₁
  have hD₁ : DifferentiableAt ℂ H 1 := by
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ (continuousWithinAt_compl_self.mp hT₁)).differentiableAt
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        (isOpen_compl_singleton.mem_nhds (show (1 : ℂ) ∈ ({0} : Set ℂ)ᶜ by simp))] with w hw₁ hw₀
    exact hH w hw₀ hw₁
  intro w
  rcases eq_or_ne w 0 with rfl | hw₀
  · exact hD₀
  rcases eq_or_ne w 1 with rfl | hw₁
  · exact hD₁
  · exact hH w hw₀ hw₁

private theorem quotient_value (r : ℂ → ℂ) (w : ℂ) (hw₀ : w ≠ 0) (hw₁ : w ≠ 1) :
    Q r w = (1 - w⁻¹) * (w ^ 2 * r w) := by
  let H := filled r
  have hH₀ : H 0 = 0 := by simp [H, filled]
  have hH₁ : H 1 = 0 := by simp [H, filled]
  have hs : dslope H 0 1 = 0 := by
    rw [dslope_of_ne _ one_ne_zero, slope_def_field, hH₀, hH₁, sub_self, zero_div]
  rw [show Q r = dslope (dslope H 0) 1 from rfl, dslope_of_ne _ hw₁, slope_def_field,
    hs, dslope_of_ne _ hw₀, slope_def_field, hH₀]
  dsimp [H, filled]
  field_simp [hw₀, sub_ne_zero.mpr hw₁] <;> ring

private theorem quotient_limit (r : ℂ → ℂ)
    (hInfinity : Tendsto (fun w => w ^ 2 * r w) (cocompact ℂ) (𝓝 0)) :
    Tendsto (Q r) (cocompact ℂ) (𝓝 0) := by
  have hInv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have ht := ((tendsto_const_nhds (x := (1 : ℂ))).sub hInv).mul hInfinity
  simp only [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
    (isCompact_singleton (x := (1 : ℂ))).compl_mem_cocompact] with w hw₀ hw₁
  exact (quotient_value r w hw₀ hw₁).symm

/-- A difference with vanishing leading coefficients at the three marked
points is zero on the ordinary affine chart. -/
theorem eq_zero_of_pole_limits (r : ℂ → ℂ)
    (hr : ∀ w, w ≠ 0 → w ≠ 1 → DifferentiableAt ℂ r w)
    (h₀ : Tendsto (fun w => w ^ 2 * r w) (𝓝[≠] (0 : ℂ)) (𝓝 0))
    (h₁ : Tendsto (fun w => (w - 1) ^ 2 * r w) (𝓝[≠] (1 : ℂ)) (𝓝 0))
    (hInfinity : Tendsto (fun w => w ^ 2 * r w) (cocompact ℂ) (𝓝 0)) :
    ∀ w, w ≠ 0 → w ≠ 1 → r w = 0 := by
  have hDifferentiable : Differentiable ℂ (Q r) := by
    simp only [Q, ← differentiableOn_univ]
    rw [Complex.differentiableOn_dslope univ_mem, Complex.differentiableOn_dslope univ_mem]
    exact (filled_differentiable r hr h₀ h₁).differentiableOn
  intro w hw₀ hw₁
  have hz := hDifferentiable.apply_eq_of_tendsto_cocompact w (quotient_limit r hInfinity)
  rw [quotient_value r w hw₀ hw₁, ← mul_assoc] at hz
  apply (mul_eq_zero.mp hz).resolve_left
  refine mul_ne_zero ?_ (pow_ne_zero _ hw₀)
  intro he
  have hw : w - 1 = 0 := by
    have h := congrArg (fun z : ℂ => z * w) he
    simpa [sub_mul, inv_mul_cancel₀ hw₀] using h
  exact hw₁ (sub_eq_zero.mp hw)

end Bolza.KYBall.KYSchwarzianThreePoles

#print axioms Bolza.KYBall.KYSchwarzianThreePoles.eq_zero_of_pole_limits
