/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYSchwarzianThreePoles
import Mathlib.Analysis.Normed.Field.Lemmas

/-! The three double-pole limits specify the normalized coarse potential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYCoarsePoleValues

open Filter Set Topology

/-- The normalized potential for the branch orders eight, two and eight. -/
def model (w : ℂ) : ℂ := (63 / 128 : ℂ) / w ^ 2 + (3 / 8 : ℂ) / (w * (1 - w) ^ 2)

private theorem model_differentiable {w : ℂ} (hw₀ : w ≠ 0) (hw₁ : w ≠ 1) :
    DifferentiableAt ℂ model w := by
  have hId : DifferentiableAt ℂ (fun z : ℂ => z) w := differentiableAt_id
  have hOne : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) w := differentiableAt_const _
  have hA : DifferentiableAt ℂ (fun _ : ℂ => (63 / 128 : ℂ)) w := differentiableAt_const _
  have hB : DifferentiableAt ℂ (fun _ : ℂ => (3 / 8 : ℂ)) w := differentiableAt_const _
  have hSub : DifferentiableAt ℂ (fun z : ℂ => 1 - z) w := hOne.sub hId
  exact (hA.div (hId.pow 2) (pow_ne_zero _ hw₀)).add
    (hB.div (hId.mul (hSub.pow 2))
      (mul_ne_zero hw₀ (pow_ne_zero _ (sub_ne_zero.mpr hw₁.symm))))

private theorem continuous_zeroForm :
    ContinuousAt (fun w : ℂ => (63 / 128 : ℂ) + (3 / 8 : ℂ) * (w / (1 - w) ^ 2)) 0 := by
  have hId : ContinuousAt (fun w : ℂ => w) 0 := continuousAt_id
  have hSub : ContinuousAt (fun w : ℂ => 1 - w) 0 := continuousAt_const.sub hId
  exact continuousAt_const.add (continuousAt_const.mul (hId.div (hSub.pow 2) (by simp)))

private theorem model_at_zero :
    Tendsto (fun w => w ^ 2 * model w) (𝓝[≠] (0 : ℂ)) (𝓝 (63 / 128 : ℂ)) := by
  have hLim : Tendsto (fun w : ℂ => (63 / 128 : ℂ) + (3 / 8 : ℂ) * (w / (1 - w) ^ 2))
      (𝓝[≠] (0 : ℂ)) (𝓝 (63 / 128 : ℂ)) := by
    simpa using continuous_zeroForm.tendsto.mono_left nhdsWithin_le_nhds
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (show (0 : ℂ) ≠ 1 from zero_ne_one))]
    with w hw₀ hw₁
  have h0 : w ≠ (0 : ℂ) := hw₀
  have h1 : w ≠ (1 : ℂ) := hw₁
  unfold model
  field_simp [h0, sub_ne_zero.mpr h1.symm] <;> ring

private theorem model_at_one :
    Tendsto (fun w => (w - 1) ^ 2 * model w) (𝓝[≠] (1 : ℂ)) (𝓝 (3 / 8 : ℂ)) := by
  have hId : ContinuousAt (fun w : ℂ => w) 1 := continuousAt_id
  have hSub : ContinuousAt (fun w : ℂ => w - 1) 1 := hId.sub continuousAt_const
  have hCont : ContinuousAt (fun w : ℂ =>
      (63 / 128 : ℂ) * ((w - 1) ^ 2 / w ^ 2) + (3 / 8 : ℂ) / w) 1 :=
    (continuousAt_const.mul ((hSub.pow 2).div (hId.pow 2) (by simp))).add
      (continuousAt_const.div hId one_ne_zero)
  have hLim : Tendsto (fun w : ℂ =>
      (63 / 128 : ℂ) * ((w - 1) ^ 2 / w ^ 2) + (3 / 8 : ℂ) / w)
      (𝓝[≠] (1 : ℂ)) (𝓝 (3 / 8 : ℂ)) := by
    simpa using hCont.tendsto.mono_left nhdsWithin_le_nhds
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (show (1 : ℂ) ≠ 0 from one_ne_zero))]
    with w hw₁ hw₀
  have h0 : w ≠ (0 : ℂ) := hw₀
  have h1 : w ≠ (1 : ℂ) := hw₁
  unfold model
  field_simp [h0, sub_ne_zero.mpr h1, sub_ne_zero.mpr h1.symm] <;> ring

private theorem model_at_infinity :
    Tendsto (fun w => w ^ 2 * model w) (cocompact ℂ) (𝓝 (63 / 128 : ℂ)) := by
  have hInv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_inv₀_cobounded
  have hLim : Tendsto (fun w : ℂ => (63 / 128 : ℂ) + (3 / 8 : ℂ) * (w⁻¹ / (1 - w⁻¹) ^ 2))
      (cocompact ℂ) (𝓝 (63 / 128 : ℂ)) := by
    have ht := continuous_zeroForm.tendsto.comp hInv
    change Tendsto (fun w : ℂ => (63 / 128 : ℂ) + (3 / 8 : ℂ) * (w⁻¹ / (1 - w⁻¹) ^ 2))
      (cocompact ℂ) (𝓝 ((63 / 128 : ℂ) + (3 / 8 : ℂ) * (0 / (1 - 0) ^ 2))) at ht
    simpa only [zero_div, mul_zero, add_zero] using ht
  apply hLim.congr'
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
    (isCompact_singleton (x := (1 : ℂ))).compl_mem_cocompact] with w hw₀ hw₁
  have h0 : w ≠ (0 : ℂ) := hw₀
  have h1 : w ≠ (1 : ℂ) := hw₁
  have hSub : 1 - w⁻¹ ≠ 0 := by
    intro h
    have h' := congrArg (fun z : ℂ => z * w) h
    exact h1 (sub_eq_zero.mp (by simpa only [sub_mul, one_mul, inv_mul_cancel₀ h0, zero_mul] using h'))
  unfold model
  field_simp [h0, sub_ne_zero.mpr h1.symm, hSub] <;> ring

/-- Identifies a holomorphic coarse potential from its actual pole limits. -/
theorem eq_model (S : ℂ → ℂ)
    (hDiff : ∀ w, w ≠ 0 → w ≠ 1 → DifferentiableAt ℂ S w)
    (h₀ : Tendsto (fun w => w ^ 2 * S w) (𝓝[≠] (0 : ℂ)) (𝓝 (63 / 128 : ℂ)))
    (h₁ : Tendsto (fun w => (w - 1) ^ 2 * S w) (𝓝[≠] (1 : ℂ)) (𝓝 (3 / 8 : ℂ)))
    (hInfinity : Tendsto (fun w => w ^ 2 * S w) (cocompact ℂ) (𝓝 (63 / 128 : ℂ))) :
    ∀ w, w ≠ 0 → w ≠ 1 → S w = model w := by
  have hDiff' : ∀ w, w ≠ 0 → w ≠ 1 → DifferentiableAt ℂ (fun v => S v - model v) w :=
    fun w hw₀ hw₁ => (hDiff w hw₀ hw₁).sub (model_differentiable hw₀ hw₁)
  have h₀' : Tendsto (fun w => w ^ 2 * (S w - model w)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [mul_sub, sub_self] using h₀.sub model_at_zero
  have h₁' : Tendsto (fun w => (w - 1) ^ 2 * (S w - model w)) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    simpa only [mul_sub, sub_self] using h₁.sub model_at_one
  have hInfinity' : Tendsto (fun w => w ^ 2 * (S w - model w)) (cocompact ℂ) (𝓝 0) := by
    simpa only [mul_sub, sub_self] using hInfinity.sub model_at_infinity
  intro w hw₀ hw₁
  exact sub_eq_zero.mp
    (KYSchwarzianThreePoles.eq_zero_of_pole_limits _ hDiff' h₀' h₁' hInfinity' w hw₀ hw₁)

end Bolza.KYBall.KYCoarsePoleValues

#print axioms Bolza.KYBall.KYCoarsePoleValues.eq_model
