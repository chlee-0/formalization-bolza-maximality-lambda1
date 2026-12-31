/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartWeightedDivergence
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.ChartWeakIdentity

open Filter MeasureTheory Metric Set Topology
open ThinPartWeightedDivergence
open scoped NNReal

local instance planeVolumeHaar : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

private theorem eq_germ_on_ball {f g : Plane → ℝ} {r : ℝ} {p : Plane}
    (he : EqOn f g (ball 0 r)) (hp : p ∈ ball 0 r) : f =ᶠ[𝓝 p] g := by
  filter_upwards [isOpen_ball.mem_nhds hp] with q hq
  exact he hq

/-- Rademacher on each ball, using a real-valued Lipschitz extension there. -/
theorem ae_differentiableAt_of_ball_lipschitz (f : Plane → ℝ)
    (hf : ∀ r : ℝ, 0 < r → ∃ K : ℝ≥0, LipschitzOnWith K f (ball 0 r)) :
    ∀ᵐ p ∂(volume : Measure Plane), DifferentiableAt ℝ f p := by
  have hball (n : ℕ) :
      ∀ᵐ p ∂(volume : Measure Plane), p ∈ ball 0 ((n : ℝ) + 1) → DifferentiableAt ℝ f p := by
    obtain ⟨K, hK⟩ := hf ((n : ℝ) + 1) (by positivity)
    obtain ⟨g, hg, he⟩ := hK.extend_real
    filter_upwards [hg.ae_differentiableAt (μ := (volume : Measure Plane))] with p hp hpball
    exact hp.congr_of_eventuallyEq (eq_germ_on_ball he hpball)
  filter_upwards [ae_all_iff.mpr hball] with p hp
  obtain ⟨n, hn⟩ := exists_nat_gt ‖p‖
  apply hp n
  rw [mem_ball, dist_zero_right]
  linarith

private theorem directional_ibp (f g : Plane → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (v : Plane) :
    (∫ p, f p * fderiv ℝ g p v) = -(∫ p, fderiv ℝ f p v * g p) := by
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  have hl := hf.integral_lineDeriv_mul_eq (μ := (volume : Measure Plane)) hD hc v
  have hfg : (∫ p, lineDeriv ℝ f p v * g p) = ∫ p, fderiv ℝ f p v * g p := by
    apply integral_congr_ae
    filter_upwards [hf.ae_differentiableAt (μ := (volume : Measure Plane))] with p hp
    rw [hp.lineDeriv_eq_fderiv]
  rw [hfg] at hl
  simp_rw [(hg.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    map_neg, neg_mul, integral_neg] at hl
  rw [hl, neg_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

private theorem pairing_integrable (f g : Plane → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) (hg : Continuous g) (hc : HasCompactSupport g)
    (v : Plane) :
    Integrable (fun p => fderiv ℝ f p v * g p) := by
  apply ((hg.integrable_of_hasCompactSupport hc).norm.const_mul ((K : ℝ) * ‖v‖)).mono'
  · exact ((measurable_fderiv_apply_const ℝ f v).mul hg.measurable).aestronglyMeasurable
  · filter_upwards with p
    have hnorm := (fderiv ℝ f p).le_opNorm v
    have hbound := norm_fderiv_le_of_lipschitz ℝ hf (x₀ := p)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hnorm.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg v)))
      (norm_nonneg _)

private theorem global_flux (f : Plane → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (Y : Plane → Plane) (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) :
    (∫ p, f p * divergence Y p) = -(∫ p, fderiv ℝ f p (Y p)) := by
  let Y₁ : Plane → ℝ := fun p => (Y p).1
  let Y₂ : Plane → ℝ := fun p => (Y p).2
  have hc₁ : HasCompactSupport Y₁ := hc.comp_left (g := Prod.fst) rfl
  have hc₂ : HasCompactSupport Y₂ := hc.comp_left (g := Prod.snd) rfl
  have hd₁ : ContDiff ℝ 1 Y₁ := contDiff_fst.comp hY
  have hd₂ : ContDiff ℝ 1 Y₂ := contDiff_snd.comp hY
  have hI (g : Plane → ℝ) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (v : Plane) :
      Integrable (fun p => f p * fderiv ℝ g p v) := by
    have hcont : Continuous (fun p => f p * fderiv ℝ g p v) :=
      hf.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact hcont.integrable_of_hasCompactSupport ((hs.fderiv_apply ℝ v).mul_left)
  have hpair (p : Plane) :
      fderiv ℝ f p (Y p) = Y₁ p * fderiv ℝ f p (1, 0) + Y₂ p * fderiv ℝ f p (0, 1) :=
    linear_components (fderiv ℝ f p) (Y p)
  simp only [divergence, mul_add, hpair]
  rw [integral_add (hI Y₁ hd₁ hc₁ _) (hI Y₂ hd₂ hc₂ _)]
  simp_rw [mul_comm (Y₁ _), mul_comm (Y₂ _)]
  rw [integral_add (pairing_integrable f Y₁ hf hd₁.continuous hc₁ _)
      (pairing_integrable f Y₂ hf hd₂.continuous hc₂ _),
    directional_ibp f Y₁ hf hd₁ hc₁ _, directional_ibp f Y₂ hf hd₂ hc₂ _]
  ring

/-- Compact chart flux only needs Lipschitz regularity on a ball containing the test support. -/
theorem compact_flux (f : Plane → ℝ) {K : ℝ≥0} {r : ℝ}
    (hf : LipschitzOnWith K f (ball 0 r))
    (Y : Plane → Plane) (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y)
    (hs : tsupport Y ⊆ ball 0 r) :
    (∫ p, f p * divergence Y p) = -(∫ p, fderiv ℝ f p (Y p)) := by
  obtain ⟨g, hg, he⟩ := hf.extend_real
  have hleft (p : Plane) : f p * divergence Y p = g p * divergence Y p := by
    by_cases hp : p ∈ tsupport Y
    · rw [he (hs hp)]
    · have hzero : Y =ᶠ[𝓝 p] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hp
      let Y₁ : Plane → ℝ := fun z => (Y z).1
      let Y₂ : Plane → ℝ := fun z => (Y z).2
      have h₁ : Y₁ =ᶠ[𝓝 p] (fun _ => 0) := hzero.mono fun _ h => congrArg Prod.fst h
      have h₂ : Y₂ =ᶠ[𝓝 p] (fun _ => 0) := hzero.mono fun _ h => congrArg Prod.snd h
      change f p * (fderiv ℝ Y₁ p (1, 0) + fderiv ℝ Y₂ p (0, 1)) =
        g p * (fderiv ℝ Y₁ p (1, 0) + fderiv ℝ Y₂ p (0, 1))
      simp [h₁.fderiv_eq, h₂.fderiv_eq]
  have hright (p : Plane) : fderiv ℝ f p (Y p) = fderiv ℝ g p (Y p) := by
    by_cases hp : p ∈ tsupport Y
    · rw [(eq_germ_on_ball he (hs hp)).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hp, map_zero, map_zero]
  simp_rw [hleft, hright]
  exact global_flux g hg Y hY hc

end Bolza.ThinBalancedCut.ChartWeakIdentity
