/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.TheoryFirst.CompactConvolution
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Continuity of a native L² pairing under the affine translations of its second factor. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestTranslate

open MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open TheoryFirst.CompactConvolution (integrable_mul_of_memLp_two)

def translate (w z : ℍ) : ℍ := w.toSL2R⁻¹ • z

private theorem translate_preserving (w : ℍ) :
    MeasurePreserving (translate w) volume volume :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ w.toSL2R⁻¹) volume

private theorem continuous_translate (z : ℍ) : Continuous (fun w => translate w z) :=
  (UpperHalfPlane.continuous_toSL2R.inv).smul continuous_const

private theorem continuous_approximant {f : ℍ → ℂ} (hf : Integrable f)
    (G : BoundedContinuousFunction ℍ ℂ) :
    Continuous (fun w : ℍ => ∫ z : ℍ, f z * G (translate w z)) := by
  apply continuous_iff_continuousAt.2
  intro w
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖ * ‖G‖)
  · exact Eventually.of_forall fun v => hf.aestronglyMeasurable.mul
      (G.continuous.measurable.comp (translate_preserving v).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun v => ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (G.norm_coe_le_norm _) (norm_nonneg _)
  · exact hf.norm.mul_const _
  · exact ae_of_all _ fun z =>
      (continuous_const.mul (G.continuous.comp (continuous_translate z))).continuousAt

private theorem approximation_error {f e : ℍ → ℂ} (hf : MemLp f 2 volume)
    (he : MemLp e 2 volume) (w : ℍ) :
    ‖∫ z : ℍ, f z * e (translate w z)‖ ≤
      Real.sqrt (∫ z : ℍ, ‖f z‖ ^ 2) * Real.sqrt (∫ z : ℍ, ‖e z‖ ^ 2) := by
  have he' := he.comp_measurePreserving (translate_preserving w)
  have hi := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf : MemLp f (ENNReal.ofReal 2) volume)
    (by simpa using he' : MemLp (e ∘ translate w) (ENNReal.ofReal 2) volume)
  have hpres := (translate_preserving w).integral_comp
    (IsometryEquiv.constSMul (X := ℍ) w.toSL2R⁻¹).toHomeomorph.measurableEmbedding
    (fun z : ℍ => ‖e z‖ ^ 2)
  change (∫ z, ‖e (translate w z)‖ ^ 2) = _ at hpres
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul]
  simpa only [Function.comp_apply, Real.rpow_two, ← Real.sqrt_eq_rpow, hpres] using hi

private theorem integral_translate_sub {f g G : ℍ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hG : MemLp G 2 volume) (w : ℍ) :
    (∫ z : ℍ, f z * g (translate w z)) - (∫ z : ℍ, f z * G (translate w z)) =
      ∫ z : ℍ, f z * (g - G) (translate w z) := by
  have h₁ : Integrable (fun z : ℍ => f z * g (translate w z)) :=
    integrable_mul_of_memLp_two hf (hg.comp_measurePreserving (translate_preserving w))
  have h₂ : Integrable (fun z : ℍ => f z * G (translate w z)) :=
    integrable_mul_of_memLp_two hf (hG.comp_measurePreserving (translate_preserving w))
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [Pi.sub_apply, mul_sub]

private theorem exists_approximation {f g : ℍ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : BoundedContinuousFunction ℍ ℂ, ∀ w : ℍ,
      dist (∫ z : ℍ, f z * g (translate w z)) (∫ z : ℍ, f z * G (translate w z)) < ε := by
  let A := Real.sqrt (∫ z : ℍ, ‖f z‖ ^ 2)
  let δ := ε / (A + 1)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAp : 0 < A + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hAp
  have hg' : MemLp g (ENNReal.ofReal 2) volume := by simpa using hg
  obtain ⟨G, herr, hG⟩ := hg'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hδ)
  have hG' : MemLp (G : ℍ → ℂ) 2 volume := by simpa using hG
  have herr' : Real.sqrt (∫ z : ℍ, ‖(g - (G : ℍ → ℂ)) z‖ ^ 2) ≤ δ := by
    have hs := Real.sqrt_le_sqrt (by simpa only [Real.rpow_two, Pi.sub_apply] using herr :
      (∫ z : ℍ, ‖(g - (G : ℍ → ℂ)) z‖ ^ 2) ≤ δ^2)
    simpa only [Real.sqrt_sq hδ.le] using hs
  refine ⟨G, fun w => ?_⟩
  rw [dist_eq_norm, integral_translate_sub hf hg hG' w]
  calc
    _ ≤ A * Real.sqrt (∫ z : ℍ, ‖(g - (G : ℍ → ℂ)) z‖ ^ 2) := approximation_error hf (hg.sub hG') w
    _ ≤ A * δ := mul_le_mul_of_nonneg_left herr' hA
    _ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc, div_lt_iff₀ hAp]
      nlinarith

theorem continuous_integral_translate {f g : ℍ → ℂ} (hf : MemLp f 2 volume)
    (hfi : Integrable f) (hg : MemLp g 2 volume) :
    Continuous (fun w : ℍ => ∫ z : ℍ, f z * g (translate w z)) := by
  apply continuous_of_uniform_approx_of_continuous
  intro U hU
  obtain ⟨ε, hε, hU'⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨G, hG⟩ := exists_approximation hf hg hε
  exact ⟨_, continuous_approximant hfi G, fun w => hU' (hG w)⟩

end Bolza.SpectralTrace.ConvolutionLineTestTranslate
