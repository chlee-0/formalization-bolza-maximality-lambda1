/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.AnalyticAtlas
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

@[expose] public section
noncomputable section
namespace Bolza.AtlasTrial
open Complex Topology
open scoped ContDiff Topology Manifold
open GluedCurve CurveAtlas

/-- Compactness and the actual complex chart coverage give second countability. -/
theorem second_countable : SecondCountableTopology Space :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ Space

attribute [instance] second_countable

theorem root_index (r : ℂ) (hr : r ^ 4 = 1) : ∃ i : Fin 4, r = FiniteTrial.root i := by
  have hp : r ^ 5 - r = 0 := by linear_combination r * hr
  rcases FiniteBranch.branch_values r hp with h | h | h | h | h
  · subst r; norm_num at hr
  · exact ⟨0, by simpa [FiniteTrial.root] using h⟩
  · exact ⟨1, by simpa [FiniteTrial.root] using h⟩
  · exact ⟨2, by simpa [FiniteTrial.root] using h⟩
  · exact ⟨3, by simpa [FiniteTrial.root] using h⟩

variable {J : Type*} (s : Finset J) (coef : J → ℝ) (a b : J → ℕ) (c : J → Fin 2)

theorem expression_away (k : Kind) (z : ℂ) (hz : z ∈ parameters k)
    (hy : (parameter k z).2 ≠ 0) :
    ContDiffAt ℝ ω (fun w => BranchChart.affineTrial s coef a b c (parameter k w)) z := by
  have hp : (parameter k z).1 ^ 5 - (parameter k z).1 ≠ 0 := by
    rw [← parameter_on_curve k z hz]
    exact pow_ne_zero 2 hy
  have hs : ContDiffAt ℝ ω (fun w => (parameter k w).1) z :=
    contDiffAt_fst.comp z ((analytic_parameter k z hz).restrict_scalars ℝ)
  exact ContDiffAt.comp (g := fun x : ℂ => BranchChart.affineTrial s coef a b c (x, 0))
    (f := fun w => (parameter k w).1) z
    (UnbranchedTrial.smooth_base_trial s coef a b c _ hp) hs

/-- All actual parameter points, including every branch origin, are covered. -/
theorem expression_analytic (k : Kind) (z : ℂ) (hz : z ∈ parameters k) :
    ContDiffAt ℝ ω (fun w => BranchChart.affineTrial s coef a b c (parameter k w)) z := by
  cases k with
  | zero =>
    by_cases hz0 : z = 0
    · subst z; exact BranchChart.analytic_trial_in_chart s coef a b c
    · apply expression_away s coef a b c .zero z hz
      exact mul_ne_zero (mul_ne_zero I_ne_zero hz0) (BranchChart.unitRoot_nonzero _)
  | root r hr =>
    by_cases hz0 : z = 0
    · subst z
      obtain ⟨i, rfl⟩ := root_index r hr
      exact FiniteTrial.smooth_trial i s coef a b c
    · apply expression_away s coef a b c (.root r hr) z hz
      exact mul_ne_zero (mul_ne_zero (by norm_num) hz0) (FiniteBranch.unitRoot_nonzero _ _)
  | graph p hy => exact UnbranchedTrial.smooth_trial_in_chart s coef a b c p.val.2 z hz

/-- The descended global trial is real analytic in every chart on its whole target. -/
theorem global_in_charts (i : Bool) (k : Kind) (z : ℂ) (hz : z ∈ parameters k) :
    ContDiffAt ℝ ω (fun w => GlobalTrial.trial s coef a b c ((chart i k).symm w)) z := by
  apply (expression_analytic s coef a b c k z hz).congr_of_eventuallyEq
  filter_upwards [(parameters k).isOpen.mem_nhds hz] with w hw
  exact trial_in_chart s coef a b c i k w hw

/-- The same actual atlas is real analytic on the real model underlying C. -/
theorem real_manifold : IsManifold 𝓘(ℝ, ℂ) ω Space := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i, k, rfl⟩ := he
  obtain ⟨j, l, rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
    using (AnalyticAtlas.transition_analytic i j k l).restrict_scalars ℝ

attribute [instance] real_manifold

/-- Global manifold regularity of the constructed finite invariant trial. -/
theorem global_analytic : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ω (GlobalTrial.trial s coef a b c) := by
  apply contMDiff_iff.mpr
  refine ⟨GlobalTrial.continuous_trial s coef a b c, ?_⟩
  intro x y
  have he : chartAt ℂ x ∈ atlasSet := chart_mem_atlas ℂ x
  obtain ⟨i, k, he⟩ := he
  have hg : ContDiffOn ℝ ω (fun w => GlobalTrial.trial s coef a b c ((chart i k).symm w))
      (chart i k).target := by
    intro z hz
    rw [chart_target] at hz
    exact (global_in_charts s coef a b c i k z hz).contDiffWithinAt
  have hrefl : (OpenPartialHomeomorph.refl ℝ : ℝ → ℝ) = id := rfl
  simpa only [extChartAt_coe, extChartAt_coe_symm, extChartAt_source, extChartAt_target,
    chartAt_self_eq, OpenPartialHomeomorph.refl_source, hrefl,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
    Set.preimage_univ, he, id_eq, Function.comp_def] using hg

/-- Nonconstant descended trial on a compact Hausdorff, second countable complex
analytic curve, including real analyticity in its actual infinity chart. -/
theorem model :
    IsManifold 𝓘(ℂ, ℂ) ω Space ∧ SecondCountableTopology Space ∧
    ContDiffAt ℝ ω (fun w =>
      GlobalTrial.trial Finset.univ (fun _ : Fin 2 => 1) (fun _ => 0) (fun _ => 0)
        (fun j => j) ((chart true .zero).symm w)) 0 ∧
    (let f := GlobalTrial.trial Finset.univ (fun _ : Fin 2 => 1)
      (fun _ => 0) (fun _ => 0) (fun j => j);
      f infinity = 1 ∧ ∃ p : Affine, p.val.1 = 4 ∧ f (inclusion false p) = 409 / 289) := by
  exact ⟨AnalyticAtlas.analytic_manifold, second_countable,
    global_in_charts _ _ _ _ _ true .zero 0 BranchChart.zero_in_domain, GlobalTrial.model⟩

end Bolza.AtlasTrial
