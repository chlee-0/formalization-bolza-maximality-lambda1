/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.YangYau.ComplexAtlasCharts
public import Bolza.ThinPartUniformizingAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.ComplexAtlasTransitions

open Filter Topology
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane
open ComplexAtlasCharts
open ThinPartUniformizingAction (nativeSL2)

local notation "IC" => 𝓘(ℂ, ℂ)

/-- Near any point of an overlap the actual lifted transition is one fixed positive Möbius map. -/
theorem branch_change_SL2 (X : Model.Surface) (z u : ℍ)
    (hu : X.projection u ∈ (surfaceBranch X z).source) :
    ∃ a : SL(2, ℝ), (fun v => surfaceBranch X z (X.projection v)) =ᶠ[𝓝 u] nativeSL2 a := by
  rw [surfaceBranch_source, Set.mem_preimage, ← X.projection_eq u,
    X.quotient.symm_apply_apply] at hu
  obtain ⟨g, hg⟩ := ThinPartAmbientCharts.branch_change_germ X.group X.disjoint z u hu
  obtain ⟨a, ha⟩ := X.orientation g
  refine ⟨a, ?_⟩
  filter_upwards [hg] with v hv
  rw [surfaceBranch_apply, ← X.projection_eq v, X.quotient.symm_apply_apply, ha]
  exact hv

theorem matrix_action_holomorphic (a : SL(2, ℝ)) :
    ContMDiff IC IC ω (nativeSL2 a) := by
  change ContMDiff IC IC ω (fun z : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ a • z)
  exact UpperHalfPlane.contMDiff_smul (by simp)

theorem branch_comp_holomorphic (X : Model.Surface) (z u : ℍ)
    (hu : X.projection u ∈ (surfaceBranch X z).source) :
    ContMDiffAt IC IC ω (fun v => surfaceBranch X z (X.projection v)) u := by
  obtain ⟨a, ha⟩ := branch_change_SL2 X z u hu
  exact (matrix_action_holomorphic a u).congr_of_eventuallyEq ha

theorem halfChart_symm_holomorphic {w : ℂ} (hw : w ∈ halfChart.target) :
    ContMDiffAt IC IC ω halfChart.symm w := by
  have ha : ContMDiffOn IC IC ω halfChart.symm halfChart.target := by
    unfold halfChart
    rw [UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_target]
    exact contMDiffOn_isOpenEmbedding_symm UpperHalfPlane.isOpenEmbedding_coe
  exact ha.contMDiffAt (halfChart.open_target.mem_nhds hw)

/-- The actual transition between two complex charts is holomorphic throughout its overlap. -/
theorem transition_holomorphic (X : Model.Surface) (z u : ℍ) :
    ContDiffOn ℂ ω ((chart X z).symm.trans (chart X u))
      ((chart X z).symm.trans (chart X u)).source := by
  intro w hw
  rw [OpenPartialHomeomorph.trans_source] at hw
  have hz : w ∈ halfChart.target := chart_target_subset X z hw.1
  have hu : X.projection (halfChart.symm w) ∈ (surfaceBranch X u).source := by
    have ht : (chart X z).symm w ∈ (chart X u).source := hw.2
    rwa [chart_symm_apply, chart_source] at ht
  have hf := (branch_comp_holomorphic X u (halfChart.symm w) hu).comp w
    (halfChart_symm_holomorphic hz)
  have hg := (UpperHalfPlane.contMDiff_coe (n := ω) _).comp w hf
  have he : ((chart X z).symm.trans (chart X u) : ℂ → ℂ) =
      fun v => (surfaceBranch X u (X.projection (halfChart.symm v)) : ℂ) := by
    funext v
    rw [OpenPartialHomeomorph.trans_apply, chart_apply, chart_symm_apply]
  rw [he]
  exact hg.contDiffAt.contDiffWithinAt

end Bolza.PaperSkeleton.YangYau.ComplexAtlasTransitions
