/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.YangYau.ComplexAtlasTransitions
public import Bolza.PaperSkeleton.YangYau.ComplexAtlasMetric
public import Bolza.PaperSkeleton.YangYau.ComplexAtlasRealCompatibility
import Bolza.WPNativeComplexCover

/-!
# The complex structure of the supplied half-plane quotient

This supplies the complex surface for the Yang–Yau argument.
The surface already has a hyperbolic metric. The charts use its actual
half-plane projection, and the inverse-chart metric is proved using its
installed pullback law.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.YangYau.ComplexAtlas

open Topology
open scoped ContDiff Manifold UpperHalfPlane
open ComplexAtlasCharts ComplexAtlasTransitions

local notation "IC" => 𝓘(ℂ, ℂ)

/-- The selected complex atlas uses the topology already carried by the supplied surface. -/
def chartedSpace (X : Model.Surface) : ChartedSpace ℂ X.carrier where
  atlas := {e | ∃ z : ℍ, e = chart X z}
  chartAt q := chart X (ComplexAtlasCharts.representative X q)
  mem_chart_source q := by
    simpa only [projection_representative] using
      chart_cover X (ComplexAtlasCharts.representative X q)
  chart_mem_atlas q := ⟨ComplexAtlasCharts.representative X q, rfl⟩

/-- Every supplied oriented hyperbolic quotient has a one-complex-dimensional atlas. -/
theorem complex_manifold (X : Model.Surface) :
    letI := chartedSpace X
    IsManifold IC ω X.carrier := by
  letI := chartedSpace X
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change ∃ z : ℍ, e = chart X z at he
  change ∃ u : ℍ, e' = chart X u at he'
  obtain ⟨z, rfl⟩ := he
  obtain ⟨u, rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
    using transition_holomorphic X z u

theorem chart_mem_maximalAtlas (X : Model.Surface) (z : ℍ) :
    letI := chartedSpace X
    chart X z ∈ IsManifold.maximalAtlas IC ω X.carrier := by
  letI := chartedSpace X
  letI := complex_manifold X
  have hz : chart X z ∈ atlas ℂ X.carrier := by
    change ∃ u : ℍ, chart X z = chart X u
    exact ⟨z, rfl⟩
  exact IsManifold.subset_maximalAtlas (I := IC) (n := ω) hz

/-- Holomorphicity of the same projection used in the installed metric law. -/
theorem projection_holomorphic (X : Model.Surface) :
    letI := chartedSpace X
    ContMDiff IC IC ω X.projection := by
  letI := chartedSpace X
  letI := complex_manifold X
  have hproj : Continuous X.projection := X.localDiffeo.contMDiff.continuous
  intro z
  refine contMDiffAt_iff_target.mpr ⟨hproj.continuousAt, ?_⟩
  have hz : X.projection z ∈
      (chart X (ComplexAtlasCharts.representative X (X.projection z))).source :=
    mem_chart_source ℂ (X.projection z)
  rw [chart_source] at hz
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  change ContMDiffAt IC IC ω
    (chart X (ComplexAtlasCharts.representative X (X.projection z)) ∘ X.projection) z
  simpa only [Function.comp_def, chart_apply] using
    (UpperHalfPlane.contMDiff_coe (n := ω) _).comp z (branch_comp_holomorphic X _ z hz)

theorem surfaceBranch_holomorphic (X : Model.Surface) (z : ℍ) :
    letI := chartedSpace X
    ContMDiffOn IC IC ω (surfaceBranch X z) (surfaceBranch X z).source := by
  letI := chartedSpace X
  letI := complex_manifold X
  intro q hq
  have hsource : q ∈ (chart X z).source := by rwa [chart_source]
  have hcoord : ContMDiffAt IC IC ω (chart X z) q :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas X z) hsource
  have hm : chart X z q ∈ halfChart.target := chart_target_subset X z ((chart X z).map_source hsource)
  have hcomp := (halfChart_symm_holomorphic hm).comp q hcoord
  have he : (fun w => halfChart.symm (chart X z w)) =
      (surfaceBranch X z : X.carrier → ℍ) := by
    funext w
    rw [chart_apply]
    exact UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv _
  change ContMDiffAt IC IC ω (fun w => halfChart.symm (chart X z w)) q at hcomp
  rw [he] at hcomp
  exact hcomp.contMDiffWithinAt

/-- The supplied half-plane projection is locally biholomorphic in the constructed atlas. -/
theorem projection_localDiffeomorph (X : Model.Surface) :
    letI := chartedSpace X
    IsLocalDiffeomorph IC IC ω X.projection := by
  letI := chartedSpace X
  letI := complex_manifold X
  intro z
  have hz : z ∈ (surfaceBranch X z).target := by
    rw [surfaceBranch_target]
    exact
      (ThinPartAmbientCharts.projection_localHomeomorph X.group X.disjoint).self_mem_localInverseAt_target
  exact WPNativeComplexCover.localDiffeomorph_of_actual_inverse X.projection
    (projection_holomorphic X) (surfaceBranch X z) (surfaceBranch_holomorphic X z)
    (by rw [surfaceBranch_symm]; intro w _; rfl) z hz

end Bolza.PaperSkeleton.YangYau.ComplexAtlas
