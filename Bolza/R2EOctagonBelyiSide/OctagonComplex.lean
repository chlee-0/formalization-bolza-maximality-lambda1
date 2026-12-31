/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.OctagonTopology
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Bolza.WPNativeComplexCover

/-! Complex quotient charts built from the same local inverse branches as ThinPart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.OctagonComplex

open Topology
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.OctagonTopology
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartUniformizingAction

local notation "IC" => 𝓘(ℂ)

theorem matrix_action_analytic (g : SL(2, ℝ)) :
    ContMDiff IC IC ω (nativeSL2 g) := by
  change ContMDiff IC IC ω (fun z : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ g • z)
  exact UpperHalfPlane.contMDiff_smul (by simp)

theorem deck_analytic (g : octagonGroup) : ContMDiff IC IC ω (g : ℍ ≃ᵢ ℍ) := by
  obtain ⟨m, _, hm⟩ := g.property
  change ContMDiff IC IC ω (g : ℍ ≃ᵢ ℍ)
  rw [← hm]
  exact matrix_action_analytic m

def halfChart : OpenPartialHomeomorph ℍ ℂ :=
  UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph (fun z : ℍ => (z : ℂ))

private theorem halfChart_source : halfChart.source = Set.univ :=
  UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_source _

private theorem halfChart_symm_analytic {w : ℂ} (hw : w ∈ halfChart.target) :
    ContMDiffAt IC IC ω halfChart.symm w := by
  have han : ContMDiffOn IC IC ω halfChart.symm halfChart.target := by
    unfold halfChart
    rw [UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_target]
    exact contMDiffOn_isOpenEmbedding_symm UpperHalfPlane.isOpenEmbedding_coe
  exact han.contMDiffAt (halfChart.open_target.mem_nhds hw)

/-- Use the complex coordinate of the selected upstairs inverse branch. -/
def octagonChart (z : ℍ) : OpenPartialHomeomorph XOct ℂ :=
  (branch octagonGroup localDisjoint z).trans halfChart

private theorem octagonChart_apply (z : ℍ) (q : XOct) :
    octagonChart z q = (branch octagonGroup localDisjoint z q : ℂ) := by
  rw [octagonChart, OpenPartialHomeomorph.trans_apply, halfChart,
    UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_apply]

private theorem octagonChart_symm_apply (z : ℍ) (w : ℂ) :
    (octagonChart z).symm w = pOct (halfChart.symm w) := by
  rw [octagonChart, OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, branch_symm]

theorem octagonChart_source (z : ℍ) :
    (octagonChart z).source = (branch octagonGroup localDisjoint z).source := by
  rw [octagonChart, OpenPartialHomeomorph.trans_source, halfChart_source, Set.preimage_univ,
    Set.inter_univ]

private theorem octagonChart_cover (z : ℍ) : pOct z ∈ (octagonChart z).source := by
  rw [octagonChart_source]
  exact branch_source octagonGroup localDisjoint z

instance octagonChartedSpace : ChartedSpace ℂ XOct where
  atlas := {e | ∃ z : ℍ, e = octagonChart z}
  chartAt q := octagonChart q.out
  mem_chart_source q := by
    simpa only [ambientProjection, Quotient.out_eq] using octagonChart_cover q.out
  chart_mem_atlas q := ⟨q.out, rfl⟩

private theorem branch_comp_analytic (z u : ℍ) (hu : pOct u ∈
    (branch octagonGroup localDisjoint z).source) :
    ContMDiffAt IC IC ω (fun v => branch octagonGroup localDisjoint z (pOct v)) u := by
  obtain ⟨g, hg⟩ := branch_change_germ octagonGroup localDisjoint z u hu
  exact (deck_analytic g u).congr_of_eventuallyEq hg

theorem transition_analytic (z u : ℍ) :
    ContDiffOn ℂ ω ((octagonChart z).symm.trans (octagonChart u))
      ((octagonChart z).symm.trans (octagonChart u)).source := by
  intro w hw
  rw [OpenPartialHomeomorph.trans_source] at hw
  have htarget : w ∈ (octagonChart z).target := hw.1
  rw [octagonChart, OpenPartialHomeomorph.trans_target] at htarget
  have hz : w ∈ halfChart.target := htarget.1
  have hu : pOct (halfChart.symm w) ∈ (branch octagonGroup localDisjoint u).source := by
    have hu : (octagonChart z).symm w ∈ (octagonChart u).source := hw.2
    rwa [octagonChart_source, octagonChart_symm_apply] at hu
  have hf := (branch_comp_analytic u (halfChart.symm w) hu).comp w (halfChart_symm_analytic hz)
  have hg := (UpperHalfPlane.contMDiff_coe (n := ω) _).comp w hf
  have he : ((octagonChart z).symm.trans (octagonChart u) : ℂ → ℂ) =
      fun v => (branch octagonGroup localDisjoint u (pOct (halfChart.symm v)) : ℂ) := by
    funext v
    rw [OpenPartialHomeomorph.trans_apply, octagonChart_apply, octagonChart_symm_apply]
  rw [he]
  exact hg.contDiffAt.contDiffWithinAt

instance octagonComplexManifold : IsManifold IC ω XOct := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨z, rfl⟩ := he
  obtain ⟨u, rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
    using transition_analytic z u

theorem pOct_analytic : ContMDiff IC IC ω pOct := by
  intro z
  refine contMDiffAt_iff_target.mpr ⟨(ambientProjection_continuous _).continuousAt, ?_⟩
  have hz : pOct z ∈ (octagonChart (pOct z).out).source := mem_chart_source ℂ (pOct z)
  rw [octagonChart_source] at hz
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  change ContMDiffAt IC IC ω (octagonChart (pOct z).out ∘ pOct) z
  simpa only [Function.comp_def, octagonChart_apply] using
    (UpperHalfPlane.contMDiff_coe (n := ω) _).comp z (branch_comp_analytic _ z hz)

theorem inverseBranch_analytic (z : ℍ) :
    ContMDiffOn IC IC ω (branch octagonGroup localDisjoint z)
      (branch octagonGroup localDisjoint z).source := by
  intro q hq
  have hchart : octagonChart z ∈ atlas ℂ XOct := ⟨z, rfl⟩
  have hsource : q ∈ (octagonChart z).source := (octagonChart_source z).symm ▸ hq
  have hcoord : ContMDiffAt IC IC ω (octagonChart z) q := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := IC) (n := ω) hchart) hsource
  have hm : octagonChart z q ∈ halfChart.target := by
    rw [octagonChart, OpenPartialHomeomorph.trans_apply]
    apply halfChart.map_source
    rw [halfChart_source]
    exact Set.mem_univ _
  have hcomp := (halfChart_symm_analytic hm).comp q hcoord
  have he : (fun w => halfChart.symm (octagonChart z w)) =
      (branch octagonGroup localDisjoint z : XOct → ℍ) := by
    funext w
    rw [octagonChart_apply]
    exact UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv _
  change ContMDiffAt IC IC ω (fun w => halfChart.symm (octagonChart z w)) q at hcomp
  rw [he] at hcomp
  exact hcomp.contMDiffWithinAt

theorem pOct_complex_localDiffeomorph : IsLocalDiffeomorph IC IC ω pOct := by
  intro z
  exact WPNativeComplexCover.localDiffeomorph_of_actual_inverse pOct pOct_analytic
    (branch octagonGroup localDisjoint z) (inverseBranch_analytic z)
    (by
      rw [branch_symm]
      intro w _
      rfl) z
    (projection_localHomeomorph octagonGroup localDisjoint).self_mem_localInverseAt_target

end Bolza.R2EOctagonBelyiSide.OctagonComplex
