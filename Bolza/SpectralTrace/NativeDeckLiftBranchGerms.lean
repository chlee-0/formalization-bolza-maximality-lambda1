/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.NormalizedChart
public import Bolza.AnalyticAtlas
public import Bolza.BranchProjection

/-! The branch projection has a holomorphic inverse germ on each ordinary sheet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftBranchGerms

open Set Filter Topology GluedCurve CurveAtlas
open scoped ContDiff Manifold
open BranchProjection (branch branch_first branch_infinity branch_continuous)
open GlobalReciprocal (hyperelliptic)
open R2EOctagonBelyiSide.SphereComplex (finiteChart finiteChart_coe finiteChart_symm_apply)
open R2EOctagonBelyiSide.NormalizedChart (finiteChart_mem finiteChart_atlas)

local notation "IC" => 𝓘(ℂ)

theorem branch_graph_formula (a : Affine) (hy : a.val.2 ≠ 0)
    {p : Space} (hp : p ∈ (chart false (.graph a hy)).source) :
    branch p = ((chart false (.graph a hy) p) : OnePoint ℂ) := by
  rw [chart_source] at hp
  obtain ⟨b, hb, rfl⟩ := hp
  rw [branch_first, chart_apply, affine_at (.graph a hy) ⟨b, hb⟩] <;> rfl

theorem branch_graph_center (a : Affine) (hy : a.val.2 ≠ 0) :
    inclusion false a ∈ (chart false (.graph a hy)).source := by
  rw [chart_source]
  exact ⟨a, (UnbranchedChart.center_mem _ _ a.property hy).2, rfl⟩

theorem branch_analyticAt_nonfixed (p : Space) (hp : hyperelliptic p ≠ p) :
    ContMDiffAt IC IC ω branch p := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · have hy : a.val.2 ≠ 0 := fun h => hp ((HyperellipticQuotient.fixed_in_copy false a).mpr h)
    let d := chart false (.graph a hy)
    have ha : inclusion false a ∈ d.source := branch_graph_center a hy
    have hd : ContMDiffAt IC IC ω d (inclusion false a) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem false _)) ha
    have hw : d (inclusion false a) ∈ finiteChart.target := by
      simpa only [finiteChart_coe] using finiteChart.map_source (finiteChart_mem (d (inclusion false a)))
    have hf := contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := IC) (n := ω) finiteChart_atlas) hw
    apply (hf.comp (inclusion false a) hd).congr_of_eventuallyEq
    filter_upwards [d.open_source.mem_nhds ha] with q hq
    exact (branch_graph_formula a hy hq).trans (finiteChart_symm_apply _).symm
  · exact (hp HyperellipticQuotient.infinity_fixed).elim

theorem branch_right_inverse_germ (p : Space) (hp : hyperelliptic p ≠ p) :
    ∃ s : OnePoint ℂ → Space, s (branch p) = p ∧ ContMDiffAt IC IC ω s (branch p) ∧
      branch ∘ s =ᶠ[𝓝 (branch p)] id := by
  rcases point_cases p with ⟨a, rfl⟩ | rfl
  · have hy : a.val.2 ≠ 0 := fun h => hp ((HyperellipticQuotient.fixed_in_copy false a).mpr h)
    let d := chart false (.graph a hy)
    have ha : inclusion false a ∈ d.source := branch_graph_center a hy
    have hb := branch_graph_formula a hy ha
    have hf : branch (inclusion false a) ∈ finiteChart.source := by
      rw [hb]
      exact finiteChart_mem _
    have he : finiteChart (branch (inclusion false a)) = d (inclusion false a) := by
      rw [hb, finiteChart_coe]
    have hd : ContMDiffAt IC IC ω d.symm (d (inclusion false a)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem false _))
        (d.map_source ha)
    have hfin := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := IC) (n := ω) finiteChart_atlas) hf
    refine ⟨d.symm ∘ finiteChart, ?_, (he.symm ▸ hd).comp _ hfin, ?_⟩
    · change d.symm (finiteChart (branch (inclusion false a))) = inclusion false a
      rw [he, d.left_inv ha]
    · have hn : ∀ᶠ w in 𝓝 (branch (inclusion false a)), finiteChart w ∈ d.target :=
        hfin.continuousAt.preimage_mem_nhds (by rw [he]; exact d.open_target.mem_nhds (d.map_source ha))
      filter_upwards [hn, finiteChart.open_source.mem_nhds hf] with w hw hw'
      change branch (d.symm (finiteChart w)) = w
      rw [branch_graph_formula a hy (d.map_target hw), d.right_inv hw]
      exact (finiteChart_symm_apply _).symm.trans (finiteChart.left_inv hw')
  · exact (hp HyperellipticQuotient.infinity_fixed).elim

end Bolza.SpectralTrace.NativeDeckLiftBranchGerms
