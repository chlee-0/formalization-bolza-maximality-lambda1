/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.PowerGerms
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The complex structure of the filled triangle quotient and its actual projections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.TriangleComplex

open Filter Topology Set
open scoped UpperHalfPlane Manifold ContDiff
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.TriangleCharts
open Bolza.R2EOctagonBelyiSide.PowerGerms
open Bolza.R2EOctagonBelyiSide.OctagonComplex
open Bolza.R2EOctagonBelyiSide.OctagonTopology (localDisjoint)
open ThinPartAmbientCharts (branch branch_section branch_source)

local notation "IC" => 𝓘(ℂ)

theorem transition_analytic {z u : ℍ} (P : PowerChartAt z) (Q : PowerChartAt u) :
    ContDiffOn ℂ ω (P.chart.symm.trans Q.chart) (P.chart.symm.trans Q.chart).source := by
  intro b hb
  by_cases hzero : b = 0
  · subst b
    have ha : AnalyticAt ℂ (P.chart.symm.trans Q.chart : ℂ → ℂ) 0 := by
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      · refine eventually_nhdsWithin_iff.mpr ?_
        have he : ∀ᶠ v : ℂ in 𝓝 (0 : ℂ), v ∈ (P.chart.symm.trans Q.chart).source :=
          (P.chart.symm.trans Q.chart).open_source.mem_nhds hb
        refine he.mono ?_
        intro b hmem hne
        exact (transition_analyticAt_nonzero P Q hmem
          (by simpa only [mem_compl_iff, mem_singleton_iff] using hne)).differentiableAt
      · exact (P.chart.symm.trans Q.chart).continuousAt hb
    exact ha.contDiffAt.contDiffWithinAt
  · exact (transition_analyticAt_nonzero P Q hb hzero).contDiffAt.contDiffWithinAt

instance triangleComplexManifold : IsManifold IC ω TriangleQuotient := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨z, rfl⟩ := he
  obtain ⟨u, rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
    using transition_analytic (powerChartAt z) (powerChartAt u)

theorem pTriangle_analytic : ContMDiff IC IC ω pTriangle := by
  intro z
  refine contMDiffAt_iff_target.mpr ⟨pTriangle_isOpenQuotientMap.continuous.continuousAt, ?_⟩
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  change ContMDiffAt IC IC ω ((powerChartAt (pTriangle z).out).chart ∘ pTriangle) z
  exact chart_projection_analytic _ z (mem_chart_source ℂ (pTriangle z))

theorem triangleMap_analytic : ContMDiff IC IC ω triangleMap := by
  intro x
  let z := x.out
  let v := branch octagonGroup localDisjoint z
  have hx : x ∈ v.source := by
    have hq : pOct z = x := Quotient.out_eq x
    exact hq ▸ branch_source octagonGroup localDisjoint z
  have hv : ContMDiffAt IC IC ω v x :=
    (inverseBranch_analytic z).contMDiffAt (v.open_source.mem_nhds hx)
  have ha := (pTriangle_analytic (v x)).comp x hv
  apply ha.congr_of_eventuallyEq
  filter_upwards [v.open_source.mem_nhds hx] with y hy
  change triangleMap y = pTriangle (v y)
  have hsection : pOct (v y) = y := branch_section octagonGroup localDisjoint z y hy
  exact (congrArg triangleMap hsection.symm).trans (triangleMap_pOct (v y))

end Bolza.R2EOctagonBelyiSide.TriangleComplex
