/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.NormalizedMap
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The finite sphere coordinate and the powered triangle coordinate give inverse holomorphic germs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.NormalizedChart

open Filter Metric Set Topology
open scoped ContDiff Manifold UpperHalfPlane
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.NormalizedMap
open Bolza.R2EOctagonBelyiSide.SphereComplex
open Bolza.R2EOctagonBelyiSide.TriangleCharts
open Bolza.R2EOctagonBelyiSide.LocalPower (powerCoordinate)

local notation "IC" => 𝓘(ℂ)

theorem finiteChart_mem (m : ℂ) : (m : OnePoint ℂ) ∈ finiteChart.source := by
  rw [finiteChart_source]
  exact OnePoint.coe_ne_infty m

theorem finiteChart_atlas : finiteChart ∈ atlas ℂ (OnePoint ℂ) := by
  change finiteChart ∈ ({finiteChart, infinityChart} : Set _)
  simp

theorem powerChart_atlas (z : ℍ) : (powerChartAt z).chart ∈ atlas ℂ TriangleQuotient :=
  ⟨z, rfl⟩

theorem powerChart_zero (z : ℍ) : (powerChartAt z).chart (pTriangle z) = 0 := by
  have hzero : ThinPartCayleySchwarz.toDisk z (z : ℂ) = 0 := by
    simp [ThinPartCayleySchwarz.toDisk]
  have hz : z ∈ PowerDisk.upstairsDisk z (powerChartAt z).radius := by
    change ThinPartCayleySchwarz.toDisk z (z : ℂ) ∈ ball 0 (powerChartAt z).radius
    rw [hzero]
    exact mem_ball_self (powerChartAt z).radius_pos
  rw [(powerChartAt z).chart_projection z hz, powerCoordinate, hzero,
    zero_pow (powerChartAt z).degree_pos.ne']

/-- The sphere coordinate translated to a finite marked value, expressed in the power chart. -/
def inverseCoordinate (N : Normalization) (z : ℍ) (m : ℂ) (w : ℂ) : ℂ :=
  (powerChartAt z).chart (N.map.symm ((m + w : ℂ) : OnePoint ℂ))

def forwardCoordinate (N : Normalization) (z : ℍ) (m : ℂ) (v : ℂ) : ℂ :=
  finiteChart (N.map ((powerChartAt z).chart.symm v)) - m

theorem inverseCoordinate_point (N : Normalization) (z : ℍ) (m : ℂ)
    (hm : N.map (pTriangle z) = (m : OnePoint ℂ)) :
    N.map.symm (m : OnePoint ℂ) = pTriangle z :=
  (congrArg N.map.symm hm).symm.trans (N.map.symm_apply_apply _)

theorem inverseCoordinate_zero (N : Normalization) (z : ℍ) (m : ℂ)
    (hm : N.map (pTriangle z) = (m : OnePoint ℂ)) : inverseCoordinate N z m 0 = 0 := by
  rw [inverseCoordinate, add_zero, inverseCoordinate_point N z m hm, powerChart_zero]

theorem inverseCoordinate_source (N : Normalization) (z : ℍ) (m : ℂ)
    (hm : N.map (pTriangle z) = (m : OnePoint ℂ)) :
    ∀ᶠ w : ℂ in 𝓝 0, N.map.symm ((m + w : ℂ) : OnePoint ℂ) ∈ (powerChartAt z).chart.source := by
  have hc : Continuous (fun w : ℂ => N.map.symm ((m + w : ℂ) : OnePoint ℂ)) :=
    N.map.symm.continuous.comp (OnePoint.continuous_coe.comp (continuous_const.add continuous_id))
  apply hc.continuousAt.preimage_mem_nhds
  simp only [add_zero, inverseCoordinate_point N z m hm]
  exact (powerChartAt z).chart.open_source.mem_nhds (powerChartAt z).center_mem_source

private theorem chart_expression_analytic
    {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace ℂ M] [ChartedSpace ℂ M'] [IsManifold IC ω M] [IsManifold IC ω M']
    (F : Diffeomorph IC IC M M' ω) (e : OpenPartialHomeomorph M ℂ)
    (d : OpenPartialHomeomorph M' ℂ) (he : e ∈ atlas ℂ M) (hd : d ∈ atlas ℂ M')
    (x : M) (hx : x ∈ e.source) (hy : F x ∈ d.source) :
    AnalyticAt ℂ (fun w : ℂ => d (F (e.symm w))) (e x) := by
  have ha := (contMDiffAt_iff_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := IC) (n := ω) he)
    (IsManifold.subset_maximalAtlas (I := IC) (n := ω) hd) hx hy).mp
    (F.contMDiff_toFun x)
  have hc : ContDiffAt ℂ ω (fun w : ℂ => d (F (e.symm w))) (e x) := by
    simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      Function.comp_id, Function.id_comp, Function.comp_def, id_eq, contDiffWithinAt_univ]
      using ha.2
  exact hc.analyticAt

theorem inverseCoordinate_analytic (N : Normalization) (z : ℍ) (m : ℂ)
    (hm : N.map (pTriangle z) = (m : OnePoint ℂ)) :
    AnalyticAt ℂ (inverseCoordinate N z m) 0 := by
  have hs : N.map.symm (m : OnePoint ℂ) ∈ (powerChartAt z).chart.source := by
    rw [inverseCoordinate_point N z m hm]
    exact (powerChartAt z).center_mem_source
  have h := chart_expression_analytic N.map.symm finiteChart (powerChartAt z).chart
    finiteChart_atlas (powerChart_atlas z) (m : OnePoint ℂ) (finiteChart_mem m) hs
  simp only [finiteChart_symm_apply, finiteChart_coe] at h
  have ht : AnalyticAt ℂ (fun w : ℂ => m + w) 0 := analyticAt_const.add analyticAt_id
  exact h.comp_of_eq ht (add_zero m)

theorem forwardCoordinate_analytic (N : Normalization) (z : ℍ) (m : ℂ)
    (hm : N.map (pTriangle z) = (m : OnePoint ℂ)) :
    AnalyticAt ℂ (forwardCoordinate N z m) 0 := by
  have hs : N.map (pTriangle z) ∈ finiteChart.source := by
    rw [hm]
    exact finiteChart_mem m
  have h := chart_expression_analytic N.map (powerChartAt z).chart finiteChart
    (powerChart_atlas z) finiteChart_atlas (pTriangle z) (powerChartAt z).center_mem_source hs
  rw [powerChart_zero z] at h
  exact h.sub analyticAt_const

theorem inverseCoordinate_deriv_ne_zero (N : Normalization) (z : ℍ) (m : ℂ)
    (hm : N.map (pTriangle z) = (m : OnePoint ℂ)) :
    deriv (inverseCoordinate N z m) 0 ≠ 0 := by
  let f := inverseCoordinate N z m
  let g := forwardCoordinate N z m
  have hf : HasDerivAt f (deriv f 0) 0 :=
    (inverseCoordinate_analytic N z m hm).differentiableAt.hasDerivAt
  have hg : HasDerivAt g (deriv g 0) (f 0) := by
    change HasDerivAt g (deriv g 0) (inverseCoordinate N z m 0)
    rw [inverseCoordinate_zero N z m hm]
    exact (forwardCoordinate_analytic N z m hm).differentiableAt.hasDerivAt
  have hcomp : (g ∘ f) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [inverseCoordinate_source N z m hm] with w hw
    change finiteChart (N.map ((powerChartAt z).chart.symm
      ((powerChartAt z).chart (N.map.symm ((m + w : ℂ) : OnePoint ℂ))))) - m = w
    rw [(powerChartAt z).chart.left_inv hw, N.map.apply_symm_apply, finiteChart_coe,
      add_sub_cancel_left]
  have hder : deriv g 0 * deriv f 0 = 1 :=
    (hg.comp 0 hf).deriv.symm.trans (hcomp.deriv_eq.trans (hasDerivAt_id (0 : ℂ)).deriv)
  intro he
  rw [he, mul_zero] at hder
  exact zero_ne_one hder

end Bolza.R2EOctagonBelyiSide.NormalizedChart
