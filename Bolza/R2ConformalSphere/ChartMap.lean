/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.RemovableComparison
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Passage from complex manifold differentiability to analytic chart representatives. -/

@[expose] public section

set_option autoImplicit false

namespace Bolza.R2ConformalSphere.ChartMap

open Filter Set Topology
open scoped ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.RemovableComparison (chart_germ_iff)

local notation "IC" => 𝓘(ℂ)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold IC ω X] [IsManifold IC ω Y]

theorem analyticAt_chartMap {f : X → Y} {x : X}
    (hf : ∀ᶠ z in 𝓝 x, MDifferentiableAt IC IC f z) :
    AnalyticAt ℂ (fun w => chartAt ℂ (f x) (f ((chartAt ℂ x).symm w))) (chartAt ℂ x x) := by
  let e := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hy : f x ∈ d.source := mem_chart_source ℂ (f x)
  have hfx : MDifferentiableAt IC IC f x := mem_of_mem_nhds hf
  have hfc : ContinuousAt f x := hfx.continuousAt
  have hpre : ∀ᶠ z in 𝓝 x, f z ∈ d.source :=
    hfc.preimage_mem_nhds (d.open_source.mem_nhds hy)
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [e.open_target.mem_nhds (e.map_source hx),
    (e.tendsto_symm hx).eventually (hf.and hpre)] with w hw hfw
  have hh := (mdifferentiableAt_iff_of_mem_source (I := IC) (I' := IC)
    (x := x) (y := f x) (e.map_target hw) hfw.2).mp hfw.1
  have hd : DifferentiableAt ℂ (fun v => d (f (e.symm v))) (e (e.symm w)) := by
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
      Function.comp_def, id_eq, Set.range_id, differentiableWithinAt_univ] using hh.2
  rw [e.right_inv hw] at hd
  exact hd

theorem contMDiffAt_of_eventually_mdifferentiableAt {f : X → Y} {x : X}
    (hf : ∀ᶠ z in 𝓝 x, MDifferentiableAt IC IC f z) :
    ContMDiffAt IC IC ω f x := by
  have hfx : MDifferentiableAt IC IC f x := mem_of_mem_nhds hf
  exact (chart_germ_iff (chart_mem_atlas ℂ x) (chart_mem_atlas ℂ (f x))
    (mem_chart_source ℂ x) (mem_chart_source ℂ (f x))).mpr
    ⟨hfx.continuousAt, analyticAt_chartMap hf⟩

end Bolza.R2ConformalSphere.ChartMap
