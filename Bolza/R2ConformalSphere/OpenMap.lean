/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2ConformalSphere.ChartMap
import Mathlib.Analysis.Complex.OpenMapping

/-! The local open mapping theorem in the charts of a complex curve. -/

@[expose] public section

set_option autoImplicit false

namespace Bolza.R2ConformalSphere.OpenMap

open Filter Function Set Topology
open scoped ContDiff Manifold
open Bolza.R2ConformalSphere.ChartMap (analyticAt_chartMap)

local notation "IC" => 𝓘(ℂ)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold IC ω X] [IsManifold IC ω Y]

private theorem chartMap_not_eventually_constant {f : X → Y} (hf : Continuous f)
    (hi : Injective f) (x : X) :
    ¬ ∀ᶠ w in 𝓝 (chartAt ℂ x x),
      chartAt ℂ (f x) (f ((chartAt ℂ x).symm w)) = chartAt ℂ (f x) (f x) := by
  let e := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hy : f x ∈ d.source := mem_chart_source ℂ (f x)
  have hpre : ∀ᶠ z in 𝓝 x, f z ∈ d.source :=
    hf.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hy)
  intro hc
  have hw : ∀ᶠ w in 𝓝 (e x), w = e x := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),
      (e.tendsto_symm hx).eventually hpre, hc] with w hwt hwd hwe
    have h : e.symm w = x := hi (d.injOn hwd hy hwe)
    exact (e.right_inv hwt).symm.trans (congrArg e h)
  letI puncturedNontrivial : NeBot (𝓝[≠] (e x)) := NormedField.nhdsNE_neBot (e x)
  have hne : ∀ᶠ w in 𝓝[≠] (e x), w ≠ e x := self_mem_nhdsWithin
  obtain ⟨w, hwe, hwn⟩ := ((hw.filter_mono nhdsWithin_le_nhds).and hne).exists
  exact hwn hwe

/-- A holomorphic injection between complex curves is open. -/
theorem isOpenMap_of_mdifferentiable_injective {f : X → Y}
    (hf : MDifferentiable IC IC f) (hi : Injective f) : IsOpenMap f := by
  refine isOpenMap_iff_nhds_le.mpr fun x => ?_
  let e := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hy : f x ∈ d.source := mem_chart_source ℂ (f x)
  have ha : AnalyticAt ℂ (d ∘ f ∘ e.symm) (e x) :=
    analyticAt_chartMap (Eventually.of_forall hf)
  have hval : (d ∘ f ∘ e.symm) (e x) = d (f x) := by
    rw [Function.comp_apply, Function.comp_apply, e.left_inv hx]
  have hnc : ¬ ∀ᶠ w in 𝓝 (e x), (d ∘ f ∘ e.symm) w = (d ∘ f ∘ e.symm) (e x) := by
    rw [hval]
    exact chartMap_not_eventually_constant hf.continuous hi x
  have hg : 𝓝 (d (f x)) ≤ map d (map f (𝓝 x)) := by
    have h := ha.eventually_constant_or_nhds_le_map_nhds.resolve_left hnc
    rwa [hval, ← map_map, ← map_map, e.symm_map_nhds_eq hx] at h
  have hinv : (d.symm ∘ d) ∘ f =ᶠ[𝓝 x] f := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds hy)] with z hz
    exact d.left_inv hz
  calc
    𝓝 (f x) = map d.symm (𝓝 (d (f x))) := (d.symm_map_nhds_eq hy).symm
    _ ≤ map d.symm (map d (map f (𝓝 x))) := map_mono hg
    _ = map f (𝓝 x) := by rw [map_map, map_map, map_congr hinv]

end Bolza.R2ConformalSphere.OpenMap
