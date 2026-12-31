/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2ConformalSphere.ChartMap
import Bolza.R2ConformalSphere.PlaneInverse
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Lifting the analytic inverse in complex coordinates to a homeomorphism of curves. -/

@[expose] public section

set_option autoImplicit false

namespace Bolza.R2ConformalSphere.ManifoldInverse

open Filter Set Topology
open scoped ContDiff Manifold
open Bolza.R2EOctagonBelyiSide.RemovableComparison (chart_germ_iff)
open Bolza.R2ConformalSphere.ChartMap (analyticAt_chartMap)
open Bolza.R2ConformalSphere.PlaneInverse (analyticAt_symm)

local notation "IC" => 𝓘(ℂ)

theorem contMDiff_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold IC ω X] [IsManifold IC ω Y]
    (F : X ≃ₜ Y) (hf : MDifferentiable IC IC F) :
    ContMDiff IC IC ω F.symm := by
  intro y
  obtain ⟨x, rfl⟩ := F.surjective y
  let e := chartAt ℂ x
  let d := chartAt ℂ (F x)
  let E := (e.symm.trans F.toOpenPartialHomeomorph).trans d
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hy : F x ∈ d.source := mem_chart_source ℂ (F x)
  have hE : e x ∈ E.source := by
    change e x ∈ (e.symm.trans F.toOpenPartialHomeomorph).source ∩
      (e.symm.trans F.toOpenPartialHomeomorph) ⁻¹' d.source
    refine ⟨⟨e.map_source hx, mem_univ _⟩, ?_⟩
    change F (e.symm (e x)) ∈ d.source
    rwa [e.left_inv hx]
  have ha : AnalyticAt ℂ E (e x) := analyticAt_chartMap (Eventually.of_forall hf)
  have hinv := analyticAt_symm hE ha
  have hval : E (e x) = d (F x) := by
    change d (F (e.symm (e x))) = d (F x)
    rw [e.left_inv hx]
  rw [hval] at hinv
  have hx' : F.symm (F x) ∈ e.source := by simpa only [F.symm_apply_apply] using hx
  refine (chart_germ_iff (f := (F.symm : Y → X))
    (chart_mem_atlas ℂ (F x)) (chart_mem_atlas ℂ x) hy hx').mpr
    ⟨F.symm.continuous.continuousAt, ?_⟩
  change AnalyticAt ℂ (fun w => e (F.symm (d.symm w))) (d (F x))
  exact hinv

end Bolza.R2ConformalSphere.ManifoldInverse
