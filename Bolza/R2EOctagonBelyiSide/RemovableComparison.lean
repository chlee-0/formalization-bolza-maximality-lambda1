/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Removable singularities for continuous maps in complex manifold charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.RemovableComparison

open Set Filter Topology
open scoped ContDiff Manifold

local notation "IC" => 𝓘(ℂ)

theorem chart_germ_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [IsManifold IC ω X] [IsManifold IC ω Y]
    {f : X → Y} {x : X} {e : OpenPartialHomeomorph X ℂ} {d : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ atlas ℂ X) (hd : d ∈ atlas ℂ Y) (hx : x ∈ e.source) (hy : f x ∈ d.source) :
    ContMDiffAt IC IC ω f x ↔ ContinuousAt f x ∧
      AnalyticAt ℂ (fun w => d (f (e.symm w))) (e x) := by
  rw [contMDiffAt_iff_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := IC) (n := ω) he)
    (IsManifold.subset_maximalAtlas (I := IC) (n := ω) hd) hx hy]
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Function.comp_id,
    Function.id_comp, Function.comp_def, id_eq, contDiffWithinAt_univ]
  exact and_congr_right (fun _ => ⟨ContDiffAt.analyticAt, AnalyticAt.contDiffAt⟩)

theorem contMDiff_of_finite_exceptional {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold IC ω X] [IsManifold IC ω Y] {f : X → Y} (hc : Continuous f)
    {D : Set X} (hD : D.Finite) (ha : ∀ x ∉ D, ContMDiffAt IC IC ω f x) :
    ContMDiff IC IC ω f := by
  intro x
  let e := chartAt ℂ x
  let d := chartAt ℂ (f x)
  let g : ℂ → ℂ := fun w => d (f (e.symm w))
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hy : f x ∈ d.source := mem_chart_source ℂ (f x)
  have hex : e x ∈ e.target := e.map_source hx
  have hei : e.symm (e x) = x := e.left_inv hx
  have hec : ContinuousAt e.symm (e x) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hex)
  have hfc : ContinuousAt (f ∘ e.symm) (e x) := hc.continuousAt.comp hec
  have hdc : ContinuousAt d ((f ∘ e.symm) (e x)) := by
    change ContinuousAt d (f (e.symm (e x)))
    rw [hei]
    exact d.continuousOn.continuousAt (d.open_source.mem_nhds hy)
  have hg : ContinuousAt g (e x) := hdc.comp hfc
  have hn : (D \ {x})ᶜ ∈ 𝓝 x :=
    hD.sdiff.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  have hne : ∀ᶠ w in 𝓝[≠] e x, w ≠ e x := self_mem_nhdsWithin
  have htarget : ∀ᶠ w in 𝓝[≠] e x, w ∈ e.target :=
    nhdsWithin_le_nhds (e.open_target.mem_nhds hex)
  have hpre : e.symm ⁻¹' (D \ {x})ᶜ ∈ 𝓝 (e x) :=
    hec.preimage_mem_nhds (by rw [hei]; exact hn)
  have hD' : ∀ᶠ w in 𝓝[≠] e x, e.symm w ∉ D \ {x} := by
    change e.symm ⁻¹' (D \ {x})ᶜ ∈ 𝓝[≠] e x
    exact nhdsWithin_le_nhds hpre
  have hds : ∀ᶠ w in 𝓝[≠] e x, f (e.symm w) ∈ d.source :=
    nhdsWithin_le_nhds (hfc.preimage_mem_nhds (by
      change d.source ∈ 𝓝 (f (e.symm (e x)))
      rw [hei]
      exact d.open_source.mem_nhds hy))
  have hdiff : ∀ᶠ w in 𝓝[≠] e x, DifferentiableAt ℂ g w := by
    filter_upwards [hne, htarget, hD', hds] with w hw hwt hwD hwd
    have hwx : e.symm w ≠ x := by
      intro he
      exact hw ((e.right_inv hwt).symm.trans (congrArg e he))
    have hreg : e.symm w ∉ D := fun h => hwD ⟨h, hwx⟩
    have h := ((chart_germ_iff (chart_mem_atlas ℂ x) (chart_mem_atlas ℂ (f x))
      (e.map_target hwt) hwd).mp (ha _ hreg)).2
    change AnalyticAt ℂ g (e (e.symm w)) at h
    rw [e.right_inv hwt] at h
    exact h.differentiableAt
  exact (chart_germ_iff (chart_mem_atlas ℂ x) (chart_mem_atlas ℂ (f x)) hx hy).mpr
    ⟨hc.continuousAt, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff hg⟩

/-- A continuous comparison is holomorphic at an ordinary point where the target projection
has a holomorphic left inverse germ. -/
theorem contMDiffAt_of_left_inverse_germ {X Y B : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y] [ChartedSpace ℂ B]
    {f : X → Y} {p : X → B} {q : Y → B} {x : X} {s : B → Y}
    (hf : ContinuousAt f x) (hp : ContMDiffAt IC IC ω p x)
    (he : q ∘ f = p) (hs : ContMDiffAt IC IC ω s (q (f x)))
    (hi : (s ∘ q) =ᶠ[𝓝 (f x)] id) : ContMDiffAt IC IC ω f x := by
  have hx : q (f x) = p x := congrFun he x
  rw [hx] at hs
  apply (hs.comp x hp).congr_of_eventuallyEq
  have h := hi.comp_tendsto hf
  filter_upwards [h] with z hz
  change s (q (f z)) = f z at hz
  exact (hz.symm).trans (congrArg s (congrFun he z))

end Bolza.R2EOctagonBelyiSide.RemovableComparison
