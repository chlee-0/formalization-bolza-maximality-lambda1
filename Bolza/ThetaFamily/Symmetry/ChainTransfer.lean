/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.AtlasMetric.ChainMetric
import Bolza.ThetaFamily.OrbitSurface.PathSubdivision

@[expose] public section

namespace Bolza.ThetaFamily.Symmetry.ChainTransfer

open scoped UpperHalfPlane unitInterval
open Filter Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.Chain
open ThetaFamily.AtlasMetric.ChainCharts
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainMetric

universe u v u' v'
variable {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : MobiusAtlas.{u, v} X} {B : MobiusAtlas.{u', v'} Y}

/-- Near each point the map is an ambient hyperbolic isometry in some pair
of charts. The isometry may reverse orientation. -/
def LocallyChartIsometric (A : MobiusAtlas.{u, v} X) (B : MobiusAtlas.{u', v'} Y)
    (f : X → Y) : Prop :=
  ∀ x, ∃ (i : A.ι) (j : B.ι) (e : ℍ ≃ᵢ ℍ),
    x ∈ A.dom i ∧ f x ∈ B.dom j ∧
      ∀ᶠ y in 𝓝 x, B.chart j (f y) = e (A.chart i y)

private theorem locallyChartIsometric_symm (f : X ≃ₜ Y)
    (hf : LocallyChartIsometric A B f) : LocallyChartIsometric B A f.symm := by
  intro y
  obtain ⟨i, j, e, hi, hj, he⟩ := hf (f.symm y)
  refine ⟨j, i, e.symm, by simpa only [f.apply_symm_apply] using hj, hi, ?_⟩
  have h := f.symm.continuous.continuousAt.eventually he
  filter_upwards [h] with z hz
  simpa only [f.apply_symm_apply, e.symm_apply_apply] using
    (congrArg e.symm hz).symm

variable [ConnectedSpace X] [ConnectedSpace Y] [T2Space X] [T2Space Y]

private theorem exists_chainDist_neighborhood {f : X → Y} (hc : Continuous f)
    (hf : LocallyChartIsometric A B f) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, chainDist B (f p) (f q) = chainDist A p q := by
  obtain ⟨i, j, e, hi, hj, he⟩ := hf x
  obtain ⟨R, hR, hAi⟩ := exists_chartClosedBall A i hi
  obtain ⟨S, hS, hBj⟩ := exists_chartClosedBall B j hj
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp he
  let U₁ := chartPreimage A i (ball (A.chart i x) (R / 4))
  let U₂ := chartPreimage B j (ball (B.chart j (f x)) (S / 4))
  refine ⟨(V ∩ U₁) ∩ f ⁻¹' U₂, ?_, ?_, ?_⟩
  · exact (hVo.inter (isOpen_chartPreimage A i isOpen_ball)).inter
      ((isOpen_chartPreimage B j isOpen_ball).preimage hc)
  · exact ⟨⟨hxV, hi, mem_ball_self (by positivity)⟩, hj, mem_ball_self (by positivity)⟩
  · rintro p ⟨⟨hpV, hp₁⟩, hp₂⟩ q ⟨⟨hqV, hq₁⟩, hq₂⟩
    rw [chainDist_eq_chart_dist A i _ hR hAi hp₁ hq₁,
      chainDist_eq_chart_dist B j _ hS hBj hp₂ hq₂]
    have hp : B.chart j (f p) = e (A.chart i p) := hV hpV
    have hq : B.chart j (f q) = e (A.chart i q) := hV hqV
    rw [hp, hq, e.dist_eq]

private theorem link_sub_chainDist_le {p q : X} (L : Link A p q) (s t : unitInterval) :
    chainDist A (L.path s) (L.path t) ≤ L.cost * |(s : ℝ) - t| := by
  calc
    _ ≤ (Chain.cons (L.sub s t) (.nil _)).cost := chainDist_le_cost A _
    _ = (L.sub s t).cost := add_zero _
    _ = _ := L.cost_sub s t

private theorem map_link_le {f : X → Y}
    (hlocal : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, chainDist B (f p) (f q) = chainDist A p q)
    {x y : X} (L : Link A x y) :
    chainDist B (f x) (f y) ≤ L.cost := by
  letI : MetricSpace Y := chainMetric B
  have h := ThetaFamily.OrbitSurface.PathSubdivision.dist_endpoints_le
    (fun s => f (L.path s)) L.cost (fun s => by
      obtain ⟨U, hU, hs, hd⟩ := hlocal (L.path s)
      refine ⟨L.path ⁻¹' U, hU.preimage L.path.continuous, hs, fun p hp q hq => ?_⟩
      change chainDist B (f (L.path p)) (f (L.path q)) ≤ _
      rw [hd _ hp _ hq]
      exact link_sub_chainDist_le L p q)
  change chainDist B (f (L.path 0)) (f (L.path 1)) ≤ L.cost at h
  simpa only [L.path.source, L.path.target] using h

private theorem chainDist_map_le {f : X → Y} (hc : Continuous f)
    (hf : LocallyChartIsometric A B f) (x y : X) :
    chainDist B (f x) (f y) ≤ chainDist A x y := by
  apply le_chainDist A
  intro c
  induction c with
  | nil p => rw [chainDist_self]; exact le_rfl
  | cons L c ih =>
    exact (chainDist_triangle B _ _ _).trans
      (add_le_add (map_link_le (exists_chainDist_neighborhood hc hf) L) ih)

/-- Subdivision of each chart segment controls its image cost. Applying the
same bound to the inverse gives equality of the two chain distances. -/
theorem chainDist_eq (f : X ≃ₜ Y) (hf : LocallyChartIsometric A B f) (x y : X) :
    chainDist B (f x) (f y) = chainDist A x y := by
  apply le_antisymm (chainDist_map_le f.continuous hf x y)
  simpa only [f.symm_apply_apply] using
    chainDist_map_le f.symm.continuous (locallyChartIsometric_symm f hf) (f x) (f y)

end Bolza.ThetaFamily.Symmetry.ChainTransfer
