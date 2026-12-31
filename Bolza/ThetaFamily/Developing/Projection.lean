/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Developing.GermCover
public import Bolza.ThetaFamily.Developing.NativeBalls
public import TauCeti.Topology.Covering.Clopen

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.Developing.Projection

open scoped UpperHalfPlane MatrixGroups
open Filter Set Metric Topology
open ThetaFamily.MobiusAtlas
open ThetaFamily.AtlasMetric.ChainDistance
open ThetaFamily.AtlasMetric.ChainMetric
open ThetaFamily.Developing.Germs
open ThetaFamily.Developing.GermCover
open ThetaFamily.Developing.UniformCharts
open ThetaFamily.Developing.BallCoords
open ThetaFamily.Developing.UniformSections
open ThetaFamily.Developing.NativeBalls (isPathConnected_ball)
open ThinPartUniformizingAction (nativeSL2)

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
variable (A : MobiusAtlas.{u, v} X)

/-- Local lifts on a native ball agree with the global continuation. -/
theorem development_ball (F : C(ℍ, Germs A)) (hF : eval A ∘ F = id)
    (z : ℍ) {r : ℝ} (hr : 0 < r) (c : BallChart A (base A (F z)) r) :
    ∃ a : SL(2, ℝ), ∀ w ∈ ball z r,
      base A (F w) ∈ atlasBall A (base A (F z)) r ∧
      nativeSL2 a (A.chart c.index (base A (F w))) = w := by
  have hz : eval A (F z) = z := congrFun hF z
  have H := eval_ball_section A hr (F z) c
  rw [hz] at H
  obtain ⟨a, s, hs, _, hsz, hse, hcoord⟩ := H
  letI : PreconnectedSpace (ball z r) :=
    isPreconnected_iff_preconnectedSpace.mp
      (IsPathConnected.isConnected (isPathConnected_ball z hr)).isPreconnected
  have he : (fun w : ball z r => F w.val) = s :=
    (eval_covering A).eq_of_comp_eq (F.continuous.comp continuous_subtype_val) hs
      (funext fun w => (congrFun hF w.val).trans (hse w).symm)
      ⟨z, mem_ball_self hr⟩ hsz.symm
  refine ⟨a, fun w hw => ?_⟩
  simpa only [← congrFun he ⟨w, hw⟩] using hcoord ⟨w, hw⟩

theorem atlas_locallyConnected (A : MobiusAtlas.{u, v} X) : LocallyConnectedSpace X := by
  letI : MetricSpace X := chainMetric A
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨R, hR, ⟨c⟩⟩ := exists_ballChart A x
  let δ := min r R
  have hδ : 0 < δ := lt_min hr hR
  have hlim : chainDist A x x + δ ≤ R := by
    rw [chainDist_self, zero_add]
    exact min_le_right _ _
  obtain ⟨b⟩ := recenter A c (base_mem_atlasBall A x hR) hlim
  have hcon : IsConnected (atlasBall A x δ) := by
    letI : ConnectedSpace (ball (nativeSL2 1 (A.chart b.index x)) δ) :=
      isConnected_iff_connectedSpace.mp (IsPathConnected.isConnected (isPathConnected_ball _ hδ))
    let e := ballCoords A b (1 : SL(2, ℝ))
    haveI : ConnectedSpace (atlasBall A x δ) :=
      (e.symm.surjective.connectedSpace e.symm.continuous)
    exact isConnected_iff_connectedSpace.mpr inferInstance
  refine ⟨atlasBall A x δ, ?_, isOpen_atlasBall A x δ, base_mem_atlasBall A x hδ, hcon⟩
  rw [atlasBall_eq_ball A]
  exact (ball_subset_ball (min_le_left r R)).trans hsub

theorem projection_ball_section {pr : ℍ → X} {z : ℍ} {r : ℝ} (hr : 0 < r)
    (c : BallChart A (pr z) r) (a : SL(2, ℝ))
    (hcoord : ∀ w ∈ ball z r, pr w ∈ atlasBall A (pr z) r ∧
      nativeSL2 a (A.chart c.index (pr w)) = w) :
    ∃ s : atlasBall A (pr z) r → ℍ, Continuous s ∧ range s ∈ 𝓝 z ∧
      ∀ p, pr (s p) = p.val := by
  have hcenter := (hcoord z (mem_ball_self hr)).2
  let b := (ballCoords A c a).trans
    (Homeomorph.setCongr (congrArg (fun w => ball w r) hcenter))
  let s := Subtype.val ∘ b
  have hs : range s = ball z r := by
    change range (Subtype.val ∘ b) = ball z r
    rw [b.surjective.range_comp, Subtype.range_val]
  refine ⟨s, continuous_subtype_val.comp b.continuous, ?_, ?_⟩
  · rw [hs]
    exact ball_mem_nhds z hr
  · intro p
    have hw : s p ∈ ball z r := (b p).property
    obtain ⟨hp, he⟩ := hcoord (s p) hw
    apply c.bijOn.injOn hp p.property
    apply (nativeSL2 a).injective
    exact he.trans (ballCoords_apply A c a p)

/-- A development projects to a covering of the entire compact atlas space
and is given by positive Möbius maps in its local coordinates. -/
theorem development_projection (F : C(ℍ, Germs A)) (hF : eval A ∘ F = id) :
    let pr := base A ∘ F
    IsCoveringMap pr ∧ Function.Surjective pr ∧
      ∀ z, ∃ i, pr z ∈ A.dom i ∧ ∃ a : SL(2, ℝ),
        ∀ᶠ w in 𝓝 z, A.chart i (pr w) = nativeSL2 a w := by
  let pr := base A ∘ F
  obtain ⟨r, hr, hc⟩ := exists_uniform_ballChart A
  have hlocal (z : ℍ) : ∃ (c : BallChart A (pr z) r) (a : SL(2, ℝ)),
      ∀ w ∈ ball z r, pr w ∈ atlasBall A (pr z) r ∧
        nativeSL2 a (A.chart c.index (pr w)) = w := by
    obtain ⟨c⟩ := hc (pr z)
    obtain ⟨a, ha⟩ := development_ball A F hF z hr c
    exact ⟨c, a, ha⟩
  have hcov : IsCoveringMap pr := by
    letI : LocallyConnectedSpace X := atlas_locallyConnected A
    letI : MetricSpace X := chainMetric A
    apply covering_of_ball_sections ((continuous_base A).comp F.continuous) hr
    intro z
    obtain ⟨c, a, ha⟩ := hlocal z
    have hsection := projection_ball_section A hr c a ha
    rwa [atlasBall_eq_ball A] at hsection
  refine ⟨hcov, hcov.surjective, fun z => ?_⟩
  obtain ⟨c, a, ha⟩ := hlocal z
  refine ⟨c.index, c.subset_dom (base_mem_atlasBall A (pr z) hr), a⁻¹, ?_⟩
  filter_upwards [ball_mem_nhds z hr] with w hw
  rw [nativeSL2.map_inv]
  exact ((nativeSL2 a).symm_apply_apply _).symm.trans
    (congrArg (nativeSL2 a).symm (ha w hw).2)

end Bolza.ThetaFamily.Developing.Projection
