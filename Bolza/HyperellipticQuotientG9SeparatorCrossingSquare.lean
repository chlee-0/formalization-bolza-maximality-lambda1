/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCrossingPair
public import Bolza.HyperellipticQuotientG9SeparatorAxisCoordinates
public import Bolza.HyperellipticQuotientG9SeparatorLocalAxes
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCrossingSquare

open Set Metric Topology Bolza.PaperSkeleton
open Model Geodesics ClosedGeodesicsLoops MetricPants.LiftedSides
open Straightening.Carriers
open HyperellipticQuotientG9SeparatorCrossingPair
open HyperellipticQuotientG9SeparatorAxisCoordinates
open HyperellipticQuotientG9SeparatorLocalAxes
open scoped UpperHalfPlane

variable {X : GenusTwo}

private theorem exists_projection_injOn_ball (Y : Surface) (z : ℍ) :
    ∃ r > 0, InjOn Y.projection (ball z r) := by
  obtain ⟨r, hr, hd⟩ := projection_local_distance Y z
  refine ⟨r, hr, fun u hu v hv h => ?_⟩
  have hzero := hd u hu v hv
  rw [h, (intrinsicPseudoMetric Y).edist_self] at hzero
  exact edist_eq_zero.mp hzero.symm

private theorem coordinate_patch (P : CrossingPair X) (U : Set X.val.carrier)
    (hU : IsOpen U) (hx : P.center ∈ U) :
    ∃ (W : Set (ℝ × ℝ)) (ho : (0, 0) ∈ W) (F : W → X.val.carrier),
      IsOpen W ∧ IsOpenEmbedding F ∧ F ⟨(0, 0), ho⟩ = P.center ∧ range F ⊆ U ∧
      (∀ p : W, F p ∈ range P.first.path ↔ p.val.2 = 0) ∧
      (∀ p : W, F p ∈ range P.second.path ↔ p.val.1 = 0) := by
  obtain ⟨z, hz⟩ := projection_surjective X.val P.center
  obtain ⟨g, V₁, hg, hzg, htr₁, hopen₁, hz₁, htrace₁⟩ :=
    exists_local_trace_axis P.first (hz.symm ▸ P.center_mem.1)
  obtain ⟨k, V₂, hk, hzk, htr₂, hopen₂, hz₂, htrace₂⟩ :=
    exists_local_trace_axis P.second (hz.symm ▸ P.center_mem.2)
  have hne : carrier g ≠ carrier k := by
    intro h
    apply P.traces_ne
    rw [← htr₁, ← htr₂, h]
  obtain ⟨f, hf, hfz, hf₁, hf₂⟩ := exists_axis_coordinates hg hk hne hzg hzk
  obtain ⟨r, hr, hinj⟩ := exists_projection_injOn_ball X.val z
  let V := (V₁ ∩ V₂) ∩ (ball z r ∩ X.val.projection ⁻¹' U)
  have hV : IsOpen V :=
    (hopen₁.inter hopen₂).inter (isOpen_ball.inter (hU.preimage (projection_continuous X.val)))
  have hzU : z ∈ X.val.projection ⁻¹' U := by
    change X.val.projection z ∈ U
    rwa [hz]
  have hzV : z ∈ V := ⟨⟨hz₁, hz₂⟩, mem_ball_self hr, hzU⟩
  let G : V → X.val.carrier := fun w => X.val.projection w.val
  have hG : IsOpenEmbedding G :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((projection_continuous X.val).comp continuous_subtypeVal)
      (fun p q h => Subtype.ext (hinj p.property.2.1 q.property.2.1 h))
      ((projection_open X.val).comp hV.isOpenMap_subtypeVal)
  let H : V → ℝ × ℝ := f ∘ Subtype.val
  have hH : IsOpenEmbedding H := hf.comp hV.isOpenEmbedding_subtypeVal
  let W := range H
  let e : V ≃ₜ W := hH.isEmbedding.toHomeomorph
  let F : W → X.val.carrier := G ∘ e.symm
  have hF : IsOpenEmbedding F := hG.comp e.symm.isOpenEmbedding
  let w₀ : V := ⟨z, hzV⟩
  have h₀ : (0, 0) ∈ W := ⟨w₀, hfz⟩
  have hc (p : W) : f (e.symm p).val = p.val :=
    congrArg (fun q : W => q.val) (e.apply_symm_apply p)
  have hw : e w₀ = ⟨(0, 0), h₀⟩ := Subtype.ext hfz
  refine ⟨W, h₀, F, hH.isOpen_range, hF, ?_, ?_, ?_, ?_⟩
  · change G (e.symm ⟨(0, 0), h₀⟩) = P.center
    rw [← hw, e.symm_apply_apply]
    exact hz
  · rintro _ ⟨p, rfl⟩
    exact (e.symm p).property.2.2
  · intro p
    change X.val.projection (e.symm p).val ∈ range P.first.path ↔ p.val.2 = 0
    rw [← hc p]
    exact (htrace₁ _ (e.symm p).property.1.1).trans (hf₁ _).symm
  · intro p
    change X.val.projection (e.symm p).val ∈ range P.second.path ↔ p.val.1 = 0
    rw [← hc p]
    exact (htrace₂ _ (e.symm p).property.1.2).trans (hf₂ _).symm

def square (r : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r

/-- The compact crossing disk with four marked attachment sides.
Within its range the supplied traces are exactly the two diameters. -/
structure CrossingSquare (P : CrossingPair X) (U : Set X.val.carrier) where
  width : ℝ
  positive : 0 < width
  map : square width → X.val.carrier
  embedded : IsEmbedding map
  center : map ⟨(0, 0), ⟨⟨(neg_lt_zero.mpr positive).le, positive.le⟩,
      ⟨(neg_lt_zero.mpr positive).le, positive.le⟩⟩⟩ = P.center
  subset : range map ⊆ U
  first_axis : ∀ p, map p ∈ range P.first.path ↔ p.val.2 = 0
  second_axis : ∀ p, map p ∈ range P.second.path ↔ p.val.1 = 0

/-- A crossing square fits inside any open neighborhood of the
single intersection, with both marked diameters preserved. -/
theorem exists_crossing_square (P : CrossingPair X) (U : Set X.val.carrier)
    (hU : IsOpen U) (hx : P.center ∈ U) : Nonempty (CrossingSquare P U) := by
  obtain ⟨W, h₀, F, hW, hF, hcenter, hsub, hfirst, hsecond⟩ := coordinate_patch P U hU hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (0, 0) h₀
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hSW : square r ⊆ W := by
    intro p hp
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
    exact ⟨(abs_le.mpr hp.1).trans_lt (half_lt_self hε),
      (abs_le.mpr hp.2).trans_lt (half_lt_self hε)⟩
  let i : square r → W := fun p => ⟨p.val, hSW p.property⟩
  letI squareCompact : CompactSpace (square r) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hi' : Function.Injective i := fun p q h =>
    Subtype.ext (congrArg (fun w : W => w.val) h)
  refine ⟨⟨r, hr, F ∘ i, ((hF.continuous.comp hi).isClosedEmbedding
    (hF.injective.comp hi')).isEmbedding, hcenter, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact hsub (mem_range_self (i p))
  · exact fun p => hfirst (i p)
  · exact fun p => hsecond (i p)

end Bolza.HyperellipticQuotientG9SeparatorCrossingSquare
