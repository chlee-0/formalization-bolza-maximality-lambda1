/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Piecewise

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.DistortionClosedBandExtension

open Set _root_.Topology

variable {X : Type*} [TopologicalSpace X] {s : Set X}

private def extendMap (e : s ≃ₜ s) (x : X) : X := by
  classical
  exact if hx : x ∈ s then (e ⟨x, hx⟩).val else x

private theorem extendMap_mem (e : s ≃ₜ s) {x : X} (hx : x ∈ s) :
    extendMap e x = (e ⟨x, hx⟩).val := by
  unfold extendMap
  rw [dif_pos hx]

private theorem extendMap_notMem (e : s ≃ₜ s) {x : X} (hx : x ∉ s) : extendMap e x = x := by
  unfold extendMap
  rw [dif_neg hx]

private theorem continuous_extendMap (hs : IsClosed s) (e : s ≃ₜ s)
    (hfix : ∀ x : s, x.val ∈ frontier s → e x = x) : Continuous (extendMap e) := by
  classical
  have he : s.domRestrict (extendMap e) = fun x : s => (e x).val := by
    funext x
    exact extendMap_mem e x.property
  have hc : ContinuousOn (extendMap e) s := by
    rw [continuousOn_iff_continuous_domRestrict, he]
    exact continuous_subtype_val.comp e.continuous
  have hf : ∀ x ∈ frontier s, extendMap e x = id x := by
    intro x hx
    have hxs := frontier_subset_closure hx
    rw [hs.closure_eq] at hxs
    simp only [extendMap_mem e hxs, hfix ⟨x, hxs⟩ hx, id_eq]
  have heq : s.piecewise (extendMap e) id = extendMap e := by
    funext x
    by_cases hx : x ∈ s
    · exact piecewise_eq_of_mem _ _ _ hx
    · simp only [piecewise_eq_of_notMem _ _ _ hx, extendMap_notMem e hx, id_eq]
  rw [← heq]
  apply continuous_piecewise hf _ continuous_id.continuousOn
  rwa [hs.closure_eq]

private theorem extendMap_leftInverse (e : s ≃ₜ s) : Function.LeftInverse (extendMap e.symm) (extendMap e) := by
  intro x
  by_cases hx : x ∈ s
  · rw [extendMap_mem e hx, extendMap_mem e.symm (e ⟨x, hx⟩).property]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  · rw [extendMap_notMem e hx, extendMap_notMem e.symm hx]

/-- Extend a homeomorphism of a closed band that fixes its frontier by
the identity on the complementary set. -/
@[no_expose] def extendByIdentity (hs : IsClosed s) (e : s ≃ₜ s)
    (hfix : ∀ x : s, x.val ∈ frontier s → e x = x) : X ≃ₜ X where
  toFun := extendMap e
  invFun := extendMap e.symm
  left_inv := extendMap_leftInverse e
  right_inv := extendMap_leftInverse e.symm
  continuous_toFun := continuous_extendMap hs e hfix
  continuous_invFun := continuous_extendMap hs e.symm fun x hx =>
    (congrArg e.symm (hfix x hx)).symm.trans (e.symm_apply_apply x)

theorem extendByIdentity_mem (hs : IsClosed s) (e : s ≃ₜ s) (hfix : ∀ x : s, x.val ∈ frontier s → e x = x)
    {x : X} (hx : x ∈ s) : extendByIdentity hs e hfix x = (e ⟨x, hx⟩).val := by
  unfold extendByIdentity
  exact extendMap_mem e hx

theorem extendByIdentity_notMem (hs : IsClosed s) (e : s ≃ₜ s)
    (hfix : ∀ x : s, x.val ∈ frontier s → e x = x) {x : X} (hx : x ∉ s) :
    extendByIdentity hs e hfix x = x := by
  unfold extendByIdentity
  exact extendMap_notMem e hx

end Bolza.ThetaFamily.Dumbbell.DistortionClosedBandExtension
