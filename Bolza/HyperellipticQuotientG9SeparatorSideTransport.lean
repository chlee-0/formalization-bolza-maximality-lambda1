/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorSideTransport

open Set Topology

variable {S : Type*} [TopologicalSpace S]

private theorem image_component_subset (E : S ≃ₜ S) (U : Set S) {x : S} (hx : x ∈ U) :
    E '' connectedComponentIn U x ⊆ connectedComponentIn (E '' U) (E x) :=
  E.continuous.continuousOn.image_connectedComponentIn_subset hx

theorem image_complement_component (E : S ≃ₜ S) {K L : Set S} (he : E '' K = L)
    {x : S} (hx : x ∈ Kᶜ) :
    E '' connectedComponentIn Kᶜ x = connectedComponentIn Lᶜ (E x) := by
  have hcompl : E '' Kᶜ = Lᶜ := (image_compl_eq E.bijective).trans (congrArg (·ᶜ) he)
  have hx' : E x ∈ Lᶜ := hcompl ▸ mem_image_of_mem E hx
  have hs : E.symm '' Lᶜ = Kᶜ := by
    rw [← hcompl, ← Set.image_comp]
    have hE : (E.symm : S → S) ∘ E = id := funext E.symm_apply_apply
    rw [hE, image_id]
  refine Subset.antisymm ?_ ?_
  · rw [← hcompl]
    exact image_component_subset E Kᶜ hx
  · have hback := image_component_subset E.symm Lᶜ hx'
    rw [hs, E.symm_apply_apply] at hback
    intro y hy
    exact ⟨E.symm y, hback (mem_image_of_mem E.symm hy), E.apply_symm_apply y⟩

/-- The ambient map carrying the loop trace to its geodesic carries the
closure of each complementary component by restriction. -/
noncomputable def closure_component_homeomorph (E : S ≃ₜ S) {K L : Set S} (he : E '' K = L)
    {x : S} (hx : x ∈ Kᶜ) :
    closure (connectedComponentIn Kᶜ x) ≃ₜ closure (connectedComponentIn Lᶜ (E x)) :=
  (E.image _).trans (Homeomorph.setCongr
    ((E.image_closure _).trans (congrArg closure (image_complement_component E he hx))))

theorem different_complement_components (E : S ≃ₜ S) {K L : Set S} (he : E '' K = L)
    {x y : S} (hx : x ∈ Kᶜ) (hy : y ∈ Kᶜ)
    (hne : connectedComponentIn Kᶜ x ≠ connectedComponentIn Kᶜ y) :
    connectedComponentIn Lᶜ (E x) ≠ connectedComponentIn Lᶜ (E y) := by
  rw [← image_complement_component E he hx, ← image_complement_component E he hy]
  exact fun h => hne ((Set.image_injective.mpr E.injective) h)

theorem separating_of_transported_components (E : S ≃ₜ S) {K L : Set S} (he : E '' K = L)
    {x y : S} (hx : x ∈ Kᶜ) (hy : y ∈ Kᶜ)
    (hne : connectedComponentIn Kᶜ x ≠ connectedComponentIn Kᶜ y) :
    ¬ IsPreconnected Lᶜ := by
  intro hc
  have hcompl : E '' Kᶜ = Lᶜ := (image_compl_eq E.bijective).trans (congrArg (·ᶜ) he)
  have hx' : E x ∈ Lᶜ := hcompl ▸ mem_image_of_mem E hx
  have hy' : E y ∈ Lᶜ := hcompl ▸ mem_image_of_mem E hy
  exact different_complement_components E he hx hy hne
    (connectedComponentIn_eq (hc.subset_connectedComponentIn hx' Subset.rfl hy'))

end Bolza.HyperellipticQuotientG9SeparatorSideTransport
