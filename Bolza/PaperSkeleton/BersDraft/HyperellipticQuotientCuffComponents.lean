/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffComponents

open Set Topology

variable {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] [LocallyConnectedSpace Y]

private theorem component_meets_tube {K T : Set Y} (hK : IsClosed K) (hn : K.Nonempty)
    (hT : IsOpen T) (hKT : K ⊆ T) {x : Y} (hx : x ∈ Kᶜ) :
    (T ∩ connectedComponentIn Kᶜ x).Nonempty := by
  let C := connectedComponentIn Kᶜ x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hC : IsOpen C := hK.isOpen_compl.connectedComponentIn
  have hnot : ¬ closure C ⊆ Kᶜ := by
    intro hsub
    have hclosed : IsClosed C := isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hxC) hsub)
    have hc : C = univ := IsClopen.eq_univ ⟨hclosed, hC⟩ ⟨x, hxC⟩
    obtain ⟨y, hy⟩ := hn
    have hyC : y ∈ C := by rw [hc]; exact mem_univ y
    have hyS : y ∈ Kᶜ := connectedComponentIn_subset Kᶜ x hyC
    exact hyS hy
  have hex : ∃ y ∈ closure C, y ∉ Kᶜ := by
    by_contra h
    exact hnot (fun y hy => by_contra fun hyK => h ⟨y, hy, hyK⟩)
  obtain ⟨y, hy, hyK⟩ := hex
  exact (mem_closure_iff.mp hy) T hT (hKT (not_not.mp hyK))

private theorem covered_by_two_components {K T U V : Set Y} (hK : IsClosed K)
    (hn : K.Nonempty) (hT : IsOpen T) (hKT : K ⊆ T)
    (hcut : T ∩ Kᶜ ⊆ U ∪ V) (hU : IsConnected U) (hV : IsConnected V)
    (hUS : U ⊆ Kᶜ) (hVS : V ⊆ Kᶜ)
    {p q : Y} (hp : p ∈ U) (hq : q ∈ V) :
    Kᶜ = connectedComponentIn Kᶜ p ∪ connectedComponentIn Kᶜ q := by
  apply Subset.antisymm ?_ (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
  intro x hx
  obtain ⟨y, hyT, hyC⟩ := component_meets_tube hK hn hT hKT hx
  have hyS := connectedComponentIn_subset Kᶜ x hyC
  rcases hcut ⟨hyT, hyS⟩ with hyU | hyV
  · have hy := hU.isPreconnected.subset_connectedComponentIn hp hUS hyU
    left
    rw [(connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyC).symm]
    exact mem_connectedComponentIn hx
  · have hy := hV.isPreconnected.subset_connectedComponentIn hq hVS hyV
    right
    rw [(connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyC).symm]
    exact mem_connectedComponentIn hx

/-- If a separating trace has two connected signed sides, then a
continuous involution carrying a point of one side to the other
has no fixed point in the trace complement. -/
theorem no_fixed_of_exchanged_sides {K T U V : Set Y} (hK : IsClosed K) (hn : K.Nonempty)
    (hT : IsOpen T) (hKT : K ⊆ T)
    (hcut : T ∩ Kᶜ ⊆ U ∪ V) (hU : IsConnected U) (hV : IsConnected V)
    (hUS : U ⊆ Kᶜ) (hVS : V ⊆ Kᶜ) (hsep : ¬ IsPreconnected Kᶜ)
    (f : Y → Y) (hcont : Continuous f) (hinv : Function.Involutive f)
    (hmap : MapsTo f Kᶜ Kᶜ) {p : Y} (hp : p ∈ U) (hq : f p ∈ V) :
    ∀ x ∈ Kᶜ, f x ≠ x := by
  let A := connectedComponentIn Kᶜ p
  let B := connectedComponentIn Kᶜ (f p)
  have hcov : Kᶜ = A ∪ B :=
    covered_by_two_components hK hn hT hKT hcut hU hV hUS hVS hp hq
  have hne : A ≠ B := by
    intro he
    apply hsep
    rw [hcov, he, union_self]
    exact isPreconnected_connectedComponentIn
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  have hAB : f '' A ⊆ B := by
    have hh : IsPreconnected (f '' A) :=
      isPreconnected_connectedComponentIn.image _ hcont.continuousOn
    exact hh.subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn (hUS hp))) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hmap (connectedComponentIn_subset _ _ hx))
  have hBA : f '' B ⊆ A := by
    have hh : IsPreconnected (f '' B) :=
      isPreconnected_connectedComponentIn.image _ hcont.continuousOn
    exact hh.subset_connectedComponentIn
      ⟨f p, mem_connectedComponentIn (hVS hq), hinv p⟩ (by
        rintro _ ⟨x, hx, rfl⟩
        exact hmap (connectedComponentIn_subset _ _ hx))
  intro x hx hf
  have hx' : x ∈ A ∪ B := by rwa [← hcov]
  rcases hx' with ha | hb
  · have hxB : f x ∈ B := hAB (mem_image_of_mem f ha)
    rw [hf] at hxB
    exact disjoint_left.mp hd ha hxB
  · have hxA : f x ∈ A := hBA (mem_image_of_mem f hb)
    rw [hf] at hxA
    exact disjoint_left.mp hd hxA hb

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffComponents
