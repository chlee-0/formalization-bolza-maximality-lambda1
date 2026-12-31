/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesAnnularInterior
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCylinderOppositeBands

open Set Topology G4TorusSidesAnnulusBank G4TorusSidesAnnularInterior

private theorem misses_upper_bank {A : Set (ℝ × UnitAddCircle)} {b : ℝ}
    (hA : IsCompact A) (h : ∀ z ∈ frontier A, z.1 < b) :
    Disjoint A ({b} ×ˢ (univ : Set UnitAddCircle)) := by
  apply disjoint_left.mpr
  intro z hz hzb
  have hb : z.1 = b := hzb.1
  let U := Ici b ×ˢ (univ : Set UnitAddCircle)
  have hcover : U ⊆ interior A ∪ Aᶜ := by
    intro p hp
    by_cases hmem : p ∈ A
    · refine Or.inl ?_
      by_contra hn
      have hf : p ∈ frontier A := hA.isClosed.frontier_eq.symm ▸
        (show p ∈ A \ interior A from ⟨hmem, hn⟩)
      exact (not_lt_of_ge hp.1) (h p hf)
    · exact Or.inr hmem
  have hu : IsPreconnected U := isPreconnected_Ici.prod isPreconnected_univ
  have hin : z ∈ interior A := (hcover ⟨hb.ge, mem_univ _⟩).resolve_right (fun hn => hn hz)
  have hsub := hu.subset_left_of_subset_union isOpen_interior hA.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover ⟨z, ⟨hb.ge, mem_univ _⟩, hin⟩
  obtain ⟨m, _, hm⟩ := ((hA.image continuous_fst).exists_isGreatest
    ⟨z.1, mem_image_of_mem Prod.fst hz⟩)
  have hp : (max b m + 1, z.2) ∈ U :=
    ⟨(le_max_left b m).trans (le_add_of_nonneg_right zero_le_one), mem_univ _⟩
  exact (not_lt_of_ge (hm (mem_image_of_mem Prod.fst (interior_subset (hsub hp)))))
    ((le_max_right b m).trans_lt (lt_add_of_pos_right _ zero_lt_one))

private theorem misses_lower_bank {A : Set (ℝ × UnitAddCircle)} {a : ℝ}
    (hA : IsCompact A) (h : ∀ z ∈ frontier A, a < z.1) :
    Disjoint A ({a} ×ˢ (univ : Set UnitAddCircle)) := by
  apply disjoint_left.mpr
  intro z hz hza
  have ha : z.1 = a := hza.1
  let U := Iic a ×ˢ (univ : Set UnitAddCircle)
  have hcover : U ⊆ interior A ∪ Aᶜ := by
    intro p hp
    by_cases hmem : p ∈ A
    · refine Or.inl ?_
      by_contra hn
      have hf : p ∈ frontier A := hA.isClosed.frontier_eq.symm ▸
        (show p ∈ A \ interior A from ⟨hmem, hn⟩)
      exact (not_lt_of_ge hp.1) (h p hf)
    · exact Or.inr hmem
  have hu : IsPreconnected U := isPreconnected_Iic.prod isPreconnected_univ
  have hin : z ∈ interior A := (hcover ⟨ha.le, mem_univ _⟩).resolve_right (fun hn => hn hz)
  have hsub := hu.subset_left_of_subset_union isOpen_interior hA.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover ⟨z, ⟨ha.le, mem_univ _⟩, hin⟩
  obtain ⟨m, _, hm⟩ := ((hA.image continuous_fst).exists_isLeast
    ⟨z.1, mem_image_of_mem Prod.fst hz⟩)
  have hp : (min a m - 1, z.2) ∈ U :=
    ⟨(sub_le_self _ zero_le_one).trans (min_le_left a m), mem_univ _⟩
  exact (not_lt_of_ge (hm (mem_image_of_mem Prod.fst (interior_subset (hsub hp)))))
    ((sub_lt_self _ zero_lt_one).trans_le (min_le_right a m))

/-- Bands bounded by the same lifted trace and by horizontal banks
on its opposite sides meet exactly along that trace. -/
theorem intersection_eq_trace {A B S : Set (ℝ × UnitAddCircle)} {a b : ℝ}
    (C : unitInterval × UnitAddCircle ≃ₜ A)
    (hd : a < b) (hS : ∀ z ∈ S, a < z.1 ∧ z.1 < b)
    (hA : IsCompact A) (hB : IsCompact B)
    (hC : frontier A = level C 0 ∪ level C 1)
    (hFA : frontier A = S ∪ ({a} ×ˢ (univ : Set UnitAddCircle)))
    (hFB : frontier B = S ∪ ({b} ×ˢ (univ : Set UnitAddCircle))) :
    A ∩ B = S := by
  have haB := misses_lower_bank hB (fun z hz => by
    rw [hFB] at hz
    exact hz.elim (fun hs => (hS z hs).1) (fun hw => (show z.1 = b from hw.1) ▸ hd))
  have hbA := misses_upper_bank hA (fun z hz => by
    rw [hFA] at hz
    exact hz.elim (fun hs => (hS z hs).2) (fun hw => (show z.1 = a from hw.1) ▸ hd))
  have hclosedA : frontier A ⊆ A := frontier_subset_closure.trans hA.isClosed.closure_eq.subset
  have hclosedB : frontier B ⊆ B := frontier_subset_closure.trans hB.isClosed.closure_eq.subset
  have hcover : interior A ⊆ Bᶜ ∪ interior B := by
    intro z hz
    by_cases hb : z ∈ B
    · refine Or.inr ?_
      by_contra hzB
      have hf : z ∈ frontier B := hB.isClosed.frontier_eq.symm ▸
        (show z ∈ B \ interior B from ⟨hb, hzB⟩)
      rw [hFB] at hf
      rcases hf with hs | ht
      · have hfa : z ∈ frontier A := hFA.symm ▸
          (show z ∈ S ∪ ({a} ×ˢ (univ : Set UnitAddCircle)) from Or.inl hs)
        have hfa' : z ∈ A \ interior A := hA.isClosed.frontier_eq ▸ hfa
        exact hfa'.2 hz
      · exact disjoint_left.mp hbA (interior_subset hz) ht
    · exact Or.inl hb
  obtain ⟨hc, hdense⟩ := preconnected_interior_and_closure C hA.isClosed hC
  let p : ℝ × UnitAddCircle := (a, 0)
  have hp : p ∈ ({a} ×ˢ (univ : Set UnitAddCircle)) := ⟨rfl, mem_univ _⟩
  have hpA : p ∈ A := hclosedA (hFA.symm ▸
    (show p ∈ S ∪ ({a} ×ˢ (univ : Set UnitAddCircle)) from Or.inr hp))
  have hpB : p ∉ B := fun hb => disjoint_left.mp haB hb hp
  have hInt : interior A ⊆ Bᶜ := by
    have hne : (interior A ∩ Bᶜ).Nonempty := by
      have hcl : p ∈ closure (interior A) := hdense.symm ▸ hpA
      obtain ⟨w, hwB, hwA⟩ := mem_closure_iff.mp hcl _ hB.isClosed.isOpen_compl hpB
      exact ⟨w, hwA, hwB⟩
    exact hc.subset_left_of_subset_union hB.isClosed.isOpen_compl isOpen_interior
      (disjoint_compl_left.mono_right interior_subset) hcover hne
  apply Subset.antisymm
  · rintro z ⟨hzA, hzB⟩
    have hf : z ∈ frontier A := hA.isClosed.frontier_eq.symm ▸
      (show z ∈ A \ interior A from ⟨hzA, fun hi => hInt hi hzB⟩)
    rw [hFA] at hf
    exact hf.resolve_right (disjoint_left.mp haB hzB)
  · intro z hz
    exact ⟨hclosedA (hFA.symm ▸ Or.inl hz), hclosedB (hFB.symm ▸ Or.inl hz)⟩

end Bolza.G4TorusSidesCylinderOppositeBands
