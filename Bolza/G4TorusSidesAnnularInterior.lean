/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesAnnulusBank
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesAnnularInterior

open Set Topology G4TorusSidesAnnulusBank

variable {Y : Type*} [TopologicalSpace Y] {A : Set Y}

/-- For a closed annulus with marked frontier, exactly the intermediate
levels lie in the ambient interior. -/
theorem mem_interior_iff (C : unitInterval × UnitAddCircle ≃ₜ A)
    (hA : IsClosed A) (hfront : frontier A = level C 0 ∪ level C 1)
    (u : unitInterval × UnitAddCircle) :
    (C u).val ∈ interior A ↔ u.1 ∈ Ioo (0 : unitInterval) 1 := by
  have h₀ := mem_level_iff C 0 (C u)
  have h₁ := mem_level_iff C 1 (C u)
  rw [C.symm_apply_apply] at h₀ h₁
  have hbank : (C u).val ∈ frontier A ↔ u.1 = 0 ∨ u.1 = 1 := by
    rw [hfront, mem_union, h₀, h₁]
  rw [hA.frontier_eq] at hbank
  constructor
  · intro hu
    have hn : ¬ (u.1 = 0 ∨ u.1 = 1) := fun he => (hbank.mpr he).2 hu
    exact ⟨lt_of_le_of_ne u.1.property.1 (fun he => hn (Or.inl he.symm)),
      lt_of_le_of_ne u.1.property.2 (fun he => hn (Or.inr he))⟩
  · intro hu
    by_contra hn
    rcases hbank.mp ⟨(C u).property, hn⟩ with he | he
    · exact hu.1.ne he.symm
    · exact hu.2.ne he

/-- The open part of a marked annulus is preconnected and dense in
the closed annulus. -/
theorem preconnected_interior_and_closure (C : unitInterval × UnitAddCircle ≃ₜ A)
    (hA : IsClosed A) (hfront : frontier A = level C 0 ∪ level C 1) :
    IsPreconnected (interior A) ∧ closure (interior A) = A := by
  letI periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let U := Ioo (0 : unitInterval) 1 ×ˢ (univ : Set UnitAddCircle)
  let f : unitInterval × UnitAddCircle → Y := Subtype.val ∘ C
  have hf : Continuous f := continuous_subtypeVal.comp C.continuous
  have himage : f '' U = interior A := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_interior_iff C hA hfront u).mpr hu.1
    · intro hy
      let z : A := ⟨y, interior_subset hy⟩
      have hzu : (C (C.symm z)).val ∈ interior A := by
        rwa [C.apply_symm_apply]
      exact ⟨C.symm z, ⟨(mem_interior_iff C hA hfront _).mp hzu, mem_univ _⟩,
        congrArg Subtype.val (C.apply_symm_apply z)⟩
  have hU : IsPreconnected U := isPreconnected_Ioo.prod isPreconnected_univ
  refine ⟨himage ▸ hU.image f hf.continuousOn,
    Subset.antisymm (closure_minimal interior_subset hA) ?_⟩
  intro y hy
  let u := C.symm ⟨y, hy⟩
  let g : unitInterval → Y := fun t => (C (t, u.2)).val
  have hg : Continuous g := hf.comp (continuous_id.prodMk continuous_const)
  have ht : u.1 ∈ closure (Ioo (0 : unitInterval) 1) := by
    rw [closure_Ioo (by
      intro h
      have he : (0 : ℝ) = 1 := congrArg (fun t : unitInterval => t.val) h
      exact zero_ne_one he)]
    exact ⟨u.1.property.1, u.1.property.2⟩
  have hsub : g '' Ioo (0 : unitInterval) 1 ⊆ interior A := by
    rintro _ ⟨t, ht', rfl⟩
    exact (mem_interior_iff C hA hfront (t, u.2)).mpr ht'
  have hgy : g u.1 = y := congrArg Subtype.val (C.apply_symm_apply ⟨y, hy⟩)
  have hclaim : g u.1 ∈ closure (interior A) :=
    closure_mono hsub (image_closure_subset_closure_image hg (mem_image_of_mem g ht))
  simpa only [hgy] using hclaim

end Bolza.G4TorusSidesAnnularInterior
