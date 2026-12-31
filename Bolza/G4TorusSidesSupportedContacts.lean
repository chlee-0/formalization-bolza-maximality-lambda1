/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesSupport
public import Mathlib.Data.Set.Card

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesSupportedContacts

open Set Topology

variable {Y : Type*} [TopologicalSpace Y] {A K L : Set Y}

/-- A supported move that clears the portion in its support deletes
exactly the old contacts in that support. -/
theorem intersection_after_local_move (H : Y ≃ₜ Y) (hfix : ∀ z ∉ A, H z = z)
    (hclear : Disjoint (H '' (K ∩ A)) L) :
    H '' K ∩ L = (K ∩ L) \ A := by
  ext w
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hwL⟩
    have hzA : z ∉ A := fun ha => disjoint_left.mp hclear
      (mem_image_of_mem H ⟨hz, ha⟩) hwL
    rw [hfix z hzA] at hwL ⊢
    exact ⟨⟨hz, hwL⟩, hzA⟩
  · rintro ⟨⟨hw, hwL⟩, hwA⟩
    exact ⟨⟨w, hw, hfix w hwA⟩, hwL⟩

theorem contact_count_drops (H : Y ≃ₜ Y) (hfix : ∀ z ∉ A, H z = z)
    (hclear : Disjoint (H '' (K ∩ A)) L)
    (hfinite : (K ∩ L).Finite) (hhit : ((K ∩ L) ∩ A).Nonempty) :
    (H '' K ∩ L).ncard < (K ∩ L).ncard := by
  rw [intersection_after_local_move H hfix hclear]
  apply ncard_lt_ncard _ hfinite
  obtain ⟨z, hz, hzA⟩ := hhit
  rw [ssubset_def]
  exact ⟨sdiff_subset, fun h => (h hz).2 hzA⟩

end Bolza.G4TorusSidesSupportedContacts
