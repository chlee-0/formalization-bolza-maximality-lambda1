/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
import Bolza.ThinPartNativeMinimum

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCompactDeckHits

open Set Metric PaperSkeleton.Model
open scoped UpperHalfPlane

/-- Only finitely many deck motions can carry a point of one compact
set into the other compact set. -/
theorem finite_deck_hits (X : Surface) {C D : Set ℍ}
    (hC : IsCompact C) (hD : IsCompact D) :
    {d : X.group | ∃ z ∈ C, (d : ℍ ≃ᵢ ℍ) z ∈ D}.Finite := by
  obtain ⟨R, _, hR⟩ := (hC.union hD).isBounded.subset_closedBall_lt (0 : ℝ) UpperHalfPlane.I
  apply (ThinPartNativeMinimum.finite_motions X.group X.disjoint (C ∪ D)
    (hC.union hD) (R + R)).subset
  rintro d ⟨z, hz, hd⟩
  have h₀ := mem_closedBall.mp (hR (Or.inl hz))
  have h₁ := mem_closedBall.mp (hR (Or.inr hd))
  refine ⟨z, Or.inl hz, (dist_triangle z UpperHalfPlane.I ((d : ℍ ≃ᵢ ℍ) z)).trans ?_⟩
  rw [dist_comm UpperHalfPlane.I]
  exact add_le_add h₀ h₁

end Bolza.G4TorusSidesCompactDeckHits
