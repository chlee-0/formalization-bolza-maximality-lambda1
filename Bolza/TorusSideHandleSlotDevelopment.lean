/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleTriangleSigns
public import Bolza.TorusSideHandleFaceRamps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleSlotDevelopment

open PaperSkeleton.Model
open PaperSkeleton.BersDraft.CutMeshCellRealization
open ThinPartTriangleSquare (determinant)
open ThinPartTriangleDirections (determinant_cyclic)
open TorusSideHandleTriangleSigns TorusSideHandleFaceRamps
open scoped UpperHalfPlane

/-- A translation of the chosen face lift for which its side endpoints
agree with the common lifted edge in the actual attaching order. -/
structure SlotDevelopment (X : Surface) (E : EdgeDomain ≃ₜ EdgeDomain)
    (V : Fin 3 → ℍ) (i : Fin 3) (x y : ℍ) where
  motion : X.group
  endpoints : ∀ j : Fin 2,
    (motion : ℍ ≃ᵢ ℍ) (V (sideCorner i j)) = if endpointNumber E j = 0 then x else y

variable {X : Surface} {E : EdgeDomain ≃ₜ EdgeDomain} {V : Fin 3 → ℍ} {i : Fin 3} {x y : ℍ}

/-- The third vertex after the same translation that aligns the edge. -/
def SlotDevelopment.apex (P : SlotDevelopment X E V i x y) : ℍ :=
  (P.motion : ℍ ≃ᵢ ℍ) (V (i + 2))

private theorem determinant_side (V : Fin 3 → ℍ) (i : Fin 3) :
    determinant (V i) (V (i + 1)) (V (i + 2)) = determinant (V 0) (V 1) (V 2) := by
  fin_cases i
  · rfl
  · exact determinant_cyclic (V 0) (V 1) (V 2)
  · exact (determinant_cyclic (V 1) (V 2) (V 0)).trans (determinant_cyclic (V 0) (V 1) (V 2))

private theorem endpoint_number_cases (E : EdgeDomain ≃ₜ EdgeDomain) (j : Fin 2) :
    endpointNumber E j = 0 ∨ endpointNumber E j = 1 := by
  classical
  unfold endpointNumber
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem endpoint_numbers_ne (E : EdgeDomain ≃ₜ EdgeDomain) : endpointNumber E 0 ≠ endpointNumber E 1 := by
  intro h
  have hs := attachingDirection_sq E
  unfold attachingDirection at hs
  rw [h, sub_self] at hs
  norm_num at hs

/-- The face sign times the actual attaching direction is the sign of
the developed triangle read from the common edge endpoints. -/
theorem SlotDevelopment.sign_from_edge (P : SlotDevelopment X E V i x y)
    (hV : determinant (V 0) (V 1) (V 2) ≠ 0) :
    determinant x y P.apex ≠ 0 ∧
      triangleSign (V 0) (V 1) (V 2) * attachingDirection E = triangleSign x y P.apex := by
  have hleft : (P.motion : ℍ ≃ᵢ ℍ) (V i) = if endpointNumber E 0 = 0 then x else y := by
    simpa [sideCorner] using P.endpoints 0
  have hright : (P.motion : ℍ ≃ᵢ ℍ) (V (i + 1)) = if endpointNumber E 1 = 0 then x else y := by
    simpa [sideCorner] using P.endpoints 1
  have hD : determinant ((P.motion : ℍ ≃ᵢ ℍ) (V i))
      ((P.motion : ℍ ≃ᵢ ℍ) (V (i + 1))) P.apex ≠ 0 := by
    rw [SlotDevelopment.apex]
    apply determinant_deck_ne X P.motion
    rw [determinant_side]
    exact hV
  have hsign : triangleSign ((P.motion : ℍ ≃ᵢ ℍ) (V i))
      ((P.motion : ℍ ≃ᵢ ℍ) (V (i + 1))) P.apex = triangleSign (V 0) (V 1) (V 2) := by
    rw [SlotDevelopment.apex, triangleSign_deck]
    simp only [triangleSign, determinant_side V i]
  have hne := endpoint_numbers_ne E
  rcases endpoint_number_cases E 0 with h0 | h0 <;> rcases endpoint_number_cases E 1 with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · rw [if_pos h0] at hleft
    have h1' : endpointNumber E 1 ≠ 0 := fun h => one_ne_zero (h1.symm.trans h)
    rw [if_neg h1'] at hright
    rw [hleft, hright] at hD hsign
    refine ⟨hD, ?_⟩
    rw [← hsign]
    norm_num [attachingDirection, h0, h1]
  · have h0' : endpointNumber E 0 ≠ 0 := fun h => one_ne_zero (h0.symm.trans h)
    rw [if_neg h0'] at hleft
    rw [if_pos h1] at hright
    rw [hleft, hright] at hD hsign
    have hxy : determinant x y P.apex ≠ 0 := by
      intro h
      exact hD (by rw [determinant_swap_edge, h, neg_zero])
    refine ⟨hxy, ?_⟩
    rw [← hsign, triangleSign_swap_edge hxy]
    norm_num [attachingDirection, h0, h1]
  · exact (hne (h0.trans h1.symm)).elim

end Bolza.TorusSideHandleSlotDevelopment
