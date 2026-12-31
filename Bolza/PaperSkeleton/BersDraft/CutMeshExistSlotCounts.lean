/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedBaseSlots
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistInteriorBaseSlots
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotCounts

open Set Model Geodesics
open CutMeshClosedFan CutMeshPolygonMarks CutMeshRadialSlotImages
open CutMeshExistInteriorBaseSlots CutMeshExistPieceSlots CutMeshExistRadialSlots
open CutMeshExistSignedBaseSlots CutMeshExistSlotClosure
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

open scoped Classical in
/-- The number of incident slots of an actual open edge in its component. -/
theorem pieceMatchingSlots_card (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    Nat.card (PieceMatchingSlots P q i) =
      (if ∃ a : Fin 3 × Bool, openSlotImage P q i ⊆ boundary D a then 1 else 2) := by
  classical
  by_cases hi : i = 1
  · subst i
    by_cases h : ∃ a : Fin 3 × Bool, openSlotImage P q 1 ⊆ boundary D a
    · rw [if_pos h]
      obtain ⟨a, ha⟩ := h
      exact pieceSignedBaseSlot_card_one P q a ha
    · rw [if_neg h]
      exact pieceInteriorBaseSlot_card_two P q h
  · have h : ¬ ∃ a : Fin 3 × Bool, openSlotImage P q i ⊆ boundary D a := by
      rintro ⟨a, ha⟩
      obtain ⟨y, hy⟩ := openSlotImage_nonempty P q i
      exact Set.disjoint_left.mp (radialSlot_disjoint_cutBoundary P q i hi) hy
        (mem_iUnion.mpr ⟨a, ha hy⟩)
    rw [if_neg h]
    exact pieceRadialSlot_card_two P q i hi

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotCounts
