/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceSlots

open Set Model Geodesics
open CutMeshClosedFan CutMeshExistSlotClosure
open CutMeshPolygonMarks CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- The slot occurrences of an actual open edge, before restricting to
the component that contains it. -/
abbrev MatchingSlots (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :=
  {s : FanFace P × Fin 3 // openSlotImage P s.1 s.2 = openSlotImage P q i}

abbrev PieceMatchingSlots (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :=
  {s : {r : FanFace P // P.component r.1 = P.component q.1} × Fin 3 //
    openSlotImage P s.1.val s.2 = openSlotImage P q i}

private theorem openSlotImage_subset_piece (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (i : Fin 3) : openSlotImage P q i ⊆ P.core.piece (P.component q.1) := by
  rintro _ ⟨u, _, rfl⟩
  exact P.inPiece q.1 (mem_range_self (fanPolygonPoint P q u))

theorem component_eq_of_slot_match (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} (he : openSlotImage P r j = openSlotImage P q i) :
    P.component r.1 = P.component q.1 := by
  by_contra hn
  obtain ⟨y, hy⟩ := openSlotImage_nonempty P r j
  exact Set.disjoint_left.mp (P.core.piece_disjoint hn) (openSlotImage_subset_piece P r j hy)
    (openSlotImage_subset_piece P q i (he ▸ hy))

def pieceMatchingSlotsEquiv (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    MatchingSlots P q i ≃ PieceMatchingSlots P q i where
  toFun s := ⟨(⟨s.val.1, component_eq_of_slot_match P s.property⟩, s.val.2), s.property⟩
  invFun s := ⟨(s.val.1.val, s.val.2), s.property⟩
  left_inv := by rintro ⟨⟨r, j⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨⟨r, hr⟩, j⟩, h⟩; rfl

end Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceSlots
