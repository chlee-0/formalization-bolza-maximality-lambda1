/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceLabels
import Bolza.PaperSkeleton.BersDraft.CutMeshExistEndpoints
import Bolza.PaperSkeleton.BersDraft.CutMeshGlobalFaceIncidence
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceGeometry

open Set Model Geodesics Convexity
open CutMeshCellRealization CutMeshClosedFan CutMeshExistBoundaryStrata CutMeshExistCorners
open CutMeshExistEndpoints CutMeshExistFaceParameter CutMeshExistPieceLabels
open CutMeshExistSimplexBoundary CutMeshExistSlotClosure CutMeshExistSlotParameter
open CutMeshEqualityPantsEdgeInterval CutMeshFaceFibres CutMeshFaceSlots CutMeshGlobalFaceIncidence
open CutMeshPolygonMarks CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

def pieceCorner (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (q : PieceFace P k) (i : Fin 3) : pieceVertices P k :=
  ⟨cornerImage P q.val i, mem_range_self (q, i)⟩

theorem pieceSlotMap_vertex (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (s : PieceSlot P k) (j : Fin 2) :
    pieceSlotMap P s (StdSimplex.single j) = pieceVertex P k (pieceCorner P s.1 (sideCorner s.2 j)) :=
  Subtype.ext (fanSlotMap_vertex P s.1.val s.2 j)

theorem pieceSlotMap_open_image (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (s : PieceSlot P k) :
    pieceSlotMap P s '' positiveWeights = Subtype.val ⁻¹' openSlotImage P s.1.val s.2 := by
  ext y
  change y ∈ pieceSlotMap P s '' positiveWeights ↔ y.val ∈ openSlotImage P s.1.val s.2
  rw [← fanSlotMap_open_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, hty⟩
    exact ⟨t, ht, Subtype.ext hty⟩

theorem pieceSlotMap_range (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (s : PieceSlot P k) :
    range (pieceSlotMap P s) = Subtype.val ⁻¹' closedSlotImage P s.1.val s.2 := by
  ext y
  change y ∈ range (pieceSlotMap P s) ↔ y.val ∈ closedSlotImage P s.1.val s.2
  rw [← fanSlotMap_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_range_self t
  · rintro ⟨t, hty⟩
    exact ⟨t, Subtype.ext hty⟩

theorem pieceSlot_open_fiber (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (s : PieceSlot P k) {t : EdgeDomain} (ht : t ∈ positiveWeights)
    (u : EdgeDomain) (he : pieceSlotMap P s t = pieceSlotMap P s u) : t = u := by
  have hp : fanSlotMap P s.1.val s.2 t = fanSlotMap P s.1.val s.2 u :=
    congrArg (fun y : P.core.piece k => y.val) he
  rcases edge_positive_or_vertex u with hu | ⟨j, rfl⟩
  · exact fanSlotMap_injOn P s.1.val s.2 ht hu hp
  · have hm : fanSlotMap P s.1.val s.2 t ∈ openSlotImage P s.1.val s.2 := by
      rw [← fanSlotMap_open_image]
      exact mem_image_of_mem _ ht
    rw [hp, fanSlotMap_vertex] at hm
    exact (cornerImage_not_mem_openSlot P s.1.val s.1.val s.2 (sideCorner s.2 j) hm).elim

theorem pieceFace_open_fiber (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (q : PieceFace P k) {t : FaceDomain} (ht : t ∈ positiveWeights)
    (u : FaceDomain) (he : pieceFaceMap P q t = pieceFaceMap P q u) : t = u := by
  have hp : closedFaceMap P q.val (fanSimplexChart P q.val t) =
      closedFaceMap P q.val (fanSimplexChart P q.val u) :=
    congrArg (fun y : P.core.piece k => y.val) he
  have hm := (fanSimplexChart_interior P q.val t).mpr ht
  exact (fanSimplexChart P q.val).injective
    (Subtype.ext (faceLift_eq_of_interior_contact P (q := q.val) (r := q.val)
      (u := fanSimplexChart P q.val t) (v := fanSimplexChart P q.val u) hm hp))

/-- An open face cannot meet any of the closed edges, including its own sides. -/
theorem openFace_disjoint_pieceSlot (P : MarkedPolygonFamily A D x)
    {k : Fin P.core.count} (q : PieceFace P k) (s : PieceSlot P k) :
    Disjoint (pieceFaceMap P q '' positiveWeights) (range (pieceSlotMap P s)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ ⟨w, hw⟩
  let u := fanSimplexChart P q.val t
  let v := slotPoint P s.1.val s.2 w
  have hu : u.val ∈ interior (faceDomain P q.val) := (fanSimplexChart_interior P q.val t).mpr ht
  have hv : v.val ∈ faceSlot P s.1.val s.2 := (slotChart P s.1.val s.2 w).property
  have he : closedFaceMap P q.val u = closedFaceMap P s.1.val v :=
    (congrArg (fun y : P.core.piece k => y.val) hw).symm
  have hqr := face_eq_of_interior_contact P (u := u) (v := v) hu he
  have huv := faceLift_eq_of_interior_contact P (u := u) (v := v) hu he
  have hb : v.val ∉ interior (faceDomain P s.1.val) :=
    ((faceBoundary_eq_iUnion_slots P s.1.val).symm.le (mem_iUnion.mpr ⟨s.2, hv⟩)).2
  have hvq : v.val ∈ interior (faceDomain P q.val) := huv ▸ hu
  have hsub : interior (faceDomain P q.val) ⊆ interior (faceDomain P s.1.val) := by
    intro z hz
    rwa [hqr] at hz
  exact hb (hsub hvq)

theorem pieceSlot_rim_vertex (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (s : PieceSlot P k) {t : EdgeDomain} (ht : t ∉ positiveWeights) :
    ∃ v : pieceVertices P k, pieceSlotMap P s t = pieceVertex P k v := by
  rcases edge_positive_or_vertex t with h | ⟨j, rfl⟩
  · exact (ht h).elim
  · exact ⟨pieceCorner P s.1 (sideCorner s.2 j), pieceSlotMap_vertex P s j⟩

theorem pieceFace_rim_slot (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (q : PieceFace P k) {t : FaceDomain} (ht : t ∉ positiveWeights) :
    ∃ i : Fin 3, pieceFaceMap P q t ∈ range (pieceSlotMap P (q, i)) := by
  rcases CutMeshEqualityPantsSimplexSides.face_positive_or_side t with h | ⟨i, u, rfl⟩
  · exact (ht h).elim
  · exact ⟨i, u, Subtype.ext (fanSimplexMap_side P q.val i u).symm⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceGeometry
