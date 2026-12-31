/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSimplexBoundary
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistBoundaryStrata

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceLabels

open Set Model Geodesics
open CutMeshCellRealization CutMeshClosedFan CutMeshExistCorners CutMeshExistFaceParameter
open CutMeshExistSlotParameter CutMeshPolygonMarks CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- Faces retain their polygon and marked-base labels. -/
abbrev PieceFace (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) :=
  {q : FanFace P // P.component q.1 = k}

/-- Slots retain their incidence labels before passing to actual open edges. -/
abbrev PieceSlot (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) :=
  PieceFace P k × Fin 3

def pieceVertices (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) : Set X.carrier :=
  range (fun s : PieceSlot P k => cornerImage P s.1.val s.2)

def pieceEdges (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) : Set (Set X.carrier) :=
  range (fun s : PieceSlot P k => openSlotImage P s.1.val s.2)

theorem pieceFace_finite (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) :
    Finite (PieceFace P k) := by
  letI fanFacesFinite : Finite (FanFace P) := fanFace_finite P
  infer_instance

theorem pieceVertices_finite (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) :
    (pieceVertices P k).Finite := by
  letI pieceFacesFinite : Finite (PieceFace P k) := pieceFace_finite P k
  exact finite_range _

theorem pieceEdges_finite (P : MarkedPolygonFamily A D x) (k : Fin P.core.count) :
    (pieceEdges P k).Finite := by
  letI pieceFacesFinite : Finite (PieceFace P k) := pieceFace_finite P k
  exact finite_range _

def edgeRepresentative (P : MarkedPolygonFamily A D x) (k : Fin P.core.count)
    (e : pieceEdges P k) : PieceSlot P k :=
  Classical.choose e.property

theorem edgeRepresentative_image (P : MarkedPolygonFamily A D x) (k : Fin P.core.count)
    (e : pieceEdges P k) :
    openSlotImage P (edgeRepresentative P k e).1.val (edgeRepresentative P k e).2 = e.val :=
  Classical.choose_spec e.property

theorem closedFaceMap_mem_piece (P : MarkedPolygonFamily A D x)
    {k : Fin P.core.count} (q : PieceFace P k) (u : faceDomain P q.val) :
    closedFaceMap P q.val u ∈ P.core.piece k := by
  have h := P.inPiece q.val.1 (mem_range_self (fanPolygonPoint P q.val u))
  rwa [q.property] at h

def pieceVertex (P : MarkedPolygonFamily A D x) (k : Fin P.core.count)
    (v : pieceVertices P k) : P.core.piece k :=
  ⟨v.val, by
    obtain ⟨s, hs⟩ := v.property
    rw [← hs]
    exact closedFaceMap_mem_piece P s.1 (cornerPoint P s.1.val s.2)⟩

def pieceFaceMap (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (q : PieceFace P k) : C(FaceDomain, P.core.piece k) :=
  ⟨fun t => ⟨fanSimplexMap P q.val t, closedFaceMap_mem_piece P q (fanSimplexChart P q.val t)⟩,
    (fanSimplexMap P q.val).continuous.subtype_mk _⟩

def pieceSlotMap (P : MarkedPolygonFamily A D x) {k : Fin P.core.count}
    (s : PieceSlot P k) : C(EdgeDomain, P.core.piece k) :=
  ⟨fun t => ⟨fanSlotMap P s.1.val s.2 t, closedFaceMap_mem_piece P s.1 (slotPoint P s.1.val s.2 t)⟩,
    (fanSlotMap P s.1.val s.2).continuous.subtype_mk _⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceLabels
