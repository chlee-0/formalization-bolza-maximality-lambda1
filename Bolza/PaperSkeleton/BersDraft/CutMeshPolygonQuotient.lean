/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshPolygonCover
public import Bolza.PaperSkeleton.BersDraft.CutMeshPolygonFibres
public import Bolza.PaperSkeleton.BersDraft.CutMeshPolygonMarks
import Bolza.PaperSkeleton.BersDraft.CutTopologyNativeFanCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshPolygonQuotient

open Set Topology Model Geodesics
open CutMeshPolygonCover CutMeshPolygonFibres CutMeshPolygonMarks
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCellRegions
open CutTopologyPolygonBoundary CutTopologyPolygonClosedMap CutTopologyPolygonInteriorDomain
open CutTopologyNativeFanCover CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

abbrev PolygonPoints (P : MarkedPolygonFamily A D x) :=
  Σ R : regions A x, weakRegion A x (P.center R).val

def polygonPoint (P : MarkedPolygonFamily A D x) (p : PolygonPoints P) : truncatedCore D :=
  ⟨(P.closedMap p.1).map p.2,
    piece_subset_core P.core (P.component p.1) (P.inPiece p.1 (mem_range_self p.2))⟩

theorem polygonPoint_continuous (P : MarkedPolygonFamily A D x) :
    Continuous (polygonPoint P) := by
  apply continuous_sigma_iff.mpr
  intro R
  exact (P.closedMap R).continuous_map.subtype_mk _

theorem polygonPoint_surjective (P : MarkedPolygonFamily A D x) :
    Function.Surjective (polygonPoint P) := by
  intro y
  have h : y.val ∈ ⋃ R, range (P.closedMap R).map :=
    (polygonUnion_eq_core P.center P.region_eq P.closedMap P.component P.inPiece).symm.le y.property
  obtain ⟨R, p, hp⟩ := mem_iUnion.mp h
  exact ⟨⟨R, p⟩, Subtype.ext hp⟩

theorem polygonPoint_eq_iff (P : MarkedPolygonFamily A D x) (p q : PolygonPoints P) :
    polygonPoint P p = polygonPoint P q ↔
      (∃ g : X.group, (g : ℍ ≃ᵢ ℍ) (polygonLift p.2) = polygonLift q.2) ∧
      (∀ a : Fin 3 × Bool, (polygonPoint P p).val ∈ boundary D a ↔
        (polygonPoint P q).val ∈ boundary D a) := by
  exact Subtype.ext_iff.trans (closedMap_eq_iff_deck_and_boundary
    (P.closedMap p.1) (P.closedMap q.1) (P.center p.1).property.2 (P.center q.1).property.2
    p.2 q.2)

theorem polygonPoint_quotient (P : MarkedPolygonFamily A D x) :
    IsQuotientMap (polygonPoint P) := by
  letI regionsFinite : Finite (regions A x) := (regions_finite A x).to_subtype
  letI polygonsCompact : ∀ R : regions A x, CompactSpace (weakRegion A x (P.center R).val) :=
    fun R => isCompact_iff_compactSpace.mp (weakRegion_compact A x (P.center R).val)
  have h : Continuous (polygonPoint P) := polygonPoint_continuous P
  exact h.isClosedMap.isQuotientMap h (polygonPoint_surjective P)

/-- The closed polygons with their labelled cut identifications realize the
actual compact core. -/
def polygonQuotientHomeomorph (P : MarkedPolygonFamily A D x) :
    Quotient (Setoid.ker (polygonPoint P)) ≃ₜ truncatedCore D :=
  IsQuotientMap.homeomorph (f := ⟨polygonPoint P, polygonPoint_continuous P⟩)
    (polygonPoint_quotient P)

end Bolza.PaperSkeleton.BersDraft.CutMeshPolygonQuotient
