/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideCounts
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWCells
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotLabels
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotCounts
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotBoundaryLabels
import Bolza.PaperSkeleton.BersDraft.CutMeshBaseCuffTrace
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonCollarSign

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotFibres

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshPolygonMarks CutMeshGlobalFaceIncidence
open CutMeshBaseCuffTrace CutMeshFaceFibres CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshExistSlotBoundaryLabels
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeEdgeRefinement
open CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeSideSlots CutMeshEqualityPantsRefinedFanSlots
open CutMeshEqualityPantsNativeFineFan CutMeshEqualityPantsRefinedSimplexSides
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open CutTopologyPolygonCollarSign ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

abbrev CutEdgeSlotsAt (P : MarkedPolygonFamily A D x) (k : Fin P.core.count)
    (n : ℕ) (y : X.carrier) :=
  {p : RefinedFace P k n × Fin 3 // y ∈ refinedOpenEdgeImage p.1 p.2}

theorem sidePair_nativeCorners (S : NativeTriangle) (i : Fin 3) :
    nativeSidePair S i = s(nativeCorner S i, nativeCorner S (i + 1)) :=
  nativeSidePair_as_corners S i

theorem parent_slot_unique_at_open_point (P : MarkedPolygonFamily A D x)
    (q : FanFace P) {i j : Fin 3} {w : ℍ}
    (hi : w ∈ openFaceSlot P q i) (hj : w ∈ openFaceSlot P q j) : i = j := by
  have hd := CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2
  have hpair := edge_eq_of_open_contact_with_side (fanTriangle P q) hd
    (fan_slot_edge P q j) (fan_slot_edge P q i) hi ((openFaceSlot_eq_sdiff P q j).le hj).1
  apply nativeSidePair_injective (fanTriangle P q) hd
  rw [sidePair_nativeCorners, sidePair_nativeCorners]
  exact hpair

theorem open_slot_point_not_in_parent_interior (P : MarkedPolygonFamily A D x)
    (q : FanFace P) {i : Fin 3} {w : ℍ} (hw : w ∈ openFaceSlot P q i) :
    w ∉ interior (faceDomain P q) :=
  ((faceBoundary_eq_iUnion_slots P q).symm.le
    (mem_iUnion.mpr ⟨i, ((openFaceSlot_eq_sdiff P q i).le hw).1⟩)).2

theorem parent_interior_cut_point_not_on_cuff (P : MarkedPolygonFamily A D x)
    (q : FanFace P) {u : faceDomain P q} (hu : u.val ∈ interior (faceDomain P q))
    (a : Fin 3 × Bool) : closedFaceMap P q u ∉ boundary D a := by
  intro h
  have hp := (closedFaceMap_mem_boundary_union_iff P q u).mp (mem_iUnion.mpr ⟨a, h⟩)
  exact (projection_mem_cuffComplement_of_coordinates_mem_interior (P.center q.1).property.1
    (coordinates_mem_regionInterior_of_mem_faceInterior P q hu)) hp

theorem open_slot_image_subset_cuff_iff (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (i : Fin 3) {u : faceDomain P q} (hu : u.val ∈ openFaceSlot P q i)
    (a : Fin 3 × Bool) :
    openSlotImage P q i ⊆ boundary D a ↔ closedFaceMap P q u ∈ boundary D a := by
  constructor
  · exact fun h => h ⟨u, hu, rfl⟩
  · rintro h _ ⟨v, hv, rfl⟩
    exact (openSlot_boundary_label_iff P (q := q) (i := i) (u := u) (v := v) hu hv a).mp h

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotFibres
