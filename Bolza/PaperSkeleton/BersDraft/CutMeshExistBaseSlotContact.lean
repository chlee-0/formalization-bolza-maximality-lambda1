/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotClosure
public import Bolza.PaperSkeleton.BersDraft.CutMeshGlobalBaseIncidence
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseSlotContact

open Set Model Geodesics
open CutMeshBaseBoundaryLabel CutMeshBaseCuffTrace CutMeshClosedFan CutMeshClosedBase
open CutMeshExistSlotClosure CutMeshFaceFibres CutMeshFanBases
open CutMeshGlobalBaseIncidence CutMeshPolygonMarks CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open Straightening.Simplicity ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem matchedBaseSlot_index (P : MarkedPolygonFamily A D x) {q r : FanFace P} {j : Fin 3}
    (he : openSlotImage P r j = openSlotImage P q 1) : j = 1 := by
  by_contra hj
  obtain ⟨y, hy⟩ := openSlotImage_nonempty P q 1
  exact Set.disjoint_left.mp (radialSlotImage_disjoint_base P (q := r) (r := q) hj)
    (he.symm ▸ hy) hy

theorem native_projection_eq_of_closedFace_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hc : closedFaceMap P q u = closedFaceMap P r v) : X.projection u.val = X.projection v.val :=
  (projection_eq_iff_deck X u.val v.val).mpr
    ((closedFaceMap_eq_iff_deck_and_boundary P q r u v).mp hc).1

/-- Off the cuffs, a contact of the projected native bases is also a
contact in the compact cut. -/
theorem baseSlotImage_eq_of_offCuff_projection (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u v : ℍ}
    (hu : u ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (ho : X.projection u ∈ cuffComplement c) (he : X.projection u = X.projection v) :
    openSlotImage P q 1 = openSlotImage P r 1 := by
  let a : faceDomain P q := ⟨u, openBase_subset_faceDomain P q hu⟩
  let b : faceDomain P r := ⟨v, openBase_subset_faceDomain P r hv⟩
  have ho' : X.projection b.val ∈ cuffComplement c := he ▸ ho
  have hab : closedFaceMap P q a = closedFaceMap P r b := by
    apply (closedFaceMap_eq_iff_deck_and_boundary P q r a b).mpr
    refine ⟨(projection_eq_iff_deck X u v).mp he, fun t => ?_⟩
    exact ⟨fun ht => (ho ((closedFaceMap_mem_boundary_union_iff P q a).mp
      (mem_iUnion.mpr ⟨t, ht⟩))).elim,
      fun ht => (ho' ((closedFaceMap_mem_boundary_union_iff P r b).mp
        (mem_iUnion.mpr ⟨t, ht⟩))).elim⟩
  exact baseSlotImage_eq_of_contact P (q := q) (r := r)
    ⟨closedFaceMap P q a, ⟨a, hu, rfl⟩, ⟨b, hv, hab.symm⟩⟩

theorem openBase_offCuff_of_no_boundary_label (P : MarkedPolygonFamily A D x)
    (q : FanFace P) {u : ℍ} (hu : u ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hb : ¬ ∃ t : Fin 3 × Bool, openSlotImage P q 1 ⊆ boundary D t) :
    X.projection u ∈ cuffComplement c := by
  intro h
  let a : faceDomain P q := ⟨u, openBase_subset_faceDomain P q hu⟩
  have ha := (closedFaceMap_mem_boundary_union_iff P q a).mpr h
  obtain ⟨t, ht⟩ := mem_iUnion.mp ha
  apply hb
  refine ⟨t, ?_⟩
  rintro _ ⟨b, hbOpen, rfl⟩
  exact closedBase_mapsTo_boundary_of_contact P (q := q) (u := a) hu ht
    ((spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hbOpen))

end Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseSlotContact
