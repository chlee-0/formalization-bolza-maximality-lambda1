/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBaseBoundaryLabel
public import Bolza.PaperSkeleton.BersDraft.CutMeshOpenBaseTransport
public import Bolza.PaperSkeleton.BersDraft.CutMeshRadialSlotImages

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshGlobalBaseIncidence

open Set Model Geodesics
open CutMeshBaseBoundaryLabel CutMeshClosedBase CutMeshClosedFan CutMeshFaceFibres CutMeshFanBases
open CutMeshOpenBaseTransport CutMeshPolygonMarks CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem closedFaceMap_eq_of_matched_base_points (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u p : faceDomain P q} {v t : faceDomain P r}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v.val ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (hp : p.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (ht : t.val ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (he : closedFaceMap P q u = closedFaceMap P r v)
    (g : X.group) (hgt : (g : ℍ ≃ᵢ ℍ) p.val = t.val) :
    closedFaceMap P q p = closedFaceMap P r t := by
  apply (closedFaceMap_eq_iff_deck_and_boundary P q r p t).mpr
  refine ⟨⟨g, hgt⟩, fun a => ?_⟩
  rw [(openBase_boundary_label_iff P hu hp a).symm, (openBase_boundary_label_iff P hv ht a).symm, he]

/-- Two open base-slot images that meet are equal in the cut. The
identification uses the same signed cuff label throughout each base. -/
theorem baseSlotImage_eq_of_contact (P : MarkedPolygonFamily A D x) {q r : FanFace P}
    (h : (openSlotImage P q 1 ∩ openSlotImage P r 1).Nonempty) :
    openSlotImage P q 1 = openSlotImage P r 1 := by
  obtain ⟨_, ⟨u, hu, huY⟩, ⟨v, hv, hvY⟩⟩ := h
  change u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2) at hu
  change v.val ∈ openSpoke (baseLeft r.2) (baseRight r.2) at hv
  have he := huY.trans hvY.symm
  obtain ⟨g, _, hspoke⟩ := openBases_transport_of_contact P hu hv he
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    change p.val ∈ openSpoke (baseLeft q.2) (baseRight q.2) at hp
    have ht : (g : ℍ ≃ᵢ ℍ) p.val ∈ openSpoke (baseLeft r.2) (baseRight r.2) :=
      hspoke ▸ mem_image_of_mem (g : ℍ ≃ᵢ ℍ) hp
    let t : faceDomain P r := ⟨(g : ℍ ≃ᵢ ℍ) p.val, openBase_subset_faceDomain P r ht⟩
    exact ⟨t, ht, (closedFaceMap_eq_of_matched_base_points P (p := p) (t := t)
      hu hv hp ht he g rfl).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    change t.val ∈ openSpoke (baseLeft r.2) (baseRight r.2) at ht
    have ht' : t.val ∈ (g : ℍ ≃ᵢ ℍ) '' openSpoke (baseLeft q.2) (baseRight q.2) :=
      hspoke.symm ▸ ht
    obtain ⟨z, hz, hgz⟩ := ht'
    let p : faceDomain P q := ⟨z, openBase_subset_faceDomain P q hz⟩
    exact ⟨p, hz, closedFaceMap_eq_of_matched_base_points P (p := p) (t := t)
      hu hv hz ht he g hgz⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshGlobalBaseIncidence
