/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCuffProjectionFill
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceSlots
import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseSlotContact
import Bolza.PaperSkeleton.BersDraft.CutMeshGlobalFaceIncidence
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedBaseSlots

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceFibres CutMeshFanBases CutMeshPolygonMarks
open CutMeshExistBaseSlotContact CutMeshExistCuffFacePatch CutMeshExistCuffProjectionFill
open CutMeshExistPieceSlots CutMeshExistSignedNeighborhood CutMeshExistSlotClosure
open CutMeshGlobalFaceIncidence CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open CutTopologyPolygonClosedIncidence CutTopologyPolygonInteriorDomain
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem face_eq_of_offCuff_interior_projection (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {z w : ℍ} (hz : z ∈ interior (faceDomain P q))
    (hw : w ∈ interior (faceDomain P r)) (he : X.projection z = X.projection w)
    (ho : X.projection z ∈ cuffComplement c) : q = r := by
  let u : faceDomain P q := ⟨z, interior_subset hz⟩
  let v : faceDomain P r := ⟨w, interior_subset hw⟩
  let p := fanPolygonPoint P q u
  let t := fanPolygonPoint P r v
  have hp : polygonProjection p = X.projection z :=
    congrArg X.projection (polygonLift_fanPolygonPoint P q u)
  have ht : polygonProjection t = X.projection w :=
    congrArg X.projection (polygonLift_fanPolygonPoint P r v)
  have hc : closedFaceMap P q u = closedFaceMap P r v :=
    (closedMap_eq_iff_offCuff (P.closedMap q.1) (P.closedMap r.1) p t
      (hp.symm ▸ ho) ((he.trans ht.symm) ▸ ho)).mpr (hp.trans (he.trans ht.symm))
  exact face_eq_of_interior_contact P (q := q) (r := r) (u := u) (v := v) hz hc

/-- Two open bases meeting in one signed copy of a cuff come from the same
face. Each native chart fills a common strict side in the cuff collar. -/
theorem face_eq_of_signedBase_contact (P : MarkedPolygonFamily A D x) {q r : FanFace P}
    {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v.val ∈ openSpoke (baseLeft r.2) (baseRight r.2))
    (he : closedFaceMap P q u = closedFaceMap P r v) (a : Fin 3 × Bool)
    (ha : closedFaceMap P q u ∈ boundary D a) : q = r := by
  have hp := native_projection_eq_of_closedFace_contact P (q := q) (r := r) (u := u) (v := v) he
  obtain ⟨U, hUo, huU, hU⟩ := exists_cuff_neighborhood_filled_by_face P q u hu a ha
  obtain ⟨V, hVo, hvV, hV⟩ := exists_cuff_neighborhood_filled_by_face P r v hv a (he ▸ ha)
  have hN : U ∩ V ∈ 𝓝 (X.projection u.val) := (hUo.inter hVo).mem_nhds ⟨huU, hp.symm ▸ hvV⟩
  obtain ⟨W, _, _, hW, _, y, hy, hs⟩ :=
    exists_signed_neighborhood D a (projection_mem_cuff_of_closedFace_label P q u a ha) hN
  obtain ⟨z, hz, hzY⟩ := hU ⟨(hW hy).1, hs⟩
  obtain ⟨w, hw, hwY⟩ := hV ⟨(hW hy).2, hs⟩
  exact face_eq_of_offCuff_interior_projection P hz hw (hzY.trans hwY.symm)
    (hzY.symm ▸ signedOpenHalf_subset_offCuff D a hs)

private theorem signedBaseSlot_eq (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (a : Fin 3 × Bool) (hb : openSlotImage P q 1 ⊆ boundary D a) (s : MatchingSlots P q 1) :
    s = ⟨(q, 1), rfl⟩ := by
  rcases s with ⟨⟨r, j⟩, he⟩
  have hj : j = 1 := matchedBaseSlot_index P (q := q) (r := r) he
  subst j
  obtain ⟨y, hy⟩ := openSlotImage_nonempty P q 1
  have hy' : y ∈ openSlotImage P r 1 := he.symm ▸ hy
  have ha := hb hy
  obtain ⟨u, hu, huY⟩ := hy
  obtain ⟨v, hv, hvY⟩ := hy'
  have heq := face_eq_of_signedBase_contact P (q := q) (r := r) (u := u) (v := v)
    hu hv (huY.trans hvY.symm) a (huY.symm ▸ ha)
  exact Subtype.ext (Prod.ext heq.symm rfl)

theorem pieceSignedBaseSlot_card_one (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (a : Fin 3 × Bool) (hb : openSlotImage P q 1 ⊆ boundary D a) :
    Nat.card (PieceMatchingSlots P q 1) = 1 := by
  rw [Nat.card_congr (pieceMatchingSlotsEquiv P q 1).symm]
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun s t => (signedBaseSlot_eq P q a hb s).trans (signedBaseSlot_eq P q a hb t).symm⟩,
    ⟨⟨(q, 1), rfl⟩⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedBaseSlots
