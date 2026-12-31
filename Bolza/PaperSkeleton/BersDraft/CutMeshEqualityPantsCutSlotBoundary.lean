/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSlotUnique

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotBoundary

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshGlobalFaceIncidence CutMeshPolygonMarks
open CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutMeshExistPieceSlots CutMeshExistSlotCounts CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshEqualityPantsCutSlotFibres CutMeshEqualityPantsNativeEdgeRefinement
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeFineFan
open CutMeshEqualityPantsNativeRefinedIncidence CutMeshEqualityPantsNativeSideSlots
open CutMeshEqualityPantsNativeSlotUnique
open CutMeshEqualityPantsRefinedFanSlots CutMeshEqualityPantsRefinedSimplexSides
open CutMeshEqualityPantsRefinedSlotLabels
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {n : ℕ}

private theorem exists_matchingSlot_of_cutSide {q : FanFace P} {i : Fin 3}
    {u : faceDomain P q} (hu : u.val ∈ openFaceSlot P q i)
    (s : CutEdgeSlotsAt P (P.component q.1) n (closedFaceMap P q u)) :
    ∃ p : PieceMatchingSlots P q i, p.val.1 = s.val.1.1 ∧
      nativeSidePair s.val.1.2.val s.val.2 ∈
        edgePairs n (faceCorner P s.val.1.1.val p.val.2) (faceCorner P s.val.1.1.val (p.val.2 + 1)) := by
  rcases s with ⟨⟨⟨r, S⟩, j⟩, v, hv, h⟩
  have hvi : v.val ∉ interior (faceDomain P r.val) := by
    intro hi
    obtain ⟨hqr, huv⟩ := cut_contact_of_either_parent_interior P (Or.inr hi) h.symm
    have hmem : u.val ∈ interior (faceDomain P r.val) := huv.symm ▸ hi
    exact open_slot_point_not_in_parent_interior P q hu
      ((congrArg (fun z => interior (faceDomain P z)) hqr).symm.le hmem)
  obtain ⟨l, hl, hmatch⟩ := boundary_lift_on_matching_open_slot P hu hvi h.symm
  refine ⟨⟨(r, l), hmatch.symm⟩, rfl, ?_⟩
  rw [sidePair_nativeCorners]
  exact descendant_edge_on_side_of_open_contact n
    (CutMeshFanCoverage.fanTriangle_determinant_ne P r.val.1 r.val.2) S.property
    (fan_slot_edge P r.val l) (cyclicSlot_mem S.val j) hv ((openFaceSlot_eq_sdiff P r.val l).le hl).1

private def matchingSlotOfCutSide {q : FanFace P} {i : Fin 3}
    {u : faceDomain P q} (hu : u.val ∈ openFaceSlot P q i) :
    CutEdgeSlotsAt P (P.component q.1) n (closedFaceMap P q u) → PieceMatchingSlots P q i :=
  fun s => Classical.choose (exists_matchingSlot_of_cutSide hu s)

private theorem matchingSlotOfCutSide_spec {q : FanFace P} {i : Fin 3}
    {u : faceDomain P q} (hu : u.val ∈ openFaceSlot P q i)
    (s : CutEdgeSlotsAt P (P.component q.1) n (closedFaceMap P q u)) :
    (matchingSlotOfCutSide hu s).val.1 = s.val.1.1 ∧
      nativeSidePair s.val.1.2.val s.val.2 ∈
        edgePairs n (faceCorner P s.val.1.1.val (matchingSlotOfCutSide hu s).val.2)
          (faceCorner P s.val.1.1.val ((matchingSlotOfCutSide hu s).val.2 + 1)) :=
  Classical.choose_spec (exists_matchingSlot_of_cutSide hu s)

private theorem matchingSlotOfCutSide_inj {q : FanFace P} {i : Fin 3}
    {u : faceDomain P q} (hu : u.val ∈ openFaceSlot P q i) :
    Function.Injective (matchingSlotOfCutSide (n := n) hu) := by
  intro s t h
  let p := matchingSlotOfCutSide hu s
  have hs := matchingSlotOfCutSide_spec hu s
  obtain ⟨ht₁, ht₂⟩ := matchingSlotOfCutSide_spec hu t
  rw [← h] at ht₁ ht₂
  have he : s.val.1.1 = t.val.1.1 := hs.1.symm.trans ht₁
  rcases s with ⟨⟨⟨r, S⟩, j⟩, hS⟩
  rcases t with ⟨⟨⟨s, U⟩, l⟩, hU⟩
  change r = s at he
  subst s
  have hslot : (S, j) = (U, l) :=
    native_slots_eq_of_same_parent_slot_contact r p.val.2 hs.2 ht₂ hS hU
  exact Subtype.ext (congrArg (fun t : (fanTriangle P r.val).descendants n × Fin 3 =>
    ((⟨r, t.1⟩ : RefinedFace P (P.component q.1) n), t.2)) hslot)

private theorem matchingSlotOfCutSide_surj {q : FanFace P} {i : Fin 3}
    {u : faceDomain P q} {a b : ℍ}
    (he : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)))
    (hw : u.val ∈ openSpoke a b) (hu : u.val ∈ openFaceSlot P q i) :
    Function.Surjective (matchingSlotOfCutSide (n := n) hu) := by
  intro p
  let r := p.val.1
  let l := p.val.2
  obtain ⟨e, ⟨he', a', b', heq, v, hv, hvy⟩, _⟩ :=
    existsUnique_subedge_in_matching_slot P n he hw p.property
  have hp : s(a', b') ∈ edgePairs n (faceCorner P r.val l) (faceCorner P r.val (l + 1)) := heq.symm ▸ he'
  obtain ⟨⟨S, j⟩, hj, _⟩ := parent_subedge_has_unique_native_slot P r.val l n hp
  have hpair : s(nativeCorner S.val j, nativeCorner S.val (j + 1)) = s(a', b') :=
    (sidePair_nativeCorners S.val j).symm.trans hj
  have hv' := (openSpoke_eq_of_pair_eq hpair).symm.le hv
  let s : CutEdgeSlotsAt P (P.component q.1) n (closedFaceMap P q u) :=
    ⟨(⟨r, S⟩, j), v, hv', hvy⟩
  refine ⟨s, Subtype.ext (Prod.ext (matchingSlotOfCutSide_spec hu s).1 ?_)⟩
  have hm := (matchingSlotOfCutSide_spec hu s).2
  change nativeSidePair S.val j ∈ _ at hm
  rw [sidePair_nativeCorners] at hm
  apply parent_slot_unique_at_open_point P r.val
    (refined_subedge_open_subset_slot P r.val _ n hm hv')
    (refined_subedge_open_subset_slot P r.val l n hp hv)

open scoped Classical in
/-- Each occurrence of the matched parent slot contributes one actual
descendant triangle side to the cut edge. -/
theorem cut_edge_slot_card_of_parent_slot {q : FanFace P} {i : Fin 3}
    {u : faceDomain P q} {a b : ℍ}
    (he : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)))
    (hw : u.val ∈ openSpoke a b) :
    Nat.card (CutEdgeSlotsAt P (P.component q.1) n (closedFaceMap P q u)) =
      if ∃ a : Fin 3 × Bool, openSlotImage P q i ⊆ boundary D a then 1 else 2 := by
  have hu := refined_subedge_open_subset_slot P q i n he hw
  let e := Equiv.ofBijective (matchingSlotOfCutSide (n := n) hu)
    ⟨matchingSlotOfCutSide_inj hu, matchingSlotOfCutSide_surj he hw hu⟩
  exact (Nat.card_congr e).trans (pieceMatchingSlots_card P q i)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotBoundary
