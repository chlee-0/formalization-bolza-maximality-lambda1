/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotFibres
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSlotRefinement
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSlotUnique

open Set Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshExistPieceLabels CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshEqualityPantsCutSlotFibres CutMeshEqualityPantsNativeEdgeRefinement
open CutMeshEqualityPantsNativeFineFan CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeSideCounts CutMeshEqualityPantsNativeSideSlots
open CutMeshEqualityPantsNativeSlotRefinement CutMeshEqualityPantsRefinedFanSlots
open CutMeshEqualityPantsRefinedSlotLabels CutMeshEqualityPantsRefinedSubedgeTransport
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n : ℕ}

/-- Each prescribed native subedge has a unique actual descendant
triangle-side occurrence on its parent slot. -/
theorem parent_subedge_has_unique_native_slot (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (n : ℕ) {a b : ℍ}
    (he : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1))) :
    ∃! p : (fanTriangle P q).descendants n × Fin 3, nativeSidePair p.1.val p.2 = s(a, b) := by
  classical
  obtain ⟨S, hS, hp⟩ := refined_fan_slot_is_descendant_edge P q i n he
  have hc : Nat.card (DescendantSideSlots (fanTriangle P q) n s(a, b)) = 1 := by
    rw [descendant_side_slots_card_of_parent_refinement n
      (CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2) hS hp]
    exact if_pos ⟨_, _, fan_slot_edge P q i, he⟩
  obtain ⟨u, hu⟩ := Nat.card_eq_one_iff_exists.mp hc
  exact ⟨u.val, u.property, fun p hp' => congrArg Subtype.val (hu ⟨p, hp'⟩)⟩

/-- Cut contact in two subedges on the same original slot identifies
their two native triangle-side occurrences. -/
theorem native_slots_eq_of_same_parent_slot_contact (q : PieceFace P k) (i : Fin 3)
    {S U : (fanTriangle P q.val).descendants n} {j l : Fin 3} {y : X.carrier}
    (hS : nativeSidePair S.val j ∈ edgePairs n (faceCorner P q.val i) (faceCorner P q.val (i + 1)))
    (hU : nativeSidePair U.val l ∈ edgePairs n (faceCorner P q.val i) (faceCorner P q.val (i + 1)))
    (hyS : y ∈ refinedOpenEdgeImage (⟨q, S⟩ : RefinedFace P k n) j)
    (hyU : y ∈ refinedOpenEdgeImage (⟨q, U⟩ : RefinedFace P k n) l) :
    (S, j) = (U, l) := by
  obtain ⟨v, hv, hvy⟩ := hyS
  obtain ⟨w, hw, hwy⟩ := hyU
  rw [sidePair_nativeCorners] at hS hU
  have hvi := refined_subedge_open_subset_slot P q.val i n hS hv
  have hwi := refined_subedge_open_subset_slot P q.val i n hU hw
  have he := native_slot_fibre_open_closed P q.val i hvi
    ((openFaceSlot_eq_sdiff P q.val i).le hwi).1 (hvy.trans hwy.symm)
  have hpair := slot_subedges_eq_of_open_contact P q.val i n hS hU hv (he.symm ▸ hw)
  obtain ⟨p, _, hu⟩ := parent_subedge_has_unique_native_slot P q.val i n hS
  have hhS : nativeSidePair S.val j =
      s(nativeCorner S.val j, nativeCorner S.val (j + 1)) := sidePair_nativeCorners S.val j
  have hhU : nativeSidePair U.val l =
      s(nativeCorner S.val j, nativeCorner S.val (j + 1)) :=
    (sidePair_nativeCorners U.val l).trans hpair.symm
  exact (hu (S, j) hhS).trans (hu (U, l) hhU).symm

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSlotUnique
