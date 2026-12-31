/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotFibres

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotInterior

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceFibres CutMeshGlobalFaceIncidence CutMeshPolygonMarks
open CutMeshExistPieceLabels CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshEqualityPantsCutSlotFibres CutMeshEqualityPantsNativeEdgeSupport
open CutMeshEqualityPantsNativeRefinedIncidence CutMeshEqualityPantsNativeFineFan
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeSideSlots CutMeshEqualityPantsRefinedSimplexSides
open CutMeshTriangleBoundary CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n : ℕ}

private def nativeSlotToCut (q : PieceFace P k)
    {u : faceDomain P q.val} {a b : ℍ} (hw : u.val ∈ openSpoke a b) :
    DescendantSideSlots (fanTriangle P q.val) n s(a, b) →
      CutEdgeSlotsAt P k n (closedFaceMap P q.val u) :=
  fun ⟨⟨S, i⟩, h⟩ => ⟨(⟨q, S⟩, i), u,
    (openSpoke_eq_of_pair_eq ((sidePair_nativeCorners S.val i).symm.trans h)).symm.le hw, rfl⟩

private theorem nativeSlotToCut_inj (q : PieceFace P k)
    {u : faceDomain P q.val} {a b : ℍ} (hw : u.val ∈ openSpoke a b) :
    Function.Injective (nativeSlotToCut (P := P) (n := n) q hw) := by
  rintro ⟨⟨S, i⟩, hS⟩ ⟨⟨U, j⟩, hU⟩ h
  have hEq := congrArg Subtype.val h
  change ((⟨q, S⟩ : RefinedFace P k n), i) = (⟨q, U⟩, j) at hEq
  have hp : (⟨q, S⟩ : RefinedFace P k n) = ⟨q, U⟩ := congrArg Prod.fst hEq
  have he : S = U := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  have hi : i = j := congrArg (fun p : RefinedFace P k n × Fin 3 => p.2) hEq
  exact Subtype.ext (Prod.ext he hi)

private theorem nativeSlotToCut_surj (q : PieceFace P k)
    {S : NativeTriangle} (hS : S ∈ (fanTriangle P q.val).descendants n)
    {u : faceDomain P q.val} {a b : ℍ} (he : s(a, b) ∈ triangleEdges S)
    (hw : u.val ∈ openSpoke a b) (hi : u.val ∈ interior (faceDomain P q.val)) :
    Function.Surjective (nativeSlotToCut (P := P) (n := n) q hw) := by
  rintro ⟨⟨⟨r, U⟩, j⟩, v, hv, h⟩
  have hr : q = r := Subtype.ext (face_eq_of_interior_contact P hi h.symm)
  have huv := faceLift_eq_of_interior_contact P hi h.symm
  subst r
  have hj : u.val ∈ openSpoke (nativeCorner U.val j) (nativeCorner U.val (j + 1)) := by
    rw [huv]
    exact hv
  have hpair : s(nativeCorner U.val j, nativeCorner U.val (j + 1)) = s(a, b) :=
    descendant_edges_eq_of_open_contact n
      (CutMeshFanCoverage.fanTriangle_determinant_ne P q.val.1 q.val.2) U.property hS
      (cyclicSlot_mem U.val j) he hj hw
  exact ⟨⟨(U, j), (sidePair_nativeCorners U.val j).trans hpair⟩, Subtype.ext rfl⟩

/-- Over a parent interior point, the cut edge has exactly its two
native side occurrences. -/
theorem cut_edge_slot_card_of_parent_interior (q : PieceFace P k)
    {S : NativeTriangle} (hS : S ∈ (fanTriangle P q.val).descendants n)
    {u : faceDomain P q.val} {a b : ℍ} (he : s(a, b) ∈ triangleEdges S)
    (hw : u.val ∈ openSpoke a b) (hi : u.val ∈ interior (faceDomain P q.val)) :
    Nat.card (CutEdgeSlotsAt P k n (closedFaceMap P q.val u)) = 2 := by
  let e := Equiv.ofBijective (nativeSlotToCut (P := P) (n := n) q hw)
    ⟨nativeSlotToCut_inj q hw, nativeSlotToCut_surj q hS he hw hi⟩
  rw [← Nat.card_congr e]
  exact (descendant_edge_side_slots_card n
    (CutMeshFanCoverage.fanTriangle_determinant_ne P q.val.1 q.val.2) hS he hw).trans
    (if_pos hi)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotInterior
