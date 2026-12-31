/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialFan
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceSlots
import Bolza.PaperSkeleton.BersDraft.CutMeshBaseDeckOverlap
import Bolza.PaperSkeleton.BersDraft.CutMeshBaseCuffTrace
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialSlots

open Set Model Geodesics
open CutMeshBaseCuffTrace CutMeshBaseDeckOverlap CutMeshClosedFan CutMeshExistCorners CutMeshExistPieceSlots
open CutMeshExistRadialFan CutMeshExistSlotClosure CutMeshFaceSlots
open CutMeshFanBases CutMeshPolygonMarks CutMeshRadialIncidence CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCellRegions
open CutTopologyPolygonCollarSign CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem radialSlot_disjoint_cutBoundary (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (i : Fin 3) (hi : i ≠ 1) :
    Disjoint (openSlotImage P q i) (⋃ a : Fin 3 × Bool, boundary D a) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ hb
  have hI := radialPoint_mem_regionInterior P q (radialEnd_mem_frontier P q i)
    ((openFaceSlot_eq_radial P q i hi).le hu)
  exact (projection_mem_cuffComplement_of_coordinates_mem_interior (P.center q.1).property.1 hI)
    ((closedFaceMap_mem_boundary_union_iff P q u).mp hb)

private theorem openFaceSlot_subset_faceDomain (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (i : Fin 3) : openFaceSlot P q i ⊆ faceDomain P q :=
  ((openFaceSlot_eq_sdiff P q i).le.trans sdiff_subset).trans (faceSlot_subset_faceDomain P q i)

private theorem matchingRadial_eq_label (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} (hi : i ≠ 1)
    (he : openSlotImage P r j = openSlotImage P q i) :
    j ≠ 1 ∧ r.1 = q.1 ∧ radialEnd P r j = radialEnd P q i := by
  have hj : j ≠ 1 := by
    intro hj
    subst j
    obtain ⟨y, hy⟩ := openSlotImage_nonempty P q i
    exact Set.disjoint_left.mp (radialSlotImage_disjoint_base P (q := q) (r := r) hi) hy (he.symm ▸ hy)
  obtain ⟨y, ⟨u, hu, huY⟩⟩ := openSlotImage_nonempty P r j
  have hy : y ∈ openSlotImage P q i := he ▸ (show y ∈ openSlotImage P r j from ⟨u, hu, huY⟩)
  obtain ⟨v, hv, hvY⟩ := hy
  exact ⟨hj, radialContact_eq_label P (q := r) (r := q) (u := u) (v := v)
    (radialEnd_mem_frontier P r j) (radialEnd_mem_frontier P q i)
    ((openFaceSlot_eq_radial P r j hj).le hu) ((openFaceSlot_eq_radial P q i hi).le hv)
    (huY.trans hvY.symm)⟩

private theorem radialSlot_eq_of_same_endpoint (P : MarkedPolygonFamily A D x)
    (R : regions A x) (q r : fanBases P.marks R.val) {i j : Fin 3} (hi : i ≠ 1) (hj : j ≠ 1)
    (he : radialEnd P ⟨R, r⟩ j = radialEnd P ⟨R, q⟩ i) :
    openSlotImage P ⟨R, r⟩ j = openSlotImage P ⟨R, q⟩ i := by
  have hslot : openFaceSlot P ⟨R, r⟩ j = openFaceSlot P ⟨R, q⟩ i := by
    rw [openFaceSlot_eq_radial P _ j hj, openFaceSlot_eq_radial P _ i hi, he]
  obtain ⟨_, u, hu, rfl⟩ := openSlotImage_nonempty P ⟨R, q⟩ i
  have hu' : u.val ∈ openFaceSlot P ⟨R, r⟩ j := hslot.symm ▸ hu
  let v : faceDomain P ⟨R, r⟩ := ⟨u.val, openFaceSlot_subset_faceDomain P ⟨R, r⟩ j hu'⟩
  exact radialSlotImage_eq_of_contact P (q := ⟨R, r⟩) (r := ⟨R, q⟩) hj hi
    ⟨closedFaceMap P ⟨R, q⟩ u, ⟨v, hu', rfl⟩, ⟨u, hu, rfl⟩⟩

private def endpointSlot (P : MarkedPolygonFamily A D x) (R : regions A x)
    (p : ℍ) (r : fanBases P.marks R.val) : Fin 3 := by
  classical
  exact if p = baseLeft r then 0 else 2

private theorem endpointSlot_ne_base (P : MarkedPolygonFamily A D x) (R : regions A x)
    (p : ℍ) (r : fanBases P.marks R.val) : endpointSlot P R p r ≠ 1 := by
  unfold endpointSlot
  split <;> decide +kernel

private theorem endpointSlot_end (P : MarkedPolygonFamily A D x) (R : regions A x)
    {p : ℍ} (r : fanBases P.marks R.val) (hp : p = baseLeft r ∨ p = baseRight r) :
    radialEnd P ⟨R, r⟩ (endpointSlot P R p r) = p := by
  classical
  by_cases h : p = baseLeft r
  · rw [endpointSlot, if_pos h]
    exact h.symm
  · have he := hp.resolve_left h
    rw [endpointSlot, if_neg h]
    exact he.symm

private theorem endpointSlot_unique (P : MarkedPolygonFamily A D x) (R : regions A x)
    {p : ℍ} (r : fanBases P.marks R.val) {j : Fin 3} (hj : j ≠ 1)
    (hp : radialEnd P ⟨R, r⟩ j = p) : endpointSlot P R p r = j := by
  classical
  fin_cases j
  · have he : p = baseLeft r := hp.symm
    simp [endpointSlot, he]
  · exact (hj rfl).elim
  · have he : p = baseRight r := hp.symm
    have hn : p ≠ baseLeft r := by
      rw [he]
      exact (base_marks P ⟨R, r⟩).2.2.1.symm
    simp [endpointSlot, hn]

private def toMatchingRadialSlot (P : MarkedPolygonFamily A D x) (R : regions A x)
    (q : fanBases P.marks R.val) (i : Fin 3) (hi : i ≠ 1)
    (r : {r : fanBases P.marks R.val //
      radialEnd P ⟨R, q⟩ i = baseLeft r ∨ radialEnd P ⟨R, q⟩ i = baseRight r}) :
    MatchingSlots P ⟨R, q⟩ i :=
  ⟨(⟨R, r.val⟩, endpointSlot P R (radialEnd P ⟨R, q⟩ i) r.val),
    radialSlot_eq_of_same_endpoint P R q r.val hi (endpointSlot_ne_base P R _ _)
      (endpointSlot_end P R r.val r.property)⟩

private theorem toMatchingRadialSlot_bijective (P : MarkedPolygonFamily A D x) (R : regions A x)
    (q : fanBases P.marks R.val) (i : Fin 3) (hi : i ≠ 1) :
    Function.Bijective (toMatchingRadialSlot P R q i hi) := by
  constructor
  · intro a b hab
    have h : (⟨R, a.val⟩ : FanFace P) = ⟨R, b.val⟩ :=
      congrArg (fun t : MatchingSlots P ⟨R, q⟩ i => t.val.1) hab
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  · rintro ⟨⟨⟨S, r⟩, j⟩, he⟩
    obtain ⟨hj, hR, hEnd⟩ := matchingRadial_eq_label P (q := ⟨R, q⟩) (r := ⟨S, r⟩)
      (i := i) (j := j) hi he
    change S = R at hR
    subst S
    have hb : radialEnd P ⟨R, q⟩ i = baseLeft r ∨ radialEnd P ⟨R, q⟩ i = baseRight r := by
      rw [← hEnd]
      unfold radialEnd
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact ⟨⟨r, hb⟩, Subtype.ext (Prod.ext rfl (endpointSlot_unique P R r hj hEnd))⟩

/-- The radial edge has exactly two slot occurrences after passing to
the cut. Their polygons agree, so both are slots of the same component. -/
theorem radialSlot_card_two (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (hi : i ≠ 1) : Nat.card (MatchingSlots P q i) = 2 := by
  rcases q with ⟨R, q⟩
  let e := Equiv.ofBijective _ (toMatchingRadialSlot_bijective P R q i hi)
  rw [← Nat.card_congr e]
  obtain ⟨_, u, hu, _⟩ := openSlotImage_nonempty P ⟨R, q⟩ i
  have hm : radialEnd P ⟨R, q⟩ i ∈ P.marks := by
    unfold radialEnd
    split
    · exact (base_marks P ⟨R, q⟩).1
    · exact (base_marks P ⟨R, q⟩).2.1
  exact radial_fan_card_two P R (radialEnd_mem_frontier P ⟨R, q⟩ i) hm
    ((openFaceSlot_eq_radial P ⟨R, q⟩ i hi).le (show u.val ∈ openFaceSlot P ⟨R, q⟩ i from hu))

/-- A radial edge contributes two slots in its own component. -/
theorem pieceRadialSlot_card_two (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (hi : i ≠ 1) : Nat.card (PieceMatchingSlots P q i) = 2 :=
  (Nat.card_congr (pieceMatchingSlotsEquiv P q i).symm).trans (radialSlot_card_two P q i hi)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialSlots
