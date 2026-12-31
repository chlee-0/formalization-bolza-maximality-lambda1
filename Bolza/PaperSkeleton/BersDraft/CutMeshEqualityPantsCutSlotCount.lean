/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotBoundary
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotInterior
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedCuffCycles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotCount

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshPolygonMarks
open CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels CutMeshExistNumberedCuffCycles
open CutMeshEqualityPantsCutSlotBoundary CutMeshEqualityPantsCutSlotFibres
open CutMeshEqualityPantsCutSlotInterior CutMeshEqualityPantsNativeFineFan
open CutMeshEqualityPantsNativeRefinedIncidence CutMeshEqualityPantsRefinedCutIncidence
open CutMeshEqualityPantsRefinedCWCells CutMeshEqualityPantsRefinedFanSlots
open CutMeshEqualityPantsRefinedSimplexSides
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n : ℕ}

open scoped Classical in
/-- In the compact cut, the descendant side occurrences through an
open-edge point number one on a signed cuff and two elsewhere. -/
theorem cut_edge_slots_at_card (S : RefinedFace P k n) (j : Fin 3) {y : X.carrier}
    (hy : y ∈ refinedOpenEdgeImage S j) :
    Nat.card (CutEdgeSlotsAt P k n y) =
      if ∃ a : Fin 3 × Bool, y ∈ boundary D a then 1 else 2 := by
  classical
  rcases S with ⟨⟨q, hq⟩, U⟩
  subst k
  obtain ⟨u, hu, rfl⟩ := hy
  have he := cyclicSlot_mem U.val j
  by_cases hi : u.val ∈ interior (faceDomain P q)
  · have hb : ¬ ∃ a : Fin 3 × Bool, closedFaceMap P q u ∈ boundary D a := by
      rintro ⟨a, ha⟩
      exact parent_interior_cut_point_not_on_cuff P q hi a ha
    rw [if_neg hb]
    exact cut_edge_slot_card_of_parent_interior ⟨q, rfl⟩ U.property he hu hi
  · obtain ⟨i, hui⟩ := open_edge_boundary_mem_open_slot P q n U.property he hu hi
    have hpair := descendant_edge_on_side_of_open_contact n
      (CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2) U.property
      (fan_slot_edge P q i) he hu ((openFaceSlot_eq_sdiff P q i).le hui).1
    have hc := cut_edge_slot_card_of_parent_slot hpair hu
    have hiff := exists_congr (fun a : Fin 3 × Bool => open_slot_image_subset_cuff_iff P q i hui a)
    simpa only [hiff] using hc

theorem refinedOpenEdgeImage_eq_of_meeting (S U : RefinedFace P k n) (i j : Fin 3)
    (h : (refinedOpenEdgeImage S i ∩ refinedOpenEdgeImage U j).Nonempty) :
    refinedOpenEdgeImage S i = refinedOpenEdgeImage U j :=
  refined_open_edge_images_eq_of_contact P n S.2.property U.2.property
    (cyclicSlot_mem S.2.val i) (cyclicSlot_mem U.2.val j) h

open scoped Classical in
theorem refined_edge_label_slot_card (e : refinedEdgeLabels P k n) {y : X.carrier}
    (hy : y ∈ e.val) :
    Nat.card {p : RefinedFace P k n × Fin 3 // refinedSlotLabel p.1 p.2 = e} =
      if ∃ a : Fin 3 × Bool, y ∈ boundary D a then 1 else 2 := by
  let q := refinedSlotRepresentative e
  have hq : refinedOpenEdgeImage q.1 q.2 = e.val := refinedSlotRepresentative_trace e
  have hyq : y ∈ refinedOpenEdgeImage q.1 q.2 := hq.symm.le hy
  let E : {p : RefinedFace P k n × Fin 3 // refinedSlotLabel p.1 p.2 = e} ≃ CutEdgeSlotsAt P k n y :=
    Equiv.subtypeEquivRight fun p => by
      constructor
      · intro hp
        have he : refinedOpenEdgeImage p.1 p.2 = e.val :=
          congrArg (fun x : refinedEdgeLabels P k n => x.val) hp
        exact he.symm.le hy
      · intro hp
        exact Subtype.ext ((refinedOpenEdgeImage_eq_of_meeting p.1 q.1 p.2 q.2 ⟨y, hp, hyq⟩).trans hq)
  exact (Nat.card_congr E).trans (cut_edge_slots_at_card q.1 q.2 hyq)

open scoped Classical in
/-- Transfer the side-slot count to the shared finite edge numbering. -/
theorem numbered_refined_edge_slot_card {e : ℕ} (η : refinedEdgeLabels P k n ≃ Fin e)
    (a : Fin e) {y : X.carrier} (hy : y ∈ (η.symm a).val) :
    Nat.card {p : RefinedFace P k n × Fin 3 // numberedRefinedSide η p.1 p.2 = a} =
      if ∃ b : Fin 3 × Bool, y ∈ boundary D b then 1 else 2 := by
  let E : {p : RefinedFace P k n × Fin 3 // numberedRefinedSide η p.1 p.2 = a} ≃
      {p : RefinedFace P k n × Fin 3 // refinedSlotLabel p.1 p.2 = η.symm a} :=
    Equiv.subtypeEquivRight (fun p => by
      change η (refinedSlotLabel p.1 p.2) = a ↔ refinedSlotLabel p.1 p.2 = η.symm a
      constructor
      · intro h
        exact η.injective (h.trans (η.apply_symm_apply a).symm)
      · intro h
        exact (congrArg η h).trans (η.apply_symm_apply a))
  exact (Nat.card_congr E).trans (refined_edge_label_slot_card (η.symm a) hy)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotCount
