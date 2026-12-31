/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSlotRefinement
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedDeckSpokes
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotBoundaryLabels
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotDeck

open Set Topology Model Geodesics Convexity
open CutMeshClosedFan CutMeshFaceFibres CutMeshFaceSlots CutMeshPolygonMarks
open CutMeshCellRealization CutMeshExistSlotParameter CutMeshExistSlotReparametrization
open CutMeshExistSlotBoundaryLabels CutMeshExistSlotTransport
open CutMeshEqualityPantsNativeEdgeRefinement
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- The deck map of the specified contact agrees with the cut maps
on the whole closed slot, including its endpoints. -/
theorem matched_slot_deck (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openFaceSlot P q i) (hv : v.val ∈ openFaceSlot P r j)
    (h : closedFaceMap P q u = closedFaceMap P r v) :
    ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) u.val = v.val ∧
      (g : ℍ ≃ᵢ ℍ) '' openFaceSlot P q i = openFaceSlot P r j ∧
      (g : ℍ ≃ᵢ ℍ) '' faceSlot P q i = faceSlot P r j ∧
      ∀ (w : faceDomain P q) (z : faceDomain P r),
        w.val ∈ faceSlot P q i → (g : ℍ ≃ᵢ ℍ) w.val = z.val →
          closedFaceMap P q w = closedFaceMap P r z := by
  obtain ⟨g, hg, ho⟩ := openSlots_transport_of_contact P hu hv h
  let G : ℍ ≃ᵢ ℍ := g
  obtain ⟨E, hE, hpos⟩ := exists_slotReparametrization P q r i j G.toHomeomorph ho
  change ∀ t : EdgeDomain, (slotChart P r j (E t)).val = G (slotChart P q i t).val at hE
  have hclosed : G '' faceSlot P q i = faceSlot P r j := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, ht⟩ := (slotChart P q i).surjective ⟨w, hw⟩
      have hwt : (slotChart P q i t).val = w := congrArg Subtype.val ht
      rw [← hwt, ← hE t]
      exact (slotChart P r j (E t)).property
    · intro z hz
      obtain ⟨t, ht⟩ := (slotChart P r j).surjective ⟨z, hz⟩
      obtain ⟨s, rfl⟩ := E.surjective t
      exact ⟨_, (slotChart P q i s).property, (hE s).symm.trans (congrArg Subtype.val ht)⟩
  have hagree : EqOn (fanSlotMap P q i) (fanSlotMap P r j ∘ E) positiveWeights := by
    intro t ht
    let w := slotPoint P q i t
    let z := slotPoint P r j (E t)
    have hw : w.val ∈ openFaceSlot P q i := (slotChart_open P q i t).mpr ht
    have hz : z.val ∈ openFaceSlot P r j := (slotChart_open P r j (E t)).mpr ((hpos t).mpr ht)
    change closedFaceMap P q w = closedFaceMap P r z
    apply (closedFaceMap_eq_iff_deck_and_boundary P q r w z).mpr
    refine ⟨⟨g, (hE t).symm⟩, fun a => ?_⟩
    calc
      closedFaceMap P q w ∈ boundary D a ↔ closedFaceMap P q u ∈ boundary D a :=
        (openSlot_boundary_label_iff P (q := q) (i := i) (u := u) (v := w) hu hw a).symm
      _ ↔ closedFaceMap P r v ∈ boundary D a := by rw [h]
      _ ↔ closedFaceMap P r z ∈ boundary D a :=
        openSlot_boundary_label_iff P (q := r) (i := j) (u := v) (v := z) hv hz a
  refine ⟨g, hg, ho, hclosed, fun w z hw hz => ?_⟩
  obtain ⟨t, ht⟩ := (slotChart P q i).surjective ⟨w.val, hw⟩
  have hwt : (slotPoint P q i t).val = w.val :=
    congrArg (fun p : faceSlot P q i => p.val) ht
  have hzt : (slotPoint P r j (E t)).val = z.val := by
    change (slotChart P r j (E t)).val = z.val
    rw [hE t]
    change G (slotPoint P q i t).val = z.val
    rw [hwt]
    exact hz
  have hall := hagree.closure (fanSlotMap P q i).continuous
    ((fanSlotMap P r j).continuous.comp E.continuous) (edgePositive_dense t)
  change closedFaceMap P q (slotPoint P q i t) = closedFaceMap P r (slotPoint P r j (E t)) at hall
  have hwEq : slotPoint P q i t = w := Subtype.ext hwt
  have hzEq : slotPoint P r j (E t) = z := Subtype.ext hzt
  rwa [hwEq, hzEq] at hall

private theorem slot_sdiff_open (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    faceSlot P q i \ openFaceSlot P q i = {faceCorner P q i, faceCorner P q (i + 1)} := by
  rw [openFaceSlot_eq_sdiff P q i]
  ext w
  change (w ∈ faceSlot P q i ∧ ¬ (w ∈ faceSlot P q i ∧
    w ∉ ({faceCorner P q i, faceCorner P q (i + 1)} : Set ℍ))) ↔ _
  constructor
  · rintro ⟨hw, hn⟩
    by_contra hne
    exact hn ⟨hw, hne⟩
  · intro hw
    refine ⟨?_, fun h => h.2 hw⟩
    rcases mem_insert_iff.mp hw with rfl | h
    · exact CutMeshEqualityPantsNativeHeight.spoke_left _ _
    · obtain rfl := mem_singleton_iff.mp h
      exact CutMeshEqualityPantsNativeHeight.spoke_right _ _

/-- The same deck map carries the endpoint pairs at every prescribed
refinement depth. -/
theorem deck_edgePairs_of_slot_images (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} (g : X.group)
    (ho : (g : ℍ ≃ᵢ ℍ) '' openFaceSlot P q i = openFaceSlot P r j)
    (hc : (g : ℍ ≃ᵢ ℍ) '' faceSlot P q i = faceSlot P r j) (n : ℕ) :
    Sym2.map (g : ℍ ≃ᵢ ℍ) '' edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)) =
      edgePairs n (faceCorner P r j) (faceCorner P r (j + 1)) := by
  let G : ℍ ≃ᵢ ℍ := g
  have he := calc
    ({G (faceCorner P q i), G (faceCorner P q (i + 1))} : Set ℍ) =
        G '' (faceSlot P q i \ openFaceSlot P q i) := by rw [slot_sdiff_open, image_pair]
    _ = faceSlot P r j \ openFaceSlot P r j := by rw [Set.image_sdiff G.injective, hc, ho]
    _ = {faceCorner P r j, faceCorner P r (j + 1)} := slot_sdiff_open P r j
  rw [edgePairs_image]
  rcases Set.pair_eq_pair_iff.mp he with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁]
  · rw [h₀, h₁, edgePairs_comm]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotDeck
