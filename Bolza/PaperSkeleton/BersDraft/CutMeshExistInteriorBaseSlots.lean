/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseSlotContact
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistOffCuffBase
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceSlots
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Data.Fintype.Card

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistInteriorBaseSlots

open Set Model Geodesics
open ClosedGeodesicsLoops
open CutMeshBaseDeckOverlap CutMeshClosedBase CutMeshClosedFan CutMeshExistBaseFrontier CutMeshExistBaseRegular
open CutMeshExistBaseSlotContact CutMeshExistOffCuffBase CutMeshExistPieceSlots CutMeshExistSlotClosure
open CutMeshFanBases CutMeshPolygonMarks CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open ThinPartBisectorMeasure ThinPartCellGluing ThinPartCellSides ThinPartEmbeddedCollar ThinPartNativeDirichlet
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem card_of_two_distinct {ι : Type} {a b : ι} (hab : a ≠ b)
    (hex : ∀ i : ι, i = a ∨ i = b) : Nat.card ι = 2 := by
  let f : Bool → ι := fun bit => if bit then b else a
  have hf : Function.Bijective f := by
    constructor
    · intro s t
      cases s <;> cases t <;> simp [f, hab, Ne.symm hab]
    · intro i
      rcases hex i with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm, Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem existsUnique_face_paired_offCuff (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (ho : X.projection w ∈ cuffComplement c) (g : sides X.group x) (hg : w ∈ openSide X.group x g.val) :
    ∃! r : FanFace P, (g.val : ℍ ≃ᵢ ℍ).symm w ∈ openSpoke (baseLeft r.2) (baseRight r.2) := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  let v := (g.val : ℍ ≃ᵢ ℍ).symm w
  have hv : v ∈ openSide X.group x g.val⁻¹ :=
    openSide_paired X.group x g.val g.property ▸ mem_image_of_mem _ hg
  have hvC : v ∈ cell X.group x := by
    have h := hv.1
    rw [cellOverlap_eq] at h
    exact h.1
  have hvF := overlap_subset_frontier X.group X.disjoint x g.val⁻¹
    (fun h => g.property.1 (inv_eq_one.mp h)) hv.1
  have hm : w ∉ P.marks := fun h => Set.disjoint_left.mp (base_marks P q).2.2.2 h hw
  have hproj : X.projection v = X.projection w := projection_invariant X g.val⁻¹ w
  exact existsUnique_face_of_offCuff_frontier P hvC hvF (paired_not_mem_marks P g.val hg.1 hm)
    (hproj.symm ▸ ho)

private theorem matchedBaseSlot_eq_two (P : MarkedPolygonFamily A D x) (q r : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (g : sides X.group x) (hg : w ∈ openSide X.group x g.val)
    (hq : ∀ s : FanFace P, w ∈ openSpoke (baseLeft s.2) (baseRight s.2) → s = q)
    (hr : ∀ s : FanFace P, (g.val : ℍ ≃ᵢ ℍ).symm w ∈ openSpoke (baseLeft s.2) (baseRight s.2) → s = r)
    (s : MatchingSlots P q 1) : s.val.1 = q ∨ s.val.1 = r := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  rcases s with ⟨⟨f, j⟩, he⟩
  have hj : j = 1 := matchedBaseSlot_index P (q := q) (r := f) he
  subst j
  let u : faceDomain P q := ⟨w, openBase_subset_faceDomain P q hw⟩
  have hu : closedFaceMap P q u ∈ openSlotImage P f 1 :=
    he.symm ▸ (show closedFaceMap P q u ∈ openSlotImage P q 1 from ⟨u, hw, rfl⟩)
  obtain ⟨v, hv, hvu⟩ := hu
  change v.val ∈ openSpoke (baseLeft f.2) (baseRight f.2) at hv
  have hp := native_projection_eq_of_closedFace_contact P (q := q) (r := f)
    (u := u) (v := v) hvu.symm
  have hA : ambientProjection X.group w = ambientProjection X.group v.val :=
    X.quotient.injective ((X.projection_eq w).trans (hp.trans (X.projection_eq v.val).symm))
  rcases (openSide_fiber X.group X.disjoint x g w v.val hg (openBase_mem_cell P f hv)).mp hA with h | h
  · exact Or.inl (hq f (h ▸ hv))
  · exact Or.inr (hr f (h ▸ hv))

/-- An off-cuff base has one incident face at each of its two paired
native lifts. The two face slots are distinct in the compact cut. -/
theorem interiorBaseSlot_card_two (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (ho : X.projection w ∈ cuffComplement c) : Nat.card (MatchingSlots P q 1) = 2 := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  have hF := openBase_offCuff_mem_cell_frontier P q hw ho
  have hm : w ∉ P.marks := fun h => Set.disjoint_left.mp (base_marks P q).2.2.2 h hw
  obtain ⟨f, _, huniq⟩ := existsUnique_face_of_offCuff_frontier P (openBase_mem_cell P q hw) hF hm ho
  have hq : ∀ s : FanFace P, w ∈ openSpoke (baseLeft s.2) (baseRight s.2) → s = q :=
    fun s hs => (huniq s hs).trans (huniq q hw).symm
  obtain ⟨g, hg⟩ := exists_openSide_of_openBase_frontier P q hw hF
  obtain ⟨r, hrv, hr⟩ := existsUnique_face_paired_offCuff P q hw ho g hg
  have hp : X.projection w = X.projection ((g.val : ℍ ≃ᵢ ℍ).symm w) :=
    (projection_invariant X g.val⁻¹ w).symm
  have he := baseSlotImage_eq_of_offCuff_projection P (q := q) (r := r) hw hrv ho hp
  let a : MatchingSlots P q 1 := ⟨(q, 1), rfl⟩
  let b : MatchingSlots P q 1 := ⟨(r, 1), he.symm⟩
  have hqr : q ≠ r := by
    intro h
    have hp' := projection_injOn_openBase P q hw (h.symm ▸ hrv) hp
    exact paired_point_ne X.group X.disjoint x g w hp'.symm
  apply card_of_two_distinct (a := a) (b := b)
  · exact fun h => hqr (congrArg (fun s : MatchingSlots P q 1 => s.val.1) h)
  · intro s
    have hj : s.val.2 = 1 := matchedBaseSlot_index P (q := q) (r := s.val.1) s.property
    rcases matchedBaseSlot_eq_two P q r hw g hg hq hr s with hs | hs
    · exact Or.inl (Subtype.ext (Prod.ext hs hj))
    · exact Or.inr (Subtype.ext (Prod.ext hs hj))

theorem pieceInteriorBaseSlot_card_two (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (hb : ¬ ∃ a : Fin 3 × Bool, openSlotImage P q 1 ⊆ boundary D a) :
    Nat.card (PieceMatchingSlots P q 1) = 2 := by
  obtain ⟨_, u, hu, _⟩ := openSlotImage_nonempty P q 1
  have hu' : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2) := hu
  exact (Nat.card_congr (pieceMatchingSlotsEquiv P q 1).symm).trans
    (interiorBaseSlot_card_two P q hu' (openBase_offCuff_of_no_boundary_label P q hu' hb))

end Bolza.PaperSkeleton.BersDraft.CutMeshExistInteriorBaseSlots
