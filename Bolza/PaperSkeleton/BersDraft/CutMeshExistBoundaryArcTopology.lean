/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistBoundaryStrata
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSignedBaseSlots
import Bolza.ThinPartCellRadial
import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistBoundaryArcTopology

open Set Topology Model Geodesics
open CutMeshClosedBase CutMeshClosedFan CutMeshExistBoundaryStrata CutMeshExistCorners
open CutMeshExistSignedBaseSlots CutMeshExistSlotClosure
open CutMeshFanBases CutMeshPolygonMarks CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open ThinPartCellRadial ThinPartFanTriangles ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem openSpoke_isPreconnected (p q : ℍ) : IsPreconnected (openSpoke p q) := by
  have hcoord : IsInducing (coordinates : ℍ → _) :=
    IsInducing.subtypeVal.comp coordinateHomeomorph.isInducing
  apply hcoord.isPreconnected_image.mp
  have he : coordinates '' openSpoke p q = openSegment ℝ (coordinates p) (coordinates q) := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact hu
    · intro y hy
      have hy' : y ∈ coordinates '' ThinPartFanMeasure.spoke p q := by
        rw [coordinates_spoke]
        exact openSegment_subset_segment ℝ _ _ hy
      obtain ⟨u, _, rfl⟩ := hy'
      exact ⟨u, hy, rfl⟩
  rw [he]
  exact (convex_openSegment (𝕜 := ℝ) (coordinates p) (coordinates q)).isPreconnected

theorem openBaseImage_isPreconnected (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    IsPreconnected (openSlotImage P q 1) := by
  let T : Set ℍ := openSpoke (baseLeft q.2) (baseRight q.2)
  have hc : IsPreconnected (Subtype.val ⁻¹' T : Set (faceDomain P q)) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset (show T ⊆ range (Subtype.val : faceDomain P q → ℍ) from
      fun u hu => ⟨⟨u, openBase_subset_faceDomain P q hu⟩, rfl⟩)]
    exact openSpoke_isPreconnected _ _
  exact hc.image (closedFaceMap P q) (closedFaceMap_continuous P q).continuousOn

theorem cuffBase_openImages_disjoint (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    Pairwise (fun q r : CuffBase P a => Disjoint (openSlotImage P q.val 1)
      (openSlotImage P r.val 1)) := by
  intro q r hqr
  apply Set.disjoint_left.mpr
  intro y hy hy'
  have hb := q.property hy
  obtain ⟨u, hu, huY⟩ := hy
  obtain ⟨v, hv, hvY⟩ := hy'
  exact hqr (Subtype.ext (face_eq_of_signedBase_contact P (q := q.val) (r := r.val)
    (u := u) (v := v) hu hv (huY.trans hvY.symm) a (huY.symm ▸ hb)))

private theorem cuffBase_open_disjoint_closed (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool)
    {q r : CuffBase P a} (hqr : q ≠ r) :
    Disjoint (openSlotImage P q.val 1) (closedSlotImage P r.val 1) := by
  rw [closedSlotImage_eq_union P r.val 1]
  apply Set.disjoint_left.mpr
  intro y hy hr
  rcases hr with hr | hr
  · exact Set.disjoint_left.mp (cuffBase_openImages_disjoint P a hqr) hy hr
  · have hc : y ∈ cutVertices P := by
      simp only [mem_insert_iff, mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact mem_range_self (r.val, 1)
      · exact mem_range_self (r.val, (1 : Fin 3) + 1)
    exact Set.disjoint_left.mp (openSlot_disjoint_cutVertices P q.val 1) hy hc

/-- The literal open base images are relatively open in their signed cuff.
The complement is a finite union of the other closed base images and
the vertices. -/
theorem cuffBase_relatively_open (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool)
    (q : CuffBase P a) :
    IsOpen (Subtype.val ⁻¹' openSlotImage P q.val 1 : Set (boundary D a)) := by
  letI baseFinite : Finite (CuffBase P a) := cuffBase_finite P a
  let K : Set X.carrier := cuffVertices P a ∪
    ⋃ r : {r : CuffBase P a // r ≠ q}, closedSlotImage P r.val.val 1
  have hK : IsClosed K := by
    refine (cuffVertices_finite P a).isClosed.union (isClosed_iUnion_of_finite fun r => ?_)
    rw [← closure_openSlotImage P r.val.val 1]
    exact isClosed_closure
  have he : (Subtype.val ⁻¹' openSlotImage P q.val 1 : Set (boundary D a)) =
      (Subtype.val ⁻¹' K)ᶜ := by
    ext y
    change y.val ∈ openSlotImage P q.val 1 ↔ y.val ∉ K
    constructor
    · intro hy hb
      rcases hb with hv | he
      · exact Set.disjoint_left.mp (openSlot_disjoint_cutVertices P q.val 1) hy hv.1
      · obtain ⟨r, hr⟩ := mem_iUnion.mp he
        exact Set.disjoint_left.mp (cuffBase_open_disjoint_closed P a r.property.symm) hy hr
    · intro hn
      have hcover : boundary D a ⊆ cuffVertices P a ∪
          ⋃ r : CuffBase P a, openSlotImage P r.val 1 := by
        intro z hz
        rw [boundary_eq_vertices_union_bases P a] at hz
        exact hz
      have hy := hcover y.property
      rcases hy with hv | hs
      · exact (hn (Or.inl hv)).elim
      · obtain ⟨r, hr⟩ := mem_iUnion.mp hs
        by_cases h : r = q
        · exact h ▸ hr
        · have hc : y.val ∈ closedSlotImage P r.val 1 :=
            (closure_openSlotImage P r.val 1) ▸ subset_closure hr
          exact (hn (Or.inr (mem_iUnion.mpr ⟨⟨r, h⟩, hc⟩))).elim
  rw [he]
  exact (hK.preimage continuous_subtypeVal).isOpen_compl

end Bolza.PaperSkeleton.BersDraft.CutMeshExistBoundaryArcTopology
