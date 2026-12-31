/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCorners
public import Bolza.PaperSkeleton.BersDraft.CutMeshRadialSlotImages
import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotClosure

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshExistCorners CutMeshFaceSlots CutMeshPolygonMarks
open CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartCellRadial ThinPartFanMeasure ThinPartFanTriangles ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

def closedSlotImage (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    Set X.carrier :=
  closedFaceMap P q '' (Subtype.val ⁻¹' faceSlot P q i)

private theorem closure_openFaceSlot (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) : closure (openFaceSlot P q i) = faceSlot P q i := by
  unfold openFaceSlot openSpoke faceSlot
  rw [← coordinates_openMap.preimage_closure_eq_closure_preimage coordinates_continuous,
    closure_openSegment]
  ext u
  exact (spoke_mem_iff _ _ _).symm

private theorem closedSlot_in_faceRange (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) : faceSlot P q i ⊆ range (Subtype.val : faceDomain P q → ℍ) :=
  fun u hu => ⟨⟨u, faceSlot_subset_faceDomain P q i hu⟩, rfl⟩

private theorem closure_openSlot_in_face (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) :
    closure (Subtype.val ⁻¹' openFaceSlot P q i : Set (faceDomain P q)) =
      Subtype.val ⁻¹' faceSlot P q i := by
  have hsub : openFaceSlot P q i ⊆ range (Subtype.val : faceDomain P q → ℍ) :=
    ((openFaceSlot_eq_sdiff P q i).le.trans sdiff_subset).trans (closedSlot_in_faceRange P q i)
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset hsub, closure_openFaceSlot]

private theorem closedSlotImage_isClosed (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) : IsClosed (closedSlotImage P q i) := by
  have hK : IsCompact (Subtype.val ⁻¹' faceSlot P q i : Set (faceDomain P q)) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (closedSlot_in_faceRange P q i)]
    exact spoke_compact _ _
  exact (hK.image (closedFaceMap_continuous P q)).isClosed

/-- Continuity includes the endpoints in the closure of an open cut edge.
Compactness gives the reverse inclusion. -/
theorem closure_openSlotImage (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    closure (openSlotImage P q i) = closedSlotImage P q i := by
  apply le_antisymm
  · apply closure_minimal _ (closedSlotImage_isClosed P q i)
    exact image_mono (preimage_mono ((openFaceSlot_eq_sdiff P q i).le.trans sdiff_subset))
  · have h := image_closure_subset_closure_image
      (s := Subtype.val ⁻¹' openFaceSlot P q i) (closedFaceMap_continuous P q)
    rw [closure_openSlot_in_face P q i] at h
    exact h

theorem openSlotImage_nonempty (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    (openSlotImage P q i).Nonempty := by
  apply closure_nonempty_iff.mp
  rw [closure_openSlotImage P q i]
  exact ⟨cornerImage P q i, cornerPoint P q i,
    (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _), rfl⟩

/-- The closed cut edge consists of its open image and its two corner
images, allowing a loop after taking the cut quotient. -/
theorem closedSlotImage_eq_union (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    closedSlotImage P q i =
      openSlotImage P q i ∪ {cornerImage P q i, cornerImage P q (i + 1)} := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases h : u.val ∈ ({faceCorner P q i, faceCorner P q (i + 1)} : Set ℍ)
    · right
      rcases (show u.val = faceCorner P q i ∨ u.val = faceCorner P q (i + 1) by
          simpa only [mem_insert_iff, mem_singleton_iff] using h) with h | h
      · exact mem_insert_iff.mpr (Or.inl (congrArg (closedFaceMap P q) (Subtype.ext h)))
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
          (congrArg (closedFaceMap P q) (Subtype.ext h))))
    · exact Or.inl ⟨u, (openFaceSlot_eq_sdiff P q i).symm.le ⟨hu, h⟩, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | h)
    · exact ⟨u, ((openFaceSlot_eq_sdiff P q i).le hu).1, rfl⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact ⟨cornerPoint P q i, (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _), rfl⟩
      · exact ⟨cornerPoint P q (i + 1),
          (spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _), rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotClosure
