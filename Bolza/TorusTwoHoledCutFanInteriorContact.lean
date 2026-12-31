/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClippedTriangles
import all Bolza.PaperSkeleton.BersDraft.CutMeshFanLocalIncidence
import Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Bolza.PaperSkeleton.BersDraft.CutTopologyBoundaryEdgeContact
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutFanInteriorContact

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshFanBases CutMeshFanLocalIncidence CutMeshRegionInterior
open CutMeshTriangleInterior CutMeshEqualityPantsNativeRefinement
open CutTopologyCellRegions CutTopologyPolygonBoundary CutTopologyActiveFaces
open CutTopologyBoundaryEdgeContact CutTopologyFanIncidence
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartFanTriangles ThinPartFanMeasure
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ} {P : MarkedClipping c o}

private theorem base_contact_subset_marks (R : regions P.axes o)
    {i j : fanBases P.marks R.val} (hij : i ≠ j) :
    spoke (baseLeft i) (baseRight i) ∩ spoke (baseLeft j) (baseRight j) ⊆ P.marks := by
  have hi := (base_spec i).2
  have hj := (base_spec j).2
  have hF {r : ThinPartFermi.Plane} (hr : r ∈ frontier R.val) :
      r ∈ frontier (weakRegion P.axes o (P.center R).val) := by
    rw [P.region_eq R]
    exact hr
  have hreg {r : ThinPartFermi.Plane} (hr : r ∈ frontier R.val) :
      r ∈ weakRegion P.axes o (P.center R).val :=
    (weakRegion_closed P.axes o (P.center R).val).closure_eq ▸ frontier_subset_closure (hF hr)
  intro p hp
  by_contra hpm
  have hopen {a b : ℍ} (ha : coordinates a ∈ coordinates '' P.marks)
      (hb : coordinates b ∈ coordinates '' P.marks) (h : p ∈ spoke a b) :
      coordinates p ∈ openSegment ℝ (coordinates a) (coordinates b) := by
    have hpa : p ≠ a := fun he => hpm (he.symm ▸ mem_marks_of_coordinates_mem ha)
    have hpb : p ≠ b := fun he => hpm (he.symm ▸ mem_marks_of_coordinates_mem hb)
    exact mem_openSegment_of_ne_left_right (coordinates_injective.ne hpa.symm)
      (coordinates_injective.ne hpb.symm) ((spoke_mem_iff _ _ _).mp h)
  have he := weakRegion_edge_eq_of_interior_overlap (P.center R).property.1
    hi.1 hi.2.1 hj.1 hj.2.1 hi.2.2.1 hj.2.2.1
    (hreg (hi.2.2.2.1 (left_mem_segment ℝ _ _)))
    (hreg (hi.2.2.2.1 (right_mem_segment ℝ _ _)))
    (hreg (hj.2.2.2.1 (left_mem_segment ℝ _ _)))
    (hreg (hj.2.2.2.1 (right_mem_segment ℝ _ _)))
    (hF (hi.2.2.2.1 ((spoke_mem_iff _ _ _).mp hp.1)))
    (hopen hi.1 hi.2.1 hp.1) (hopen hj.1 hj.2.1 hp.2) hi.2.2.2.2 hj.2.2.2.2
  have hpair := pair_eq_of_common_segment (mem_marks_of_coordinates_mem hi.1)
    (mem_marks_of_coordinates_mem hi.2.1) (fun h => hi.2.2.1 (congrArg coordinates h))
    hj.2.2.2.2 he
  exact hij (Subtype.ext ((base_spec i).1.trans (hpair.trans (base_spec j).1.symm)))

private theorem same_region_base_eq (R : regions P.axes o)
    {i j : fanBases P.marks R.val} {u : ℍ}
    (hu : u ∈ interior (nativeTriangle P ⟨R, i⟩).region)
    (hv : u ∈ (nativeTriangle P ⟨R, j⟩).region) : i = j := by
  by_contra hne
  have hF (k : fanBases P.marks R.val) (w : ℍ) (hw : w ∈ spoke (baseLeft k) (baseRight k)) :
      coordinates w ∈ frontier (weakRegion P.axes o (P.center R).val) := by
    rw [P.region_eq R]
    exact (base_spec k).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hw)
  have hx := triangle_inter_eq_spokes_of_shared_endpoints (P.center R).property.2 (hF i) (hF j)
    (base_spec i).2.2.2.2.2 (base_spec j).2.2.2.2.2 (base_contact_subset_marks R hne)
  have hd := triangle_nondegenerate P ⟨R, i⟩
  rcases hx.le ⟨interior_subset hu, hv⟩ with hc | hs
  · obtain rfl := mem_singleton_iff.mp hc
    exact spoke_left_not_mem_triangleInterior hd
      ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)) hu
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hs
    have hm : w.val = baseLeft i ∨ w.val = baseRight i := by
      simpa only [mem_insert_iff, mem_singleton_iff] using w.property.1
    rcases hm with he | he
    · have hleft : u ∈ spoke (P.center R).val (baseLeft i) := by
        rw [← he]
        exact hw
      exact spoke_left_not_mem_triangleInterior hd hleft hu
    · have hright : u ∈ spoke (P.center R).val (baseRight i) := by
        rw [← he]
        exact hw
      exact spoke_right_not_mem_triangleInterior hd hright hu

theorem face_interior_region (q : Face P) {u : ℍ}
    (hu : u ∈ interior (nativeTriangle P q).region) : coordinates u ∈ interior q.1.val :=
  coordinates_openMap.interior_preimage_subset_preimage_interior
    (interior_mono (triangle_subset_region P q) hu)

/-- The open fan triangle meets a closed fan triangle of the cell only
when their actual parent polygon and unordered base are the same. -/
theorem parent_eq_of_interior_contact {q r : Face P} {u : ℍ}
    (hu : u ∈ interior (nativeTriangle P q).region) (hv : u ∈ (nativeTriangle P r).region) : q = r := by
  have hy := face_interior_region q hu
  have hz := triangle_subset_region P r hv
  rw [← P.region_eq q.1] at hy
  rw [← P.region_eq r.1] at hz
  have hR := weakRegion_eq_of_interior_contact (P.center q.1).property.1 (P.center r.1).property.1 hy hz
  have he : q.1 = r.1 := Subtype.ext ((P.region_eq q.1).symm.trans (hR.trans (P.region_eq r.1)))
  rcases q with ⟨R, i⟩
  rcases r with ⟨S, j⟩
  change R = S at he
  subst S
  exact congrArg (Sigma.mk R) (same_region_base_eq R hu hv)

end Bolza.TorusTwoHoledCutFanInteriorContact
