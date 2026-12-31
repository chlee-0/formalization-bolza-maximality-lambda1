/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClippedTriangles
import all Bolza.PaperSkeleton.BersDraft.CutMeshFanLocalIncidence
import Bolza.PaperSkeleton.BersDraft.CutTopologyBoundaryEdgeContact
import Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedBaseInteriors

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutTopologyCellRegions CutTopologyPolygonBoundary CutTopologyActiveFaces
open CutMeshFanBases CutMeshFanLocalIncidence CutTopologyFanIncidence
open CutTopologyBoundaryEdgeContact CutMeshRegionInterior CutMeshTriangleInterior
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure
open ThinPartCellRadial (coordinates_openMap)
open ThinPartFermi (Plane)
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

private theorem clipped_base_inter_subset_marks (P : MarkedClipping c o) (R : regions P.axes o)
    {i j : fanBases P.marks R.val} (hij : i ≠ j) :
    spoke (baseLeft i) (baseRight i) ∩ spoke (baseLeft j) (baseRight j) ⊆ P.marks := by
  have hi := (base_spec i).2
  have hj := (base_spec j).2
  have hF {r : Plane} (hr : r ∈ frontier R.val) :
      r ∈ frontier (weakRegion P.axes o (P.center R).val) := by
    rw [P.region_eq R]
    exact hr
  have hreg {r : Plane} (hr : r ∈ frontier R.val) :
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

private theorem base_of_interior_contact (P : MarkedClipping c o) (R : regions P.axes o)
    {i j : fanBases P.marks R.val} {u : ℍ}
    (hu : u ∈ interior (nativeTriangle P ⟨R, i⟩).region)
    (hv : u ∈ (nativeTriangle P ⟨R, j⟩).region) : i = j := by
  by_contra hne
  have hF (a : fanBases P.marks R.val) (p : ℍ) (hp : p ∈ spoke (baseLeft a) (baseRight a)) :
      coordinates p ∈ frontier (weakRegion P.axes o (P.center R).val) := by
    rw [P.region_eq R]
    exact (base_spec a).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hp)
  have hInter := triangle_inter_eq_spokes_of_shared_endpoints (P.center R).property.2
    (hF i) (hF j) (base_spec i).2.2.2.2.2 (base_spec j).2.2.2.2.2
    (clipped_base_inter_subset_marks P R hne)
  have hd := triangle_nondegenerate P ⟨R, i⟩
  have hcontact : u ∈ triangle (P.center R).val (baseLeft i) (baseRight i) ∩
      triangle (P.center R).val (baseLeft j) (baseRight j) := ⟨interior_subset hu, hv⟩
  rcases hInter.le hcontact with hc | hs
  · obtain rfl := mem_singleton_iff.mp hc
    exact spoke_left_not_mem_triangleInterior hd
      ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)) hu
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hs
    have hm : w.val = baseLeft i ∨ w.val = baseRight i := by
      simpa only [mem_insert_iff, mem_singleton_iff] using w.property.1
    rcases hm with he | he
    · have hz : u ∈ spoke (P.center R).val (baseLeft i) := he ▸ hw
      exact spoke_left_not_mem_triangleInterior hd hz hu
    · have hz : u ∈ spoke (P.center R).val (baseRight i) := he ▸ hw
      exact spoke_right_not_mem_triangleInterior hd hz hu

/-- The positive parameters of a clipped parent triangle determine its
polygon and its unordered marked base. -/
theorem clipped_face_eq_of_interior_contact (P : MarkedClipping c o) {q r : Face P} {u : ℍ}
    (hu : u ∈ interior (nativeTriangle P q).region)
    (hv : u ∈ (nativeTriangle P r).region) : q = r := by
  have huR : coordinates u ∈ interior q.1.val := by
    apply mem_interior_iff_mem_nhds.mpr
    have ho := coordinates_openMap _ (isOpen_interior : IsOpen (interior (nativeTriangle P q).region))
    exact Filter.mem_of_superset (ho.mem_nhds (mem_image_of_mem coordinates hu))
      (image_subset_iff.mpr (interior_subset.trans (triangle_subset_region P q)))
  have hvR : coordinates u ∈ r.1.val := triangle_subset_region P r hv
  rw [← P.region_eq q.1] at huR
  rw [← P.region_eq r.1] at hvR
  have hR := weakRegion_eq_of_interior_contact (P.center q.1).property.1
    (P.center r.1).property.1 huR hvR
  have hbase : q.1 = r.1 :=
    Subtype.ext ((P.region_eq q.1).symm.trans (hR.trans (P.region_eq r.1)))
  rcases q with ⟨R, i⟩
  rcases r with ⟨S, j⟩
  change R = S at hbase
  subst S
  exact congrArg (Sigma.mk R) (base_of_interior_contact P R hu hv)

end Bolza.TorusTwoHoledGeomClippedBaseInteriors
