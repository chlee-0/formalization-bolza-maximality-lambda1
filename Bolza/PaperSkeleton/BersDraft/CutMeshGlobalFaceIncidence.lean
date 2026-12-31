/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Bolza.PaperSkeleton.BersDraft.CutMeshFanLocalIncidence
import Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshGlobalFaceIncidence

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFanBases CutMeshFanCoverage CutMeshFanLocalIncidence
open CutMeshFaceFibres CutMeshPolygonMarks CutMeshRegionInterior CutMeshTriangleInterior
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCellRegions CutTopologyPolygonBoundary
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem local_face_eq_of_interior_contact (P : MarkedPolygonFamily A D x) (R : regions A x)
    {i j : fanBases P.marks R.val} {u : ℍ}
    (hu : u ∈ interior (faceDomain P ⟨R, i⟩)) (hv : u ∈ faceDomain P ⟨R, j⟩) : i = j := by
  by_contra hne
  have hd := fanTriangle_determinant_ne P R i
  have hTogether := (fanTriangle_inter_eq P R hne).le ⟨interior_subset hu, hv⟩
  rcases hTogether with hc | hs
  · obtain rfl := mem_singleton_iff.mp hc
    exact spoke_left_not_mem_triangleInterior hd
      ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)) hu
  · obtain ⟨w, hw⟩ := mem_iUnion.mp hs
    have hm : w.val = baseLeft i ∨ w.val = baseRight i := by
      simpa only [mem_insert_iff, mem_singleton_iff] using w.property.1
    rcases hm with he | he
    · exact spoke_left_not_mem_triangleInterior hd (he ▸ hw) hu
    · exact spoke_right_not_mem_triangleInterior hd (he ▸ hw) hu

/-- Contact with a face interior fixes the original polygon and the
unordered base of the face, even if the other copy is closed. -/
theorem face_eq_of_interior_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ interior (faceDomain P q))
    (he : closedFaceMap P q u = closedFaceMap P r v) : q = r := by
  have huv := faceLift_eq_of_interior_contact P hu he
  have huR := coordinates_mem_regionInterior_of_mem_faceInterior P q hu
  have hvR : coordinates u.val ∈ weakRegion A x (P.center r.1).val := by
    rw [huv]
    exact faceDomain_subset P r v.property
  have hR := weakRegion_eq_of_interior_contact (P.center q.1).property.1 (P.center r.1).property.1
    huR hvR
  have hbase : q.1 = r.1 :=
    Subtype.ext ((P.region_eq q.1).symm.trans (hR.trans (P.region_eq r.1)))
  rcases q with ⟨R, i⟩
  rcases r with ⟨S, j⟩
  change R = S at hbase
  subst S
  have hv : u.val ∈ faceDomain P ⟨R, j⟩ := by
    rw [huv]
    exact v.property
  have hij := local_face_eq_of_interior_contact P R hu hv
  exact congrArg (Sigma.mk R) hij

theorem openFace_disjoint_closedFace (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} (hqr : q ≠ r) :
    Disjoint (closedFaceMap P q '' (Subtype.val ⁻¹' interior (faceDomain P q)))
      (range (closedFaceMap P r)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv⟩
  exact hqr (face_eq_of_interior_contact P hu hv.symm)

/-- The open images of distinct native fan faces are disjoint throughout
the compact cut. -/
theorem openFaces_pairwise_disjoint (P : MarkedPolygonFamily A D x) :
    Pairwise (fun q r : FanFace P => Disjoint
      (closedFaceMap P q '' (Subtype.val ⁻¹' interior (faceDomain P q)))
      (closedFaceMap P r '' (Subtype.val ⁻¹' interior (faceDomain P r)))) := by
  intro q r hqr
  exact (openFace_disjoint_closedFace P hqr).mono_right (image_subset_range _ _)

end Bolza.PaperSkeleton.BersDraft.CutMeshGlobalFaceIncidence
