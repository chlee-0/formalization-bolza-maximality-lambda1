/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleRootSides
public import Bolza.TorusSideHandleRootBaseMarks
import Bolza.ThinPartCellGluing
import Bolza.ThinPartCellRadial
import Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleRootVertexContact

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open CutMeshFanBases CutMeshTriangleBoundary CutMeshRegionInterior
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeChildSide
open CutMeshEqualityPantsNativeHeight (vertexSet)
open ThinPartNativeHalfspaces ThinPartNativeDirichlet ThinPartEmbeddedCollar
open ThinPartCellGluing ThinPartCellRadial ThinPartFanMeasure
open CutTopologyPolygonBoundary
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open TorusSideHandleClippedBaseData TorusSideHandleRootSides TorusSideHandleRootRadialContact
open TorusSideHandleRootBaseMarks
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

private theorem center_projection_avoids_frontier (P : MarkedClipping c o) (q r : Face P)
    {v : ℍ} (hv : v ∈ (nativeTriangle P r).region)
    (hb : coordinates v ∈ frontier (weakRegion P.axes o (P.center r.1).val)) :
    X.projection (P.center q.1).val ≠ X.projection v := by
  intro he
  let z := (P.center q.1).val
  have hzI : coordinates z ∈ interior (weakRegion P.axes o z) := (P.center q.1).property.2
  have hz : z ∈ interior (cell X.group o) :=
    (coordinates_mem_interior X.group o z).mp (interior_mono inter_subset_left hzI)
  have hproj : ambientProjection X.group z = ambientProjection X.group v :=
    X.quotient.injective ((X.projection_eq z).trans (he.trans (X.projection_eq v).symm))
  have hvz := interior_fiber_unique X.group X.disjoint o z v hz
    (clipped_root_subset_cell P r hv) hproj
  have hvr : coordinates z ∈ weakRegion P.axes o (P.center r.1).val := by
    rw [← hvz, P.region_eq r.1]
    exact triangle_subset_region P r hv
  have hR := weakRegion_eq_of_interior_contact (P.center q.1).property.1 (P.center r.1).property.1 hzI hvr
  apply hb.2
  rw [hvz, ← hR]
  exact hzI

/-- The vertices of the clipped fan do not project into the open
sides of any coarse triangle. -/
theorem root_vertex_avoids_projected_open_side (P : MarkedClipping c o) (q r : Face P)
    {u v a b : ℍ} (hu : u ∈ vertexSet (nativeTriangle P q))
    (he : s(a, b) ∈ triangleEdges (nativeTriangle P r)) (hv : v ∈ openSpoke a b) :
    X.projection u ≠ X.projection v := by
  have hvR := edge_spoke_subset_region he (openSpoke_subset_spoke _ _ hv)
  have huR := vertexSet_subset_region _ hu
  have hu' : u = (P.center q.1).val ∨ u = baseLeft q.2 ∨ u = baseRight q.2 := by
    simpa [nativeTriangle, vertexSet] using hu
  rcases root_side_eq_base_or_radial P r he with hb | ⟨p, hp, hrad⟩
  · have hbase := (openSpoke_eq_of_pair_eq hb).le hv
    rcases hu' with rfl | rfl | rfl
    · exact center_projection_avoids_frontier P q r hvR
        (clipped_base_mem_frontier P r (openSpoke_subset_spoke _ _ hbase))
    · exact projected_mark_avoids_open_base P (q := r) (clipped_base_marks P q).1 hbase
    · exact projected_mark_avoids_open_base P (q := r) (clipped_base_marks P q).2.1 hbase
  · have hsp := (openSpoke_eq_of_pair_eq hrad).le hv
    have hpF := coarse_radial_end_frontier P r hp
    intro hc
    rcases hu' with hcenter | hleft | hright
    · obtain ⟨hvu, hrq⟩ := radial_contact_eq_lift_and_region P (q := r) (r := q) hpF hsp huR hc.symm
      have hne : (P.center r.1).val ≠ p := by
        intro h
        apply hpF.2
        rw [← h]
        exact (P.center r.1).property.2
      have heq : v = (P.center r.1).val :=
        hvu.trans (hcenter.trans (congrArg (fun R => (P.center R).val) hrq.symm))
      exact ((openSpoke_eq_sdiff hne).le hsp).2 (mem_insert_iff.mpr (Or.inl heq))
    · exact radial_contact_not_frontier P (q := r) (r := q) hpF hsp huR hc.symm
        (coarse_radial_end_frontier P q (Or.inl hleft))
    · exact radial_contact_not_frontier P (q := r) (r := q) hpF hsp huR hc.symm
        (coarse_radial_end_frontier P q (Or.inr hright))

end Bolza.TorusSideHandleRootVertexContact
