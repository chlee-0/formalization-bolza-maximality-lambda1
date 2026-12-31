/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleClippedBaseData
import Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior
import Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces
import Bolza.PaperSkeleton.BersDraft.CutTopologyConvexRadial
import Bolza.ThinPartCellGluing
import Bolza.ThinPartCellRadial

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleRootRadialContact

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open CutMeshFanBases CutMeshTriangleBoundary CutMeshRegionInterior
open CutTopologyActiveFaces CutTopologyConvexRadial CutTopologyPolygonBoundary
open ThinPartNativeHalfspaces ThinPartNativeDirichlet ThinPartEmbeddedCollar
open ThinPartCellGluing ThinPartCellRadial
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

theorem clipped_root_subset_cell (P : MarkedClipping c o) (q : Face P) :
    (nativeTriangle P q).region ⊆ cell X.group o := by
  rw [← triangles_cover_cell P]
  exact subset_iUnion (fun r => (nativeTriangle P r).region) q

/-- A contact with the interior of a coarse radial side determines
the actual lift and the marked sign polygon. -/
theorem radial_contact_eq_lift_and_region (P : MarkedClipping c o) {q r : Face P}
    {p u v : ℍ} (hp : coordinates p ∈ frontier (weakRegion P.axes o (P.center q.1).val))
    (hu : u ∈ openSpoke (P.center q.1).val p)
    (hv : v ∈ (nativeTriangle P r).region)
    (he : X.projection u = X.projection v) :
    u = v ∧ q.1 = r.1 := by
  have huI : coordinates u ∈ interior (weakRegion P.axes o (P.center q.1).val) :=
    (weakRegion_convex P.axes o (P.center q.1).val).openSegment_interior_closure_subset_interior
      (P.center q.1).property.2 (frontier_subset_closure hp) hu
  have hcell : u ∈ interior (cell X.group o) :=
    (coordinates_mem_interior X.group o u).mp (interior_mono inter_subset_left huI)
  have hproj : ambientProjection X.group u = ambientProjection X.group v :=
    X.quotient.injective ((X.projection_eq u).trans (he.trans (X.projection_eq v).symm))
  have huv : u = v := (interior_fiber_unique X.group X.disjoint o u v hcell
    (clipped_root_subset_cell P r hv) hproj).symm
  have hvr : coordinates u ∈ weakRegion P.axes o (P.center r.1).val := by
    rw [huv, P.region_eq r.1]
    exact triangle_subset_region P r hv
  have hR := weakRegion_eq_of_interior_contact (P.center q.1).property.1
    (P.center r.1).property.1 huI hvr
  exact ⟨huv, Subtype.ext ((P.region_eq q.1).symm.trans (hR.trans (P.region_eq r.1)))⟩

theorem radial_contact_not_frontier (P : MarkedClipping c o) {q r : Face P}
    {p u v : ℍ} (hp : coordinates p ∈ frontier (weakRegion P.axes o (P.center q.1).val))
    (hu : u ∈ openSpoke (P.center q.1).val p)
    (hv : v ∈ (nativeTriangle P r).region)
    (he : X.projection u = X.projection v) :
    coordinates v ∉ frontier (weakRegion P.axes o (P.center r.1).val) := by
  obtain ⟨huv, hqr⟩ := radial_contact_eq_lift_and_region P (q := q) (r := r) hp hu hv he
  have huI : coordinates u ∈ interior (weakRegion P.axes o (P.center q.1).val) :=
    (weakRegion_convex P.axes o (P.center q.1).val).openSegment_interior_closure_subset_interior
      (P.center q.1).property.2 (frontier_subset_closure hp) hu
  rw [huv, hqr] at huI
  exact fun h => h.2 huI

theorem radial_contact_eq_ends (P : MarkedClipping c o) {q r : Face P}
    {p s u v : ℍ} (hp : coordinates p ∈ frontier (weakRegion P.axes o (P.center q.1).val))
    (hs : coordinates s ∈ frontier (weakRegion P.axes o (P.center r.1).val))
    (hu : u ∈ openSpoke (P.center q.1).val p)
    (hv : v ∈ openSpoke (P.center r.1).val s)
    (hvr : v ∈ (nativeTriangle P r).region)
    (he : X.projection u = X.projection v) :
    u = v ∧ q.1 = r.1 ∧ p = s := by
  obtain ⟨huv, hqr⟩ := radial_contact_eq_lift_and_region P (q := q) (r := r) hp hu hvr he
  have hu' : coordinates u ∈ openSegment ℝ (coordinates (P.center q.1).val) (coordinates p) := hu
  have hv' : coordinates u ∈ openSegment ℝ (coordinates (P.center q.1).val) (coordinates s) := by
    rw [huv, hqr]
    exact hv
  have hs' : coordinates s ∈ frontier (weakRegion P.axes o (P.center q.1).val) := by
    rwa [hqr]
  rw [openSegment_eq_image] at hu' hv'
  obtain ⟨a, ha, hpa⟩ := hu'
  obtain ⟨b, hb, hsb⟩ := hv'
  have hps := radial_frontier_unique (weakRegion_convex P.axes o (P.center q.1).val)
    (P.center q.1).property.2 hp hs' ha.1 hb.1 hpa.symm hsb.symm
  exact ⟨huv, hqr, coordinates_injective hps.1⟩

end Bolza.TorusSideHandleRootRadialContact
