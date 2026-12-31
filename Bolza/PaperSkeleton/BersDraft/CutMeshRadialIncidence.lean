/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior
import Bolza.PaperSkeleton.BersDraft.CutTopologyConvexRadial
import Bolza.ThinPartCellGluing
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshRadialIncidence

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshTriangleBoundary CutMeshFaceFibres CutMeshPolygonMarks CutMeshRegionInterior
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyActiveFaces CutTopologyConvexRadial
open CutTopologyPolygonBoundary
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartNativeDirichlet ThinPartEmbeddedCollar
open ThinPartCellGluing Straightening.Simplicity
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- A radial open edge stays in the interior of its sign polygon. -/
theorem radialPoint_mem_regionInterior (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {p u : ℍ} (hp : coordinates p ∈ frontier (weakRegion A x (P.center q.1).val))
    (hu : u ∈ openSpoke (P.center q.1).val p) :
    coordinates u ∈ interior (weakRegion A x (P.center q.1).val) :=
  (weakRegion_convex A x (P.center q.1).val).openSegment_interior_closure_subset_interior
    (P.center q.1).property.2 (frontier_subset_closure hp) hu

private theorem radial_lift_eq (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hu : coordinates u.val ∈ interior (weakRegion A x (P.center q.1).val))
    (he : closedFaceMap P q u = closedFaceMap P r v) : u.val = v.val := by
  have hc : u.val ∈ interior (cell X.group x) :=
    (coordinates_mem_interior X.group x u.val).mp (interior_mono inter_subset_left hu)
  have hp : X.projection u.val = X.projection v.val :=
    (projection_eq_iff_deck X u.val v.val).mpr
      ((closedFaceMap_eq_iff_deck_and_boundary P q r u v).mp he).1
  have hq : ambientProjection X.group u.val = ambientProjection X.group v.val :=
    X.quotient.injective ((X.projection_eq u.val).trans (hp.trans (X.projection_eq v.val).symm))
  exact (interior_fiber_unique X.group X.disjoint x u.val v.val hc (faceLift_mem_cell P r v) hq).symm

/-- Contact with a radial open edge identifies the lifts and their
polygon labels, even for an arbitrary point of the other closed face. -/
theorem radialContact_eq_lift_and_region (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r} {p : ℍ}
    (hp : coordinates p ∈ frontier (weakRegion A x (P.center q.1).val))
    (hu : u.val ∈ openSpoke (P.center q.1).val p)
    (he : closedFaceMap P q u = closedFaceMap P r v) : u.val = v.val ∧ q.1 = r.1 := by
  have huI := radialPoint_mem_regionInterior P q hp hu
  have huv := radial_lift_eq P huI he
  have hv : coordinates u.val ∈ weakRegion A x (P.center r.1).val := by
    rw [huv]
    exact faceDomain_subset P r v.property
  have hR := weakRegion_eq_of_interior_contact (P.center q.1).property.1 (P.center r.1).property.1 huI hv
  exact ⟨huv, Subtype.ext ((P.region_eq q.1).symm.trans (hR.trans (P.region_eq r.1)))⟩

/-- A radial open edge cannot meet the frontier of any polygon under
the closed cut maps. -/
theorem radialContact_not_frontier (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r} {p : ℍ}
    (hp : coordinates p ∈ frontier (weakRegion A x (P.center q.1).val))
    (hu : u.val ∈ openSpoke (P.center q.1).val p)
    (he : closedFaceMap P q u = closedFaceMap P r v) :
    coordinates v.val ∉ frontier (weakRegion A x (P.center r.1).val) := by
  obtain ⟨huv, hqr⟩ := radialContact_eq_lift_and_region P hp hu he
  have huI := radialPoint_mem_regionInterior P q hp hu
  rw [huv, hqr] at huI
  exact fun hv => hv.2 huI

/-- Meeting radial open edges have the same polygon and terminal
frontier point. Thus the radial edge label is independent of the face. -/
theorem radialContact_eq_label (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r} {p s : ℍ}
    (hp : coordinates p ∈ frontier (weakRegion A x (P.center q.1).val))
    (hs : coordinates s ∈ frontier (weakRegion A x (P.center r.1).val))
    (hu : u.val ∈ openSpoke (P.center q.1).val p)
    (hv : v.val ∈ openSpoke (P.center r.1).val s)
    (he : closedFaceMap P q u = closedFaceMap P r v) : q.1 = r.1 ∧ p = s := by
  obtain ⟨huv, hqr⟩ := radialContact_eq_lift_and_region P hp hu he
  have hu' : coordinates u.val ∈ openSegment ℝ (coordinates (P.center q.1).val) (coordinates p) := hu
  have hv' : coordinates u.val ∈ openSegment ℝ (coordinates (P.center q.1).val) (coordinates s) := by
    rw [huv, hqr]
    exact hv
  have hs' : coordinates s ∈ frontier (weakRegion A x (P.center q.1).val) := by
    rw [hqr]
    exact hs
  rw [openSegment_eq_image] at hu' hv'
  obtain ⟨a, ha, hpa⟩ := hu'
  obtain ⟨b, hb, hsb⟩ := hv'
  have heq := radial_frontier_unique
    (weakRegion_convex A x (P.center q.1).val) (P.center q.1).property.2 hp hs'
    ha.1 hb.1 hpa.symm hsb.symm
  exact ⟨hqr, coordinates_injective heq.1⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshRadialIncidence
