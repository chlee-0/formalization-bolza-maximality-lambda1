/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshClosedFan
import Bolza.ThinPartCellGluing
import Bolza.PaperSkeleton.Straightening.Simplicity

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshPolygonFibres CutMeshPolygonMarks
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyPolygonBoundary
open CutTopologyPolygonClosedMap CutTopologyPolygonInteriorDomain CutTopologyTruncation
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartNativeDirichlet ThinPartEmbeddedCollar
open ThinPartCellGluing Straightening.Simplicity
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem coordinates_mem_regionInterior_of_mem_faceInterior (P : MarkedPolygonFamily A D x)
    (q : FanFace P) {u : ℍ} (hu : u ∈ interior (faceDomain P q)) :
    coordinates u ∈ interior (weakRegion A x (P.center q.1).val) :=
  coordinates_openMap.interior_preimage_subset_preimage_interior
    (interior_mono (faceDomain_subset P q) hu)

theorem polygonLift_fanPolygonPoint (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (u : faceDomain P q) : polygonLift (fanPolygonPoint P q u) = u.val :=
  coordinates_injective (coordinates_polygonLift _)

/-- The checked polygon relation restricts to the actual closed face maps. -/
theorem closedFaceMap_eq_iff_deck_and_boundary (P : MarkedPolygonFamily A D x)
    (q r : FanFace P) (u : faceDomain P q) (v : faceDomain P r) :
    closedFaceMap P q u = closedFaceMap P r v ↔
      (∃ g : X.group, (g : ℍ ≃ᵢ ℍ) u.val = v.val) ∧
      (∀ a : Fin 3 × Bool, closedFaceMap P q u ∈ boundary D a ↔
        closedFaceMap P r v ∈ boundary D a) := by
  simpa only [closedFaceMap, polygonLift_fanPolygonPoint] using
    closedMap_eq_iff_deck_and_boundary (P.closedMap q.1) (P.closedMap r.1)
      (P.center q.1).property.2 (P.center r.1).property.2
      (fanPolygonPoint P q u) (fanPolygonPoint P r v)

theorem faceLift_mem_cell (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (u : faceDomain P q) : u.val ∈ cell X.group x :=
  (coordinates_mem_cell X.group x u.val).mp (fanPolygonPoint P q u).property.1

/-- If an interior point of a face meets any closed face under the cut
map, both lifts are the same point of the Dirichlet cell. -/
theorem faceLift_eq_of_interior_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ interior (faceDomain P q))
    (he : closedFaceMap P q u = closedFaceMap P r v) : u.val = v.val := by
  have hu' : u.val ∈ interior (cell X.group x) :=
    (coordinates_mem_interior X.group x u.val).mp
      (interior_mono inter_subset_left (coordinates_mem_regionInterior_of_mem_faceInterior P q hu))
  have hp : X.projection u.val = X.projection v.val :=
    (projection_eq_iff_deck X u.val v.val).mpr ((closedFaceMap_eq_iff_deck_and_boundary P q r u v).mp he).1
  have ha : ambientProjection X.group u.val = ambientProjection X.group v.val :=
    X.quotient.injective ((X.projection_eq u.val).trans (hp.trans (X.projection_eq v.val).symm))
  exact (interior_fiber_unique X.group X.disjoint x u.val v.val hu' (faceLift_mem_cell P r v) ha).symm

theorem closedFaceMap_injective_on_interior (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    InjOn (closedFaceMap P q) (Subtype.val ⁻¹' interior (faceDomain P q)) := by
  intro u hu v _ he
  exact Subtype.ext (faceLift_eq_of_interior_contact P hu he)

end Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
