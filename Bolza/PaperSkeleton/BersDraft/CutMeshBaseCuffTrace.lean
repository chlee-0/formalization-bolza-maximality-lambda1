/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres
public import Bolza.PaperSkeleton.BersDraft.CutMeshClosedBase
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshBaseCuffTrace

open Set Topology Model Geodesics
open CutMeshClosedBase CutMeshClosedFan CutMeshFaceFibres CutMeshFanBases
open CutMeshPolygonFibres CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyDirichletChambers
open CutTopologyDirichletCuffs CutTopologyDirichletLines CutTopologyFrontierSpokeSupport
open CutTopologyPolygonBoundary CutTopologyPolygonInteriorDomain CutTopologyTruncation
open CutTopologyCoreFrontier HyperbolicPolygons.Lines
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- The closed face map detects a cuff precisely at a signed cut boundary. -/
theorem closedFaceMap_mem_boundary_union_iff (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (u : faceDomain P q) :
    closedFaceMap P q u ∈ (⋃ a : Fin 3 × Bool, boundary D a) ↔
      X.projection u.val ∈ ⋃ i, range (c i).path := by
  let p := fanPolygonPoint P q u
  have hproj : polygonProjection p = X.projection u.val :=
    congrArg X.projection (polygonLift_fanPolygonPoint P q u)
  rcases closedMap_interior_or_signed (P.closedMap q.1) (P.center q.1).property.2 p with
    ⟨hp, hI⟩ | ⟨a, ha, he⟩
  · constructor
    · intro h
      have hF : closedFaceMap P q u ∈ frontier (truncatedCore D) := by
        rw [truncatedCore_frontier]
        exact h
      exact (hF.2 hI).elim
    · intro h
      exact (hp (hproj.symm ▸ h)).elim
  · rcases a with ⟨i, sign⟩
    have hB : closedFaceMap P q u ∈ boundary D (i, sign) := by
      change (P.closedMap q.1).map p ∈ boundary D (i, sign)
      rw [he]
      exact mem_range_self _
    exact ⟨fun _ => mem_iUnion.mpr ⟨i, hproj ▸ ha⟩,
      fun _ => mem_iUnion.mpr ⟨(i, sign), hB⟩⟩

/-- If an open base point projects to a cuff, the entire closed base
projects to a cuff. This includes a cuff on the original cell frontier. -/
theorem closedBase_projects_to_cuff_of_contact (P : MarkedPolygonFamily A D x)
    {q : FanFace P} {u : faceDomain P q}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hc : X.projection u.val ∈ ⋃ i, range (c i).path) :
    ∃ i, MapsTo X.projection (spoke (baseLeft q.2) (baseRight q.2)) (range (c i).path) := by
  have hw : u.val ∈ cell X.group x ∩ (X.projection ⁻¹' ⋃ i, range (c i).path) :=
    ⟨faceLift_mem_cell P q u, hc⟩
  rw [intersect_cuff_preimage A] at hw
  obtain ⟨j, hj⟩ := mem_iUnion.mp hw.2
  have hj' : u.val ∈ (wall j).carrier := (meetingLine_carrier j).symm ▸ hj
  have hF (w : ℍ) (hwS : w ∈ spoke (baseLeft q.2) (baseRight q.2)) :
      coordinates w ∈ frontier (weakRegion A x (P.center q.1).val) := by
    rw [P.region_eq q.1]
    exact (base_spec q.2).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hwS)
  have hsub := frontier_spoke_subset_cuff_of_open_contact (P.center q.1).property.1 hF hu j hj'
  obtain ⟨g, hg⟩ := j.property.1
  have htrace : X.projection '' (wall j).carrier = range (c j.val.1).path := by
    rw [show (wall j).carrier = j.val.2 from meetingLine_carrier j, hg]
    exact projected_translate A j.val.1 g
  exact ⟨j.val.1, fun w hwS => htrace ▸ mem_image_of_mem X.projection (hsub hwS)⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshBaseCuffTrace
