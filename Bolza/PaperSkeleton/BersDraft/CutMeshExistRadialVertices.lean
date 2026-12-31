/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCorners
public import Bolza.PaperSkeleton.BersDraft.CutMeshRadialSlotImages
import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialVertices

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshExistCorners CutMeshFanBases CutMeshPolygonMarks
open CutMeshRadialIncidence CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyPolygonBoundary
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem radial_ne_center_image (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i : Fin 3} {u : faceDomain P q}
    (hu : u.val ∈ openSpoke (P.center q.1).val (radialEnd P q i))
    (he : closedFaceMap P q u = cornerImage P r 0) : False := by
  have hF := radialEnd_mem_frontier P q i
  have hne : (P.center q.1).val ≠ radialEnd P q i := by
    intro h
    apply hF.2
    rw [← h]
    exact (P.center q.1).property.2
  obtain ⟨hLift, hR⟩ :=
    radialContact_eq_lift_and_region P (v := cornerPoint P r 0) hF hu he
  have hcenter : u.val = (P.center q.1).val :=
    hLift.trans (congrArg (fun R => (P.center R).val) hR.symm)
  exact ((openSpoke_eq_sdiff hne).le hu).2 (mem_insert_iff.mpr (Or.inl hcenter))

/-- No corner of any fan face represents an interior point of a radial
edge in the cut. -/
theorem cornerImage_not_mem_openRadial (P : MarkedPolygonFamily A D x)
    (q r : FanFace P) (i j : Fin 3) (hi : i ≠ 1) :
    cornerImage P r j ∉ openSlotImage P q i := by
  rintro ⟨u, hu, he⟩
  have hu' := (openFaceSlot_eq_radial P q i hi).le hu
  have hF := radialEnd_mem_frontier P q i
  fin_cases j
  · exact radial_ne_center_image P (i := i) hu' he
  · exact radialContact_not_frontier P (v := cornerPoint P r 1) hF hu' he
      (radialEnd_mem_frontier P r 0)
  · exact radialContact_not_frontier P (v := cornerPoint P r 2) hF hu' he
      (radialEnd_mem_frontier P r 2)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialVertices
