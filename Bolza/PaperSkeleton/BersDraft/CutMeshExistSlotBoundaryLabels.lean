/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBaseBoundaryLabel
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialSlots

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotBoundaryLabels

open Set Model Geodesics
open CutMeshBaseBoundaryLabel CutMeshClosedFan CutMeshFaceSlots CutMeshExistRadialSlots
open CutMeshPolygonMarks CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem radial_open_point_not_mem_boundary (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (i : Fin 3) (hi : i ≠ 1) (u : faceDomain P q)
    (hu : u.val ∈ openFaceSlot P q i) (a : Fin 3 × Bool) :
    closedFaceMap P q u ∉ boundary D a :=
  fun ha => Set.disjoint_left.mp (radialSlot_disjoint_cutBoundary P q i hi)
    ⟨u, hu, rfl⟩ (mem_iUnion.mpr ⟨a, ha⟩)

/-- The signed boundary label is constant along each open slot. -/
theorem openSlot_boundary_label_iff (P : MarkedPolygonFamily A D x)
    {q : FanFace P} {i : Fin 3} {u v : faceDomain P q}
    (hu : u.val ∈ openFaceSlot P q i) (hv : v.val ∈ openFaceSlot P q i)
    (a : Fin 3 × Bool) :
    closedFaceMap P q u ∈ boundary D a ↔ closedFaceMap P q v ∈ boundary D a := by
  by_cases hi : i = 1
  · subst i
    exact openBase_boundary_label_iff P (u := u) (v := v) hu hv a
  · exact ⟨fun h => (radial_open_point_not_mem_boundary P q i hi u hu a h).elim,
      fun h => (radial_open_point_not_mem_boundary P q i hi v hv a h).elim⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotBoundaryLabels
