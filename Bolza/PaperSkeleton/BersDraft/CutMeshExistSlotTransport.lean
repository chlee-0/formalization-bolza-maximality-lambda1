/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshRadialSlotImages
import Bolza.PaperSkeleton.BersDraft.CutMeshOpenBaseTransport

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotTransport

open Set Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshOpenBaseTransport CutMeshPolygonMarks
open CutMeshRadialIncidence CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem radial_transport_of_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} {u : faceDomain P q} {v : faceDomain P r}
    (hi : i ≠ 1) (hj : j ≠ 1)
    (hu : u.val ∈ openFaceSlot P q i) (hv : v.val ∈ openFaceSlot P r j)
    (he : closedFaceMap P q u = closedFaceMap P r v) :
    u.val = v.val ∧ openFaceSlot P q i = openFaceSlot P r j := by
  have hu' := (openFaceSlot_eq_radial P q i hi).le hu
  have hv' := (openFaceSlot_eq_radial P r j hj).le hv
  have huF := radialEnd_mem_frontier P q i
  have hvF := radialEnd_mem_frontier P r j
  obtain ⟨hqr, hend⟩ := radialContact_eq_label P (u := u) (v := v) huF hvF hu' hv' he
  refine ⟨(radialContact_eq_lift_and_region P (u := u) (v := v) huF hu' he).1, ?_⟩
  rw [openFaceSlot_eq_radial P q i hi, openFaceSlot_eq_radial P r j hj, hend]
  exact congrArg (fun R => openSpoke (P.center R).val (radialEnd P r j)) hqr

/-- Contact in the cut gives one deck transport of the whole native open slot.
The transport is the identity for radial slots. -/
theorem openSlots_transport_of_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openFaceSlot P q i) (hv : v.val ∈ openFaceSlot P r j)
    (he : closedFaceMap P q u = closedFaceMap P r v) :
    ∃ g : X.group, (g : ℍ ≃ᵢ ℍ) u.val = v.val ∧
      (g : ℍ ≃ᵢ ℍ) '' openFaceSlot P q i = openFaceSlot P r j := by
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 1
    · subst j
      exact openBases_transport_of_contact P (u := u) (v := v) hu hv he
    · exact (Set.disjoint_left.mp (radialSlotImage_disjoint_base P (q := r) (r := q) hj)
        ⟨v, hv, he.symm⟩ ⟨u, hu, rfl⟩).elim
  · by_cases hj : j = 1
    · subst j
      exact (Set.disjoint_left.mp (radialSlotImage_disjoint_base P (q := q) (r := r) hi)
        ⟨u, hu, rfl⟩ ⟨v, hv, he.symm⟩).elim
    · obtain ⟨huv, hs⟩ := radial_transport_of_contact P (q := q) (r := r) (i := i) (j := j)
        (u := u) (v := v) hi hj hu hv he
      refine ⟨1, huv, ?_⟩
      change id '' openFaceSlot P q i = openFaceSlot P r j
      rw [image_id, hs]

end Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotTransport
