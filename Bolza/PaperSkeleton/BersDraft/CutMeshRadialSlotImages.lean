/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceSlots
public import Bolza.PaperSkeleton.BersDraft.CutMeshRadialIncidence
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshRadialSlotImages

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshFanBases CutMeshPolygonMarks
open CutMeshTriangleBoundary CutMeshRadialIncidence
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyPolygonBoundary CutTopologyPolygonClosedMap
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- The frontier endpoint of slot 0 or 2, both read outwards from the
center. Slot 1 is the frontier base and uses no radial endpoint. -/
def radialEnd (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) : ℍ :=
  if i = 0 then baseLeft q.2 else baseRight q.2

theorem openFaceSlot_eq_radial (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (hi : i ≠ 1) :
    openFaceSlot P q i = openSpoke (P.center q.1).val (radialEnd P q i) := by
  fin_cases i
  · rfl
  · exact (hi rfl).elim
  · change coordinates ⁻¹'
      openSegment ℝ (coordinates (baseRight q.2)) (coordinates (P.center q.1).val) = _
    exact congrArg (fun S => coordinates ⁻¹' S) (openSegment_symm ℝ _ _)

theorem radialEnd_mem_frontier (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    coordinates (radialEnd P q i) ∈ frontier (weakRegion A x (P.center q.1).val) := by
  rw [P.region_eq q.1]
  unfold radialEnd
  split
  · exact (base_spec q.2).2.2.2.2.1 (left_mem_segment ℝ _ _)
  · exact (base_spec q.2).2.2.2.2.1 (right_mem_segment ℝ _ _)

def openSlotImage (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) : Set X.carrier :=
  closedFaceMap P q '' (Subtype.val ⁻¹' openFaceSlot P q i)

private theorem openSlot_subset_faceDomain (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) : openFaceSlot P q i ⊆ faceDomain P q := by
  intro u hu
  have hs : u ∈ faceSlot P q i := ((openFaceSlot_eq_sdiff P q i).le hu).1
  exact ((faceBoundary_eq_iUnion_slots P q).symm.le
    (mem_iUnion.mpr ⟨i, hs⟩)).1

private theorem closedFaceMap_eq_of_same_polygon_lift (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hqr : q.1 = r.1) (huv : u.val = v.val) : closedFaceMap P q u = closedFaceMap P r v := by
  rcases q with ⟨R, i⟩
  rcases r with ⟨S, j⟩
  change R = S at hqr
  subst S
  exact congrArg (P.closedMap R).map (Subtype.ext (congrArg coordinates huv))

private theorem openSlotImage_subset_of_same_domain (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} (hqr : q.1 = r.1)
    (hs : openFaceSlot P q i ⊆ openFaceSlot P r j) :
    openSlotImage P q i ⊆ openSlotImage P r j := by
  rintro _ ⟨u, hu, rfl⟩
  let v : faceDomain P r := ⟨u.val, openSlot_subset_faceDomain P r j (hs hu)⟩
  exact ⟨v, hs hu, closedFaceMap_eq_of_same_polygon_lift P hqr.symm rfl⟩

/-- Intersecting radial open slot images are equal. -/
theorem radialSlotImage_eq_of_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i j : Fin 3} (hi : i ≠ 1) (hj : j ≠ 1)
    (h : (openSlotImage P q i ∩ openSlotImage P r j).Nonempty) :
    openSlotImage P q i = openSlotImage P r j := by
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, he⟩ := h
  have hu' := (openFaceSlot_eq_radial P q i hi).le hu
  have hv' := (openFaceSlot_eq_radial P r j hj).le hv
  obtain ⟨hqr, hend⟩ := radialContact_eq_label P (radialEnd_mem_frontier P q i)
    (radialEnd_mem_frontier P r j) hu' hv' he.symm
  have hdom : openFaceSlot P q i = openFaceSlot P r j := by
    rw [openFaceSlot_eq_radial P q i hi, openFaceSlot_eq_radial P r j hj, hend]
    exact congrArg (fun R => openSpoke (P.center R).val (radialEnd P r j)) hqr
  exact le_antisymm (openSlotImage_subset_of_same_domain P hqr hdom.le)
    (openSlotImage_subset_of_same_domain P hqr.symm hdom.symm.le)

theorem radialSlotImage_disjoint_base (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i : Fin 3} (hi : i ≠ 1) :
    Disjoint (openSlotImage P q i) (openSlotImage P r 1) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  have hF : coordinates v.val ∈ frontier (weakRegion A x (P.center r.1).val) := by
    rw [P.region_eq r.1]
    have hv' : coordinates v.val ∈ openSegment ℝ (coordinates (baseLeft r.2))
        (coordinates (baseRight r.2)) := hv
    exact (base_spec r.2).2.2.2.2.1 (openSegment_subset_segment ℝ _ _ hv')
  exact radialContact_not_frontier P (radialEnd_mem_frontier P q i)
    ((openFaceSlot_eq_radial P q i hi).le hu) he.symm hF

end Bolza.PaperSkeleton.BersDraft.CutMeshRadialSlotImages
