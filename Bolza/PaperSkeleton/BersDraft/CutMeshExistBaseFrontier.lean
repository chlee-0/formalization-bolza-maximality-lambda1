/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBaseDeckOverlap
import Bolza.PaperSkeleton.BersDraft.CutMeshFanLocalIncidence
import Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseFrontier

open Set Topology Model Geodesics
open CutMeshBaseDeckOverlap CutMeshClosedFan CutMeshFanBases CutMeshFanCoverage
open CutMeshFanLocalIncidence CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyActiveFaces CutTopologyCellRegions CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartBisectorMeasure ThinPartFanTriangles ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem openBase_mem_region_frontier (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2)) :
    coordinates w ∈ frontier q.1.val :=
  (base_spec q.2).2.2.2.2.1 (openSegment_subset_segment ℝ _ _ hw)

theorem openBase_mem_region (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2)) :
    coordinates w ∈ q.1.val := by
  have hc : IsClosed q.1.val := by
    rw [← P.region_eq q.1]
    exact weakRegion_closed A x _
  rw [← hc.closure_eq]
  exact frontier_subset_closure (openBase_mem_region_frontier P q hw)

/-- Away from the common marks, precisely one base of a specified
polygon contains a given frontier point. -/
theorem existsUnique_base_of_unmarked_frontier (P : MarkedPolygonFamily A D x)
    (R : regions A x) {w : ℍ} (hw : coordinates w ∈ frontier R.val) (hm : w ∉ P.marks) :
    ∃! i : fanBases P.marks R.val, w ∈ openSpoke (baseLeft i) (baseRight i) := by
  rw [frontier_eq_fanBases P R] at hw
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw
  have hL : w ≠ baseLeft i := fun h => hm (h.symm ▸ (base_marks P ⟨R, i⟩).1)
  have hR : w ≠ baseRight i := fun h => hm (h.symm ▸ (base_marks P ⟨R, i⟩).2.1)
  have hwi : w ∈ openSpoke (baseLeft i) (baseRight i) :=
    mem_openSegment_of_ne_left_right (coordinates_injective.ne hL.symm)
      (coordinates_injective.ne hR.symm) hi
  refine ⟨i, hwi, fun j hj => ?_⟩
  by_contra hji
  exact hm (fan_base_inter_subset_marks P R hji
    ⟨(spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hj),
      (spoke_mem_iff _ _ _).mpr hi⟩)

/-- Pairing preserves the absence of a common mark on an overlap. -/
theorem paired_not_mem_marks (P : MarkedPolygonFamily A D x)
    (g : X.group) {w : ℍ} (hw : w ∈ cellOverlap X.group x g) (hm : w ∉ P.marks) :
    (g : ℍ ≃ᵢ ℍ).symm w ∉ P.marks := by
  intro hp
  let e := (g : ℍ ≃ᵢ ℍ).symm
  have hE : e w ∈ cellOverlap X.group x g⁻¹ :=
    cellOverlap_paired X.group x g ▸ mem_image_of_mem e hw
  have h : e w ∈ e '' (P.marks ∩ cellOverlap X.group x g) :=
    (P.pairedMarks g).symm ▸ (show e w ∈ P.marks ∩ cellOverlap X.group x g⁻¹ from ⟨hp, hE⟩)
  obtain ⟨v, hv, he⟩ := h
  exact hm (e.injective he ▸ hv.1)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseFrontier
