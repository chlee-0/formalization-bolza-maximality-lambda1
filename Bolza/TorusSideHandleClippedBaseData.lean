/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClippedTriangles
public import Bolza.PaperSkeleton.BersDraft.CutMeshBaseDeckOverlap
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleClippedBaseData

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshFanBases CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyPolygonBoundary CutTopologyDirichletChambers CutTopologyFrontierSpokeSupport
open ThinPartNativeHalfspaces ThinPartNativeDirichlet ThinPartFanTriangles ThinPartFanMeasure
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

/-- The root edges of the actual clipped fan join consecutive marks. -/
theorem clipped_base_marks (P : MarkedClipping c o) (q : Face P) :
    baseLeft q.2 ∈ P.marks ∧ baseRight q.2 ∈ P.marks ∧ baseLeft q.2 ≠ baseRight q.2 ∧
      Disjoint P.marks (openSpoke (baseLeft q.2) (baseRight q.2)) := by
  have h := (base_spec q.2).2
  refine ⟨mem_marks_of_coordinates_mem h.1, mem_marks_of_coordinates_mem h.2.1,
    fun he => h.2.2.1 (congrArg coordinates he), ?_⟩
  exact disjoint_left.mpr (fun _ hw ho =>
    disjoint_left.mp h.2.2.2.2 (mem_image_of_mem coordinates hw) ho)

theorem clipped_base_mem_cell (P : MarkedClipping c o) (q : Face P) :
    spoke (baseLeft q.2) (baseRight q.2) ⊆ cell X.group o := by
  rw [← triangles_cover_cell P]
  exact (baseSpoke_subset_triangle (P.center q.1).val (baseLeft q.2) (baseRight q.2)).trans
    (subset_iUnion (fun r => (nativeTriangle P r).region) q)

theorem clipped_base_mem_frontier (P : MarkedClipping c o) (q : Face P)
    {w : ℍ} (hw : w ∈ spoke (baseLeft q.2) (baseRight q.2)) :
    coordinates w ∈ frontier (weakRegion P.axes o (P.center q.1).val) := by
  rw [P.region_eq q.1]
  exact (base_spec q.2).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hw)

theorem clipped_base_endpoints_on_cuff (P : MarkedClipping c o) {q : Face P}
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (i : CellWall P.axes o) (hi : w ∈ (wall i).carrier) :
    baseLeft q.2 ∈ (wall i).carrier ∧ baseRight q.2 ∈ (wall i).carrier := by
  have h := frontier_spoke_subset_cuff_of_open_contact (P.center q.1).property.1
    (fun z hz => clipped_base_mem_frontier P q hz) hw i hi
  exact ⟨h ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)),
    h ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _))⟩

end Bolza.TorusSideHandleClippedBaseData
