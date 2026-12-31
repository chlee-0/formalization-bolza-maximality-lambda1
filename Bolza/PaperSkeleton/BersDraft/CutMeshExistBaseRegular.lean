/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBaseDeckOverlap
public import Bolza.PaperSkeleton.BersDraft.CutMeshClosedBase
public import Bolza.ThinPartCellGluing

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseRegular

open Set Topology Model Geodesics
open CutMeshBaseDeckOverlap CutMeshClosedBase CutMeshClosedFan CutMeshFaceFibres
open CutMeshFanBases CutMeshOverlapSpoke CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartBisectorIntersections ThinPartBisectorMeasure ThinPartCellGluing ThinPartCellSides
open ThinPartEmbeddedCollar ThinPartFanTriangles ThinPartFanMeasure ThinPartNativeDirichlet
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem openBase_mem_cell (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2)) : w ∈ cell X.group x :=
  faceLift_mem_cell P q ⟨w, openBase_subset_faceDomain P q hw⟩

private theorem base_ends_mem_overlap (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {g : X.group} {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hg : w ∈ cellOverlap X.group x g) :
    baseLeft q.2 ∈ cellOverlap X.group x g ∧ baseRight q.2 ∈ cellOverlap X.group x g :=
  endpoints_mem_overlap_of_open_contact (P.marksInCell (base_marks P q).1)
    (P.marksInCell (base_marks P q).2.1) hw hg

/-- A relative interior point of a marked base cannot be a Dirichlet
junction. Two active equalities there would both hold at both endpoints. -/
theorem openBase_not_junction (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2)) :
    w ∉ junctions X.group x := by
  rintro ⟨hwC, g, k, hg, hk, hgk, hties⟩
  have hwg : w ∈ cellOverlap X.group x g := by
    rw [cellOverlap_eq]
    exact ⟨hwC, hties.1⟩
  have hwk : w ∈ cellOverlap X.group x k := by
    rw [cellOverlap_eq]
    exact ⟨hwC, hties.2⟩
  obtain ⟨hgL, hgR⟩ := base_ends_mem_overlap P q hw hwg
  obtain ⟨hkL, hkR⟩ := base_ends_mem_overlap P q hw hwk
  rw [cellOverlap_eq] at hgL hgR hkL hkR
  exact (base_marks P q).2.2.1
    (native_pair_subsingleton X.group X.disjoint x g k hg hk hgk
      ⟨hgL.2, hkL.2⟩ ⟨hgR.2, hkR.2⟩)

/-- When one open base point is on a genuine Dirichlet side, the entire
open base stays on that open side. This also applies along a cuff. -/
theorem openBase_subset_openSide_of_contact (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {g : sides X.group x} {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hg : w ∈ openSide X.group x g.val) :
    openSpoke (baseLeft q.2) (baseRight q.2) ⊆ openSide X.group x g.val := by
  obtain ⟨hl, hr⟩ := base_ends_mem_overlap P q hw hg.1
  intro y hy
  have hyS := (spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hy)
  exact ⟨overlap_spoke_subset X.group x g.val _ _ hl hr hyS, openBase_not_junction P q hy⟩

theorem exists_openSide_of_openBase_frontier (P : MarkedPolygonFamily A D x)
    (q : FanFace P) {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hF : w ∈ frontier (cell X.group x)) : ∃ g : sides X.group x, w ∈ openSide X.group x g.val := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  obtain ⟨g, hg, hwE⟩ := (frontier_iff_overlap X.group X.disjoint x w).mp hF
  have hws : w ∈ openSide X.group x g := ⟨hwE, openBase_not_junction P q hw⟩
  exact ⟨⟨g, (side_iff_open_nonempty X.group X.disjoint x g).mpr ⟨hg, w, hws⟩⟩, hws⟩

/-- The native projection is injective on each open base, even when its
two closed endpoint images coincide. -/
theorem projection_injOn_openBase (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    InjOn X.projection (openSpoke (baseLeft q.2) (baseRight q.2)) := by
  letI compactQuotient : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  intro w hw v hv he
  have ha : ambientProjection X.group w = ambientProjection X.group v :=
    X.quotient.injective ((X.projection_eq w).trans (he.trans (X.projection_eq v).symm))
  by_cases hI : w ∈ interior (cell X.group x)
  · exact (interior_fiber_unique X.group X.disjoint x w v hI (openBase_mem_cell P q hv) ha).symm
  · have hF : w ∈ frontier (cell X.group x) := ⟨subset_closure (openBase_mem_cell P q hw), hI⟩
    obtain ⟨g, hg⟩ := exists_openSide_of_openBase_frontier P q hw hF
    exact openSide_projection_injective X.group X.disjoint x g hg
      (openBase_subset_openSide_of_contact P q hw hg hv) ha

end Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseRegular
