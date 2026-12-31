/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomClippedParentSides
import all Bolza.TorusTwoHoledGeomClippedParentSides
import Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior
import Bolza.PaperSkeleton.BersDraft.CutTopologyConvexRadial
import Bolza.ThinPartCellRadial
import Bolza.ThinPartCellGluing
import Bolza.ThinPartFanMeasure
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomClippedRadialSewing

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutMeshTriangleBoundary CutMeshFanBases CutMeshRegionInterior
open CutMeshExistRefinedFaceLabels (nativeCorner)
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeChildSide CutMeshEqualityPantsNativeEdgeSupport
open CutMeshEqualityPantsNativeHeight (spoke_left spoke_right vertexSet)
open CutMeshEqualityPantsNativeSideConverse (edge_end_ne)
open CutTopologyPolygonBoundary CutTopologyConvexRadial CutTopologyActiveFaces
open ThinPartNativeHalfspaces ThinPartCellRadial ThinPartCellGluing ThinPartEmbeddedCollar
open ThinPartFanMeasure (spoke)
open ThinPartFanTriangles (spoke_mem_iff)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutCompatibleCore TorusTwoHoledCutMarkedClipping
open TorusTwoHoledCutClippedTriangles TorusTwoHoledGeomClippedFaceSelection
open TorusTwoHoledGeomClippedParentReadout TorusTwoHoledGeomClippedParentSides
open TorusTwoHoledGeomClippedLeafParameters
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {o : ℍ} {C : CompatibleCore A} {M : MarkedClipping c o} {d : ℕ}

private def radialEnd (q : Face M) (i : Fin 3) : ℍ :=
  if i = 0 then baseLeft q.2 else baseRight q.2

private theorem radial_pair (q : Face M) (i : Fin 3) (hi : i ≠ 1) :
    s(nativeCorner (nativeTriangle M q) i, nativeCorner (nativeTriangle M q) (i + 1)) =
      s((M.center q.1).val, radialEnd q i) := by
  fin_cases i
  · rfl
  · exact (hi rfl).elim
  · exact Sym2.eq_swap

private theorem radial_open_slot (q : Face M) (i : Fin 3) (hi : i ≠ 1) :
    slotOpenSpoke (nativeTriangle M q) i = openSpoke (M.center q.1).val (radialEnd q i) :=
  openSpoke_eq_of_pair_eq (radial_pair q i hi)

private theorem base_mem_frontier (q : Face M) {u : ℍ}
    (hu : u ∈ spoke (baseLeft q.2) (baseRight q.2)) :
    coordinates u ∈ frontier (weakRegion M.axes o (M.center q.1).val) := by
  rw [M.region_eq q.1]
  exact (base_spec q.2).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hu)

private theorem radialEnd_mem_frontier (q : Face M) (i : Fin 3) :
    coordinates (radialEnd q i) ∈ frontier (weakRegion M.axes o (M.center q.1).val) := by
  apply base_mem_frontier q
  by_cases hi : i = 0
  · rw [radialEnd, if_pos hi]
    exact (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)
  · rw [radialEnd, if_neg hi]
    exact (spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)

private theorem radial_contact_eq_region (S : ClippedFaceSelection C M d)
    {q r : Face M} {i : Fin 3} (hi : i ≠ 1)
    (u : (nativeTriangle M q).region) (v : (nativeTriangle M r).region)
    (hu : u.val ∈ slotOpenSpoke (nativeTriangle M q) i)
    (h : parentCutPoint S q u = parentCutPoint S r v) :
    u.val = v.val ∧ q.1 = r.1 ∧
      coordinates u.val ∈ interior (weakRegion M.axes o (M.center q.1).val) := by
  have hOpen := (radial_open_slot q i hi).le hu
  have hI := (weakRegion_convex M.axes o (M.center q.1).val).openSegment_interior_closure_subset_interior
    (M.center q.1).property.2 (frontier_subset_closure (radialEnd_mem_frontier q i)) hOpen
  have hc := (coordinates_mem_interior X.group o u.val).mp (interior_mono inter_subset_left hI)
  have hp := projected_parent_contact S h
  have ha := X.quotient.injective ((X.projection_eq u.val).trans (hp.trans (X.projection_eq v.val).symm))
  have huv := (interior_fiber_unique X.group X.disjoint o u.val v.val hc
    (clipped_parent_subset_cell r v.property) ha).symm
  have hv : coordinates u.val ∈ weakRegion M.axes o (M.center r.1).val := by
    rw [huv, M.region_eq r.1]
    exact triangle_subset_region M r v.property
  have he := weakRegion_eq_of_interior_contact (M.center q.1).property.1 (M.center r.1).property.1 hI hv
  exact ⟨huv, Subtype.ext ((M.region_eq q.1).symm.trans (he.trans (M.region_eq r.1))), hI⟩

private theorem radial_receiving_side (q r : Face M) {i : Fin 3} (hi : i ≠ 1)
    {u v : ℍ} (hu : u ∈ slotOpenSpoke (nativeTriangle M q) i)
    (hv : v ∈ (nativeTriangle M r).region) (hvI : v ∉ interior (nativeTriangle M r).region)
    (huv : u = v) (hreg : q.1 = r.1)
    (hI : coordinates u ∈ interior (weakRegion M.axes o (M.center q.1).val)) :
    ∃ j ≠ 1, v ∈ slotOpenSpoke (nativeTriangle M r) j := by
  have hI' : coordinates v ∈ interior (weakRegion M.axes o (M.center r.1).val) := by rwa [huv, hreg] at hI
  have hOpen := (radial_open_slot q i hi).le hu
  have hne : (M.center q.1).val ≠ radialEnd q i := fun h =>
    (radialEnd_mem_frontier q i).2 (h ▸ (M.center q.1).property.2)
  have huN : u ≠ (M.center q.1).val := by
    intro he
    exact ((openSpoke_eq_sdiff hne).le hOpen).2 (mem_insert_iff.mpr (Or.inl he))
  have hvN : v ∉ vertexSet (nativeTriangle M r) := by
    intro he
    change v ∈ ({(M.center r.1).val, baseLeft r.2, baseRight r.2} : Set ℍ) at he
    rcases mem_insert_iff.mp he with h | h
    · exact huN (huv.trans (h.trans (congrArg (fun R => (M.center R).val) hreg).symm))
    · rcases mem_insert_iff.mp h with h | h
      · rw [h] at hI'
        exact (base_mem_frontier r (spoke_left _ _)).2 hI'
      · have he := mem_singleton_iff.mp h
        rw [he] at hI'
        exact (base_mem_frontier r (spoke_right _ _)).2 hI'
  obtain ⟨j, hj⟩ := exists_slotSpoke_of_boundary (triangle_nondegenerate M r) hv hvI
  have he := native_corner_edge (nativeTriangle M r) j
  obtain ⟨h₀, h₁⟩ := edge_vertices he
  have hjo : v ∈ slotOpenSpoke (nativeTriangle M r) j :=
    (openSpoke_eq_sdiff (edge_end_ne _ (triangle_nondegenerate M r) he)).symm.le
      ⟨hj, fun h => hvN (pair_subset h₀ h₁ h)⟩
  refine ⟨j, ?_, hjo⟩
  intro hj1
  subst j
  exact (base_mem_frontier r hj).2 hI'

/-- An original radial slot has the literal identity transport in its
polygon. Both copies have the same terminal marked point. -/
theorem clipped_radial_slot_transport (S : ClippedFaceSelection C M d)
    (q r : Face M) (i : Fin 3) (hi : i ≠ 1)
    (u : (nativeTriangle M q).region) (v : (nativeTriangle M r).region)
    (hu : u.val ∈ slotOpenSpoke (nativeTriangle M q) i)
    (hv : v.val ∉ interior (nativeTriangle M r).region)
    (h : parentCutPoint S q u = parentCutPoint S r v) :
    ∃ j, v.val ∈ slotOpenSpoke (nativeTriangle M r) j ∧ u.val = v.val ∧
      s(nativeCorner (nativeTriangle M q) i, nativeCorner (nativeTriangle M q) (i + 1)) =
        s(nativeCorner (nativeTriangle M r) j, nativeCorner (nativeTriangle M r) (j + 1)) ∧ q.1 = r.1 := by
  obtain ⟨huv, hreg, hI⟩ := radial_contact_eq_region S hi u v hu h
  obtain ⟨j, hj, hvj⟩ := radial_receiving_side q r hi hu v.property hv huv hreg hI
  have hq := (radial_open_slot q i hi).le hu
  have hr := (radial_open_slot r j hj).le hvj
  have hr' : u.val ∈ openSpoke (M.center q.1).val (radialEnd r j) := by
    rw [huv, hreg]
    exact hr
  have hp := radialEnd_mem_frontier q i
  have hs := radialEnd_mem_frontier r j
  rw [← hreg] at hs
  change coordinates u.val ∈ openSegment ℝ (coordinates (M.center q.1).val)
    (coordinates (radialEnd q i)) at hq
  change coordinates u.val ∈ openSegment ℝ (coordinates (M.center q.1).val)
    (coordinates (radialEnd r j)) at hr'
  rw [openSegment_eq_image] at hq hr'
  obtain ⟨a, ha, hpa⟩ := hq
  obtain ⟨b, hb, hsb⟩ := hr'
  have he := radial_frontier_unique (weakRegion_convex M.axes o (M.center q.1).val)
    (M.center q.1).property.2 hp hs ha.1 hb.1 hpa.symm hsb.symm
  refine ⟨j, hvj, huv, ?_, hreg⟩
  rw [radial_pair q i hi, radial_pair r j hj, coordinates_injective he.1]
  exact congrArg (fun R => s((M.center R).val, radialEnd r j)) hreg

end Bolza.TorusTwoHoledGeomClippedRadialSewing
