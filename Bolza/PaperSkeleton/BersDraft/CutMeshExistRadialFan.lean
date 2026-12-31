/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistTriangleGerm
public import Bolza.PaperSkeleton.BersDraft.CutMeshRadialIncidence
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotGerms
import Bolza.PaperSkeleton.BersDraft.CutMeshGlobalFaceIncidence
import Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces
import Bolza.PaperSkeleton.BersDraft.CutTopologyConvexRadial
import Bolza.ThinPartTriangleAngles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialFan

open Set Filter Topology Model Geodesics
open CutMeshClosedFan CutMeshExistSlotGerms CutMeshExistSlotHeight CutMeshExistTriangleGerm
open CutMeshFanBases CutMeshFanCoverage CutMeshGlobalFaceIncidence CutMeshPolygonMarks
open CutMeshRadialIncidence CutMeshTriangleBoundary
open CutTopologyActiveFaces CutTopologyConvexRadial CutTopologyCuffAxes CutTopologyCuffCylinder
open CutTopologyCellRegions CutTopologyPolygonBoundary
open ThinPartFanMeasure ThinPartFanTriangles ThinPartNativeHalfspaces ThinPartTriangleSquare
open ThinPartTriangleAngles (triangle_swap determinant_swap)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

abbrev fanTriangle (P : MarkedPolygonFamily A D x) (R : regions A x) (i : fanBases P.marks R.val) :
    Set ℍ :=
  triangle (P.center R).val (baseLeft i) (baseRight i)

private theorem fanTriangle_interiors_disjoint (P : MarkedPolygonFamily A D x) (R : regions A x) :
    Pairwise (fun i j : fanBases P.marks R.val => Disjoint (interior (fanTriangle P R i))
      (interior (fanTriangle P R j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hyi hyj
  let u : faceDomain P ⟨R, i⟩ := ⟨y, interior_subset hyi⟩
  let v : faceDomain P ⟨R, j⟩ := ⟨y, interior_subset hyj⟩
  have he : closedFaceMap P ⟨R, i⟩ u = closedFaceMap P ⟨R, j⟩ v := rfl
  have hface := face_eq_of_interior_contact P (q := ⟨R, i⟩) (r := ⟨R, j⟩)
    (u := u) (v := v) hyi he
  exact hij (eq_of_heq (Sigma.mk.inj_iff.mp hface).2)

private theorem frontier_of_fanBase (P : MarkedPolygonFamily A D x) (R : regions A x)
    (i : fanBases P.marks R.val) {p : ℍ} (hp : p ∈ spoke (baseLeft i) (baseRight i)) :
    coordinates p ∈ frontier (weakRegion A x (P.center R).val) := by
  rw [P.region_eq R]
  exact (base_spec i).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hp)

private theorem fanBase_matches_ray (P : MarkedPolygonFamily A D x) (R : regions A x)
    {p w : ℍ} (hp : coordinates p ∈ frontier (weakRegion A x (P.center R).val))
    (hw : w ∈ openSpoke (P.center R).val p)
    (i : fanBases P.marks R.val) (hwi : w ∈ fanTriangle P R i) :
    p ∈ spoke (baseLeft i) (baseRight i) := by
  obtain ⟨v, hv, s, hs, _, hws⟩ :=
    (triangle_nested (P.center R).val (baseLeft i) (baseRight i) w).mpr hwi
  have hne : (P.center R).val ≠ p := by
    intro h
    apply hp.2
    rw [← h]
    exact (P.center R).property.2
  have hws0 : 0 < s := by
    refine lt_of_le_of_ne hs (Ne.symm ?_)
    intro he
    have hwz : w = (P.center R).val :=
      coordinates_injective (by simpa [he] using hws)
    exact ((openSpoke_eq_sdiff hne).le hw).2 (mem_insert_iff.mpr (Or.inl hwz))
  change coordinates w ∈ openSegment ℝ (coordinates (P.center R).val) (coordinates p) at hw
  rw [openSegment_eq_image] at hw
  obtain ⟨t, ht, hwt⟩ := hw
  have he := radial_frontier_unique (weakRegion_convex A x (P.center R).val)
    (P.center R).property.2 hp (frontier_of_fanBase P R i hv) ht.1 hws0 hwt.symm hws
  exact coordinates_injective he.1 ▸ hv

theorem fanTriangle_mem_iff_radial_endpoint (P : MarkedPolygonFamily A D x) (R : regions A x)
    {p w : ℍ} (hp : coordinates p ∈ frontier (weakRegion A x (P.center R).val))
    (hm : p ∈ P.marks) (hw : w ∈ openSpoke (P.center R).val p)
    (i : fanBases P.marks R.val) :
    w ∈ fanTriangle P R i ↔ p = baseLeft i ∨ p = baseRight i := by
  constructor
  · intro h
    have hbase := fanBase_matches_ray P R hp hw i h
    by_contra! hne
    have hgap := (base_spec i).2.2.2.2.2
    exact Set.disjoint_left.mp hgap (mem_image_of_mem coordinates hm)
      (mem_openSegment_of_ne_left_right (coordinates_injective.ne hne.1.symm)
        (coordinates_injective.ne hne.2.symm) ((spoke_mem_iff _ _ _).mp hbase))
  · intro h
    have hbase : p ∈ spoke (baseLeft i) (baseRight i) := by
      rcases h with rfl | rfl
      · exact (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)
      · exact (spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)
    have hws : w ∈ spoke (P.center R).val p :=
      (spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hw)
    exact (triangle_nested _ _ _ _).mp ⟨p, hbase, hws⟩

private def otherEndpoint (P : MarkedPolygonFamily A D x) (R : regions A x) (p : ℍ)
    (i : fanBases P.marks R.val) : ℍ := by
  classical
  exact if p = baseLeft i then baseRight i else baseLeft i

private theorem fanTriangle_from_radial_edge (P : MarkedPolygonFamily A D x) (R : regions A x)
    {p : ℍ} (i : fanBases P.marks R.val) (hp : p = baseLeft i ∨ p = baseRight i) :
    fanTriangle P R i = triangle (P.center R).val p (otherEndpoint P R p i) ∧
    determinant (P.center R).val p (otherEndpoint P R p i) ≠ 0 := by
  classical
  by_cases h : p = baseLeft i
  · simp only [otherEndpoint, if_pos h]
    rw [h]
    exact ⟨rfl, fanTriangle_determinant_ne P R i⟩
  · have h' := hp.resolve_left h
    simp only [otherEndpoint, if_neg h]
    rw [h']
    refine ⟨triangle_swap _ _ _, ?_⟩
    rw [determinant_swap]
    exact neg_ne_zero.mpr (fanTriangle_determinant_ne P R i)

/-- Each marked frontier endpoint has two incident fan bases in its
polygon. A transverse line near an interior point of the radial edge
detects the two faces. -/
theorem radial_fan_card_two (P : MarkedPolygonFamily A D x) (R : regions A x)
    {p w : ℍ} (hp : coordinates p ∈ frontier (weakRegion A x (P.center R).val))
    (hm : p ∈ P.marks) (hw : w ∈ openSpoke (P.center R).val p) :
    Nat.card {i : fanBases P.marks R.val // p = baseLeft i ∨ p = baseRight i} = 2 := by
  letI : Finite (fanBases P.marks R.val) := (fanBases_finite P.marksFinite R.val).to_subtype
  let e := Equiv.subtypeEquivRight (fanTriangle_mem_iff_radial_endpoint P R hp hm hw)
  rw [← Nat.card_congr e]
  let side (i : {i : fanBases P.marks R.val // w ∈ fanTriangle P R i}) :=
    triangleSide (P.center R).val p (otherEndpoint P R p i.val)
  have hcover : (⋃ i, fanTriangle P R i) ∈ 𝓝 w := by
    change (⋃ i : fanBases P.marks R.val, triangle (P.center R).val (baseLeft i) (baseRight i)) ∈ 𝓝 w
    rw [← native_eq_fanTriangles P R]
    apply coordinates_continuous.continuousAt.preimage_mem_nhds
    have hI := (weakRegion_convex A x (P.center R).val).openSegment_interior_closure_subset_interior
      (P.center R).property.2 (frontier_subset_closure hp) hw
    rw [← P.region_eq R]
    exact mem_interior_iff_mem_nhds.mp hI
  refine incident_card_two (T := fanTriangle P R) (f := edgeHeight (P.center R).val p ∘ coordinates)
    (fun i => (triangle_compact _ _ _).isClosed) hcover (fanTriangle_interiors_disjoint P R) side ?_ ?_
  · intro i
    obtain ⟨he, hd⟩ := fanTriangle_from_radial_edge P R i.val
      ((fanTriangle_mem_iff_radial_endpoint P R hp hm hw i.val).mp i.property)
    rw [he]
    exact triangle_germ_at_openSpoke hd hw
  · intro b
    apply openSpoke_mem_closure_strictHalf _ hw b
    intro h
    apply hp.2
    rw [← h]
    exact (P.center R).property.2

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRadialFan
