/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBaseCuffTrace
import Mathlib.Topology.Connected.Clopen

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshBaseBoundaryLabel

open Set Topology Model Geodesics
open CutMeshBaseCuffTrace CutMeshClosedBase CutMeshClosedFan CutMeshFanBases
open CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open ThinPartFanMeasure ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

private theorem boundary_closed (D : CuffCollars c) (a : Fin 3 × Bool) :
    IsClosed (boundary D a) := by
  have h : Continuous (boundaryMap D a) :=
    (ambientChart_openEmbedding D a.1).continuous.comp (continuous_const.prodMk continuous_id)
  exact (isCompact_range h).isClosed

private theorem preconnected_subset_boundary_of_touch (D : CuffCollars c)
    {S : Set X.carrier} (hS : IsPreconnected S)
    (hcover : S ⊆ ⋃ a : Fin 3 × Bool, boundary D a)
    {a : Fin 3 × Bool} {y : X.carrier} (hy : y ∈ S) (ha : y ∈ boundary D a) :
    S ⊆ boundary D a := by
  let other : Set X.carrier := ⋃ b : {b : Fin 3 × Bool // b ≠ a}, boundary D b.val
  have hclosed : IsClosed other :=
    isClosed_iUnion_of_finite (fun b : {b : Fin 3 × Bool // b ≠ a} => boundary_closed D b.val)
  have hd : Disjoint (boundary D a) other := by
    apply Set.disjoint_left.mpr
    intro z hz hzO
    obtain ⟨b, hb⟩ := mem_iUnion.mp hzO
    exact Set.disjoint_left.mp (boundary_pairwise_disjoint D (Ne.symm b.property)) hz hb
  have hc : S ⊆ boundary D a ∪ other := by
    intro z hz
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hcover hz)
    by_cases he : b = a
    · exact Or.inl (he ▸ hb)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨b, he⟩, hb⟩)
  have hempty : S ∩ (boundary D a ∩ other) = ∅ :=
    eq_empty_of_forall_notMem (fun _ h => Set.disjoint_left.mp hd h.2.1 h.2.2)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS _ _ (boundary_closed D a)
      hclosed hc hempty with h | h
  · exact h
  · exact (Set.disjoint_left.mp hd ha (h hy)).elim

/-- The signed boundary label at any open contact on a cuff is the label
of the whole closed base. -/
theorem closedBase_mapsTo_boundary_of_contact (P : MarkedPolygonFamily A D x)
    {q : FanFace P} {u : faceDomain P q}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    {a : Fin 3 × Bool} (ha : closedFaceMap P q u ∈ boundary D a) :
    MapsTo (closedFaceMap P q) (Subtype.val ⁻¹' spoke (baseLeft q.2) (baseRight q.2)) (boundary D a) := by
  let S := closedFaceMap P q '' (Subtype.val ⁻¹' spoke (baseLeft q.2) (baseRight q.2))
  have huB : u.val ∈ spoke (baseLeft q.2) (baseRight q.2) :=
    (spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hu)
  have hp := (closedFaceMap_mem_boundary_union_iff P q u).mp (mem_iUnion.mpr ⟨a, ha⟩)
  obtain ⟨i, hi⟩ := closedBase_projects_to_cuff_of_contact P hu hp
  have hcover : S ⊆ ⋃ a : Fin 3 × Bool, boundary D a := by
    rintro _ ⟨v, hv, rfl⟩
    exact (closedFaceMap_mem_boundary_union_iff P q v).mpr (mem_iUnion.mpr ⟨i, hi hv⟩)
  have hall := preconnected_subset_boundary_of_touch D (closedBaseImage_preconnected P q)
    hcover (mem_image_of_mem (closedFaceMap P q) huB) ha
  exact fun v hv => hall (mem_image_of_mem (closedFaceMap P q) hv)

theorem openBase_boundary_label_iff (P : MarkedPolygonFamily A D x)
    {q : FanFace P} {u v : faceDomain P q}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (hv : v.val ∈ openSpoke (baseLeft q.2) (baseRight q.2)) (a : Fin 3 × Bool) :
    closedFaceMap P q u ∈ boundary D a ↔ closedFaceMap P q v ∈ boundary D a :=
  ⟨fun h => closedBase_mapsTo_boundary_of_contact P hu h
      ((spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hv)),
    fun h => closedBase_mapsTo_boundary_of_contact P hv h
      ((spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hu))⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshBaseBoundaryLabel
