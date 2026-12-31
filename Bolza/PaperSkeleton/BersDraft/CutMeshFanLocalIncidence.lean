/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFanBases
public import Bolza.PaperSkeleton.BersDraft.CutMeshPolygonMarks
public import Bolza.PaperSkeleton.BersDraft.CutTopologyFanIncidence
import Bolza.PaperSkeleton.BersDraft.CutTopologyBoundaryEdgeContact

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshFanLocalIncidence

open Set Topology Model Geodesics
open CutMeshFanBases CutMeshPolygonMarks
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCellRegions CutTopologyPolygonBoundary
open CutTopologyActiveFaces CutTopologyBoundaryEdgeContact CutTopologyFanIncidence
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

private theorem marked_point_is_endpoint {W : Set ℍ} {p a b : ℍ}
    (hp : p ∈ W) (hgap : Disjoint (coordinates '' W) (openSegment ℝ (coordinates a) (coordinates b)))
    (hs : coordinates p ∈ segment ℝ (coordinates a) (coordinates b)) : p = a ∨ p = b := by
  by_contra! h
  exact Set.disjoint_left.mp hgap (mem_image_of_mem coordinates hp)
    (mem_openSegment_of_ne_left_right (coordinates_injective.ne h.1.symm)
      (coordinates_injective.ne h.2.symm) hs)

private theorem pair_eq_of_common_segment {W : Set ℍ} {a b u v : ℍ}
    (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b)
    (hgap : Disjoint (coordinates '' W) (openSegment ℝ (coordinates u) (coordinates v)))
    (hs : segment ℝ (coordinates a) (coordinates b) = segment ℝ (coordinates u) (coordinates v)) :
    s(a, b) = s(u, v) := by
  have ha' := marked_point_is_endpoint ha hgap
    (hs.le (left_mem_segment ℝ (coordinates a) (coordinates b)))
  have hb' := marked_point_is_endpoint hb hgap
    (hs.le (right_mem_segment ℝ (coordinates a) (coordinates b)))
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · exact (hab (ha'.trans hb'.symm)).elim
  · exact Sym2.eq_iff.mpr (Or.inl ⟨ha', hb'⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨ha', hb'⟩)
  · exact (hab (ha'.trans hb'.symm)).elim

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem fan_base_inter_subset_marks (P : MarkedPolygonFamily A D x) (R : regions A x)
    {i j : fanBases P.marks R.val} (hij : i ≠ j) :
    spoke (baseLeft i) (baseRight i) ∩ spoke (baseLeft j) (baseRight j) ⊆ P.marks := by
  have hi := (base_spec i).2
  have hj := (base_spec j).2
  have hF {r : Plane} (hr : r ∈ frontier R.val) :
      r ∈ frontier (weakRegion A x (P.center R).val) := by
    rw [P.region_eq R]
    exact hr
  have hreg {r : Plane} (hr : r ∈ frontier R.val) :
      r ∈ weakRegion A x (P.center R).val :=
    (weakRegion_closed A x (P.center R).val).closure_eq ▸ frontier_subset_closure (hF hr)
  intro p hp
  by_contra hpm
  have hopen {a b : ℍ} (ha : coordinates a ∈ coordinates '' P.marks)
      (hb : coordinates b ∈ coordinates '' P.marks) (h : p ∈ spoke a b) :
      coordinates p ∈ openSegment ℝ (coordinates a) (coordinates b) := by
    have hpa : p ≠ a := fun he => hpm (he.symm ▸ mem_marks_of_coordinates_mem ha)
    have hpb : p ≠ b := fun he => hpm (he.symm ▸ mem_marks_of_coordinates_mem hb)
    exact mem_openSegment_of_ne_left_right (coordinates_injective.ne hpa.symm)
      (coordinates_injective.ne hpb.symm) ((spoke_mem_iff _ _ _).mp h)
  have hi' := hopen hi.1 hi.2.1 hp.1
  have hj' := hopen hj.1 hj.2.1 hp.2
  have he := weakRegion_edge_eq_of_interior_overlap (P.center R).property.1
    hi.1 hi.2.1 hj.1 hj.2.1 hi.2.2.1 hj.2.2.1
    (hreg (hi.2.2.2.1 (left_mem_segment ℝ _ _)))
    (hreg (hi.2.2.2.1 (right_mem_segment ℝ _ _)))
    (hreg (hj.2.2.2.1 (left_mem_segment ℝ _ _)))
    (hreg (hj.2.2.2.1 (right_mem_segment ℝ _ _)))
    (hF (hi.2.2.2.1 ((spoke_mem_iff _ _ _).mp hp.1))) hi' hj' hi.2.2.2.2 hj.2.2.2.2
  have hpair := pair_eq_of_common_segment (mem_marks_of_coordinates_mem hi.1)
    (mem_marks_of_coordinates_mem hi.2.1) (fun h => hi.2.2.1 (congrArg coordinates h))
    hj.2.2.2.2 he
  exact hij (Subtype.ext ((base_spec i).1.trans (hpair.trans (base_spec j).1.symm)))

/-- Within one polygon, two faces meet at the center and along exactly
the radial edges determined by their common frontier endpoints. -/
theorem fanTriangle_inter_eq (P : MarkedPolygonFamily A D x) (R : regions A x)
    {i j : fanBases P.marks R.val} (hij : i ≠ j) :
    triangle (P.center R).val (baseLeft i) (baseRight i) ∩
      triangle (P.center R).val (baseLeft j) (baseRight j) =
        {(P.center R).val} ∪
          ⋃ w : (({baseLeft i, baseRight i} : Set ℍ) ∩ {baseLeft j, baseRight j} : Set ℍ),
            spoke (P.center R).val w.val := by
  have hF (k : fanBases P.marks R.val) (u : ℍ) (hu : u ∈ spoke (baseLeft k) (baseRight k)) :
      coordinates u ∈ frontier (weakRegion A x (P.center R).val) := by
    rw [P.region_eq R]
    exact (base_spec k).2.2.2.2.1 ((spoke_mem_iff _ _ _).mp hu)
  exact triangle_inter_eq_spokes_of_shared_endpoints (P.center R).property.2
    (hF i) (hF j) (base_spec i).2.2.2.2.2 (base_spec j).2.2.2.2.2
    (fan_base_inter_subset_marks P R hij)

end Bolza.PaperSkeleton.BersDraft.CutMeshFanLocalIncidence
