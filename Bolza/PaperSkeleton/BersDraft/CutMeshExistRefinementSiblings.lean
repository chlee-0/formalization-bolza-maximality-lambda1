/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSeam
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSiblings

open Set Topology
open ThinPartFanTriangles ThinPartFanMeasure ThinPartTriangleSquare
open ThinPartJunctionCorners (triangle_cyclic)
open ThinPartTriangleDirections (determinant_cyclic)
open CutMeshTriangleBoundary CutMeshTriangleInterior
open HyperellipticMidpoint
open CutMeshEqualityPantsNativeMidpoint CutMeshEqualityPantsNativeRefinement
open CutMeshExistRefinementHeight CutMeshExistRefinementSeam
open scoped UpperHalfPlane

theorem corner_inter_next (x y z : ℍ) (h : determinant x y z ≠ 0) :
    triangle x (midpoint x y) (midpoint x z) ∩
      triangle y (midpoint y z) (midpoint x y) = {midpoint x y} := by
  let a := midpoint x y
  let b := midpoint y z
  let c := midpoint x z
  let d := determinant x y z
  obtain ⟨hx, hy, _, hb, ha, hc⟩ := corner_height_signs x y z h
  have hslice := triangle_zero_eq_firstVertex (p := a) (q := c) (s := d) ha hy hb
  change triangle x a c ∩ triangle y b a = {a}
  rw [← triangle_cyclic a y b]
  ext w
  constructor
  · rintro ⟨h₁, h₂⟩
    have hn := height_nonneg_on_triangle hx.le (le_of_eq ha.symm) (le_of_eq hc.symm) h₁
    have hp := height_nonpos_on_triangle (le_of_eq ha) hy.le hb.le h₂
    rw [← hslice]
    exact ⟨h₂, le_antisymm hp hn⟩
  · intro hw
    obtain rfl := mem_singleton_iff.mp hw
    exact ⟨leftSpoke_subset_triangle x a c ((spoke_mem_iff _ _ _).mpr
      (right_mem_segment ℝ _ _)), ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩⟩

theorem corner_inter_middle (x y z : ℍ) (h : determinant x y z ≠ 0) :
    triangle x (midpoint x y) (midpoint x z) ∩
      triangle (midpoint x y) (midpoint y z) (midpoint x z) =
        spoke (midpoint x y) (midpoint x z) := by
  let a := midpoint x y
  let b := midpoint y z
  let c := midpoint x z
  let d := determinant x y z
  obtain ⟨hx, _, _, hb, ha, hc⟩ := corner_height_signs x y z h
  have hslice := triangle_zero_eq_baseSpoke (p := a) (q := c) (s := d) hx.ne' ha hc
  change triangle x a c ∩ triangle a b c = spoke a c
  ext w
  constructor
  · rintro ⟨h₁, h₂⟩
    have hn := height_nonneg_on_triangle hx.le (le_of_eq ha.symm) (le_of_eq hc.symm) h₁
    have hp := height_nonpos_on_triangle (le_of_eq ha) hb.le (le_of_eq hc) h₂
    rw [← hslice]
    exact ⟨h₁, le_antisymm hp hn⟩
  · exact fun hw => ⟨baseSpoke_subset_triangle x a c hw, rightSpoke_subset_triangle a b c hw⟩

private theorem corner_det (x y z : ℍ) (h : determinant x y z ≠ 0) :
    determinant x (midpoint x y) (midpoint x z) ≠ 0 := by
  let T : NativeTriangle := ⟨x, y, z⟩
  have hchild : T.child 0 ∈ T.descendants 1 :=
    mem_iUnion.mpr ⟨(0 : Fin 4), mem_singleton _⟩
  exact NativeTriangle.descendant_det_ne (T := T) h hchild

private theorem corner_disjoint_next (x y z : ℍ) (h : determinant x y z ≠ 0) :
    Disjoint (interior (triangle x (midpoint x y) (midpoint x z)))
      (interior (triangle y (midpoint y z) (midpoint x y))) := by
  refine disjoint_left.mpr (fun w hw hw' => ?_)
  have hc : w ∈ ({midpoint x y} : Set ℍ) := by
    rw [← corner_inter_next x y z h]
    exact ⟨interior_subset hw, interior_subset hw'⟩
  obtain rfl := mem_singleton_iff.mp hc
  exact spoke_left_not_mem_triangleInterior (corner_det x y z h)
    ((spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)) hw

private theorem corner_disjoint_middle (x y z : ℍ) (h : determinant x y z ≠ 0) :
    Disjoint (interior (triangle x (midpoint x y) (midpoint x z)))
      (interior (triangle (midpoint x y) (midpoint y z) (midpoint x z))) := by
  refine disjoint_left.mpr (fun w hw hw' => ?_)
  have hc : w ∈ spoke (midpoint x y) (midpoint x z) := by
    rw [← corner_inter_middle x y z h]
    exact ⟨interior_subset hw, interior_subset hw'⟩
  exact spoke_base_not_mem_triangleInterior (corner_det x y z h) hc hw

/-- The four midpoint children have disjoint open interiors. -/
theorem child_interiors_disjoint (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0) :
    Pairwise fun i j : Fin 4 => Disjoint (interior (T.child i).region) (interior (T.child j).region) := by
  obtain ⟨x, y, z⟩ := T
  have h₁ : determinant y z x ≠ 0 := by rwa [determinant_cyclic]
  have h₂ : determinant z x y ≠ 0 := by rw [determinant_cyclic]; exact h₁
  have h01 := corner_disjoint_next x y z h
  have h12 := corner_disjoint_next y z x h₁
  have h20 := corner_disjoint_next z x y h₂
  rw [midpoint_comm y x, midpoint_comm z x] at h12
  rw [midpoint_comm z x, midpoint_comm z y] at h20
  have h03 := corner_disjoint_middle x y z h
  have h13 := corner_disjoint_middle y z x h₁
  rw [midpoint_comm y x, midpoint_comm z x,
    ← triangle_cyclic (midpoint x y) (midpoint y z) (midpoint x z)] at h13
  have h23 := corner_disjoint_middle z x y h₂
  rw [midpoint_comm z x, midpoint_comm z y,
    triangle_cyclic (midpoint x z) (midpoint x y) (midpoint y z)] at h23
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact h01
    | exact h01.symm
    | exact h12
    | exact h12.symm
    | exact h20
    | exact h20.symm
    | exact h03
    | exact h03.symm
    | exact h13
    | exact h13.symm
    | exact h23
    | exact h23.symm

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementSiblings
