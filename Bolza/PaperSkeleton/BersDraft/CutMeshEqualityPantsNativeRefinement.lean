/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSplit
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSubtriangle
import Bolza.ThinPartTriangleDirections
import Bolza.ThinPartTriangleAngles
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement

open Set
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure ThinPartTriangleSquare
open ThinPartTriangleDirections (determinant_cyclic)
open ThinPartTriangleAngles (determinant_swap)
open CutMeshEqualityPantsNativeMidpoint CutMeshEqualityPantsNativeSplit
open HyperellipticMidpoint
open scoped UpperHalfPlane

structure NativeTriangle where
  x : ℍ
  y : ℍ
  z : ℍ

namespace NativeTriangle

def region (T : NativeTriangle) : Set ℍ := triangle T.x T.y T.z

def child (T : NativeTriangle) : Fin 4 → NativeTriangle :=
  let a := midpoint T.x T.y
  let b := midpoint T.y T.z
  let c := midpoint T.x T.z
  ![⟨T.x, a, c⟩, ⟨T.y, b, a⟩, ⟨T.z, c, b⟩, ⟨a, b, c⟩]

def descendants : ℕ → NativeTriangle → Set NativeTriangle
  | 0, T => {T}
  | n + 1, T => ⋃ i : Fin 4, descendants n (T.child i)

def sidesBounded (T : NativeTriangle) (d : ℝ) : Prop :=
  dist T.x T.y ≤ d ∧ dist T.y T.z ≤ d ∧ dist T.z T.x ≤ d

theorem vertices_mem (T : NativeTriangle) : T.x ∈ T.region ∧ T.y ∈ T.region ∧ T.z ∈ T.region := by
  change T.x ∈ triangle T.x T.y T.z ∧ T.y ∈ triangle T.x T.y T.z ∧ T.z ∈ triangle T.x T.y T.z
  refine ⟨⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩,
    ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩,
    ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩⟩

private theorem child_cover (T : NativeTriangle) : (⋃ i : Fin 4, (T.child i).region) = T.region := by
  change (⋃ i : Fin 4, (T.child i).region) = triangle T.x T.y T.z
  rw [midpoint_triangle_cover T.x T.y T.z]
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro ((h | h) | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

theorem descendants_cover (n : ℕ) (T : NativeTriangle) :
    (⋃ S : T.descendants n, S.val.region) = T.region := by
  induction n generalizing T with
  | zero =>
    ext z
    constructor
    · intro h
      obtain ⟨⟨S, hS⟩, hz⟩ := mem_iUnion.mp h
      have h : S = T := mem_singleton_iff.mp hS
      exact h ▸ hz
    · intro h
      exact mem_iUnion.mpr ⟨⟨T, mem_singleton T⟩, h⟩
  | succ n ih =>
    ext z
    constructor
    · intro h
      obtain ⟨⟨S, hS⟩, hz⟩ := mem_iUnion.mp h
      obtain ⟨i, hi⟩ := mem_iUnion.mp hS
      have h' : z ∈ (T.child i).region := by
        rw [← ih (T.child i)]
        exact mem_iUnion.mpr ⟨⟨S, hi⟩, hz⟩
      rw [← child_cover T]
      exact mem_iUnion.mpr ⟨i, h'⟩
    · intro h
      rw [← child_cover T] at h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      rw [← ih (T.child i)] at hi
      obtain ⟨⟨S, hS⟩, hz⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨S, mem_iUnion.mpr ⟨i, hS⟩⟩, hz⟩

theorem descendants_finite (n : ℕ) (T : NativeTriangle) : (T.descendants n).Finite := by
  induction n generalizing T with
  | zero => exact finite_singleton T
  | succ n ih => exact finite_iUnion fun i => ih (T.child i)

theorem descendant_region_subset {n : ℕ} {T S : NativeTriangle} (hS : S ∈ T.descendants n) :
    S.region ⊆ T.region := by
  intro z hz
  rw [← descendants_cover n T]
  exact mem_iUnion.mpr ⟨⟨S, hS⟩, hz⟩

private theorem corner_det_ne (x y z : ℍ) (h : determinant x y z ≠ 0) :
    determinant x (midpoint x y) (midpoint x z) ≠ 0 := by
  obtain ⟨a, ha, _, hxy⟩ := midpoint_affine x y
  obtain ⟨b, hb, _, hxz⟩ := midpoint_affine x z
  have he : determinant x (midpoint x y) (midpoint x z) = a * b * determinant x y z := by
    unfold determinant
    rw [hxy, hxz]
    dsimp
    ring
  rw [he]
  exact mul_ne_zero (mul_pos ha hb).ne' h

private theorem center_det_ne (x y z : ℍ) (h : determinant x y z ≠ 0) :
    determinant (midpoint x y) (midpoint y z) (midpoint x z) ≠ 0 := by
  obtain ⟨a, ha, ha', hxy⟩ := midpoint_affine x y
  obtain ⟨b, hb, hb', hyz⟩ := midpoint_affine y z
  obtain ⟨c, hc, hc', hxz⟩ := midpoint_affine x z
  have he : determinant (midpoint x y) (midpoint y z) (midpoint x z) =
      (c * (1 - a) * (1 - b) + a * b * (1 - c)) * determinant x y z := by
    unfold determinant
    rw [hxy, hyz, hxz]
    dsimp
    ring
  have hcoef : 0 < c * (1 - a) * (1 - b) + a * b * (1 - c) :=
    add_pos (mul_pos (mul_pos hc (sub_pos.mpr ha')) (sub_pos.mpr hb'))
      (mul_pos (mul_pos ha hb) (sub_pos.mpr hc'))
  rw [he]
  exact mul_ne_zero hcoef.ne' h

private theorem child_det_ne (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0) (i : Fin 4) :
    determinant (T.child i).x (T.child i).y (T.child i).z ≠ 0 := by
  have hy : determinant T.y T.z T.x ≠ 0 := by
    rw [determinant_cyclic T.x T.y T.z]
    exact h
  have hz : determinant T.z T.x T.y ≠ 0 := by
    rw [determinant_cyclic T.y T.z T.x]
    exact hy
  fin_cases i
  · exact corner_det_ne T.x T.y T.z h
  · change determinant T.y (midpoint T.y T.z) (midpoint T.x T.y) ≠ 0
    rw [midpoint_comm T.x T.y]
    exact corner_det_ne T.y T.z T.x hy
  · change determinant T.z (midpoint T.x T.z) (midpoint T.y T.z) ≠ 0
    rw [midpoint_comm T.x T.z, midpoint_comm T.y T.z]
    exact corner_det_ne T.z T.x T.y hz
  · exact center_det_ne T.x T.y T.z h

theorem descendant_det_ne {n : ℕ} {T S : NativeTriangle}
    (h : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n) :
    determinant S.x S.y S.z ≠ 0 := by
  induction n generalizing T with
  | zero =>
    have he : S = T := mem_singleton_iff.mp hS
    exact he.symm ▸ h
  | succ n ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    exact ih (child_det_ne T h i) hi

private theorem corner_sides (x y z : ℍ) (d : ℝ) (h : sidesBounded ⟨x, y, z⟩ d) :
    sidesBounded ⟨x, midpoint x y, midpoint x z⟩ (d / 2) := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  refine ⟨?_, (dist_midpoints_le_half x y z).trans (div_le_div_of_nonneg_right h₁ two_pos.le), ?_⟩
  · rw [dist_comm x, dist_midpoint_left]
    exact div_le_div_of_nonneg_right h₀ two_pos.le
  · rw [dist_midpoint_left, dist_comm x z]
    exact div_le_div_of_nonneg_right h₂ two_pos.le

private theorem child_sides (T : NativeTriangle) {d : ℝ} (h : T.sidesBounded d) (i : Fin 4) :
    (T.child i).sidesBounded (d / 2) := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  fin_cases i
  · exact corner_sides T.x T.y T.z d ⟨h₀, h₁, h₂⟩
  · change sidesBounded ⟨T.y, midpoint T.y T.z, midpoint T.x T.y⟩ (d / 2)
    rw [midpoint_comm T.x T.y]
    exact corner_sides T.y T.z T.x d ⟨h₁, h₂, h₀⟩
  · change sidesBounded ⟨T.z, midpoint T.x T.z, midpoint T.y T.z⟩ (d / 2)
    rw [midpoint_comm T.x T.z, midpoint_comm T.y T.z]
    exact corner_sides T.z T.x T.y d ⟨h₂, h₀, h₁⟩
  · change sidesBounded ⟨midpoint T.x T.y, midpoint T.y T.z, midpoint T.x T.z⟩ (d / 2)
    constructor
    · rw [midpoint_comm T.x T.y]
      apply (dist_midpoints_le_half T.y T.x T.z).trans
      rw [dist_comm T.x T.z]
      exact div_le_div_of_nonneg_right h₂ two_pos.le
    · constructor
      · rw [midpoint_comm T.y T.z, midpoint_comm T.x T.z]
        apply (dist_midpoints_le_half T.z T.y T.x).trans
        rw [dist_comm T.y T.x]
        exact div_le_div_of_nonneg_right h₀ two_pos.le
      · apply (dist_midpoints_le_half T.x T.z T.y).trans
        rw [dist_comm T.z T.y]
        exact div_le_div_of_nonneg_right h₁ two_pos.le

theorem descendant_sides {n : ℕ} {T S : NativeTriangle} {d : ℝ}
    (h : T.sidesBounded d) (hS : S ∈ T.descendants n) :
    S.sidesBounded (d * (1 / 2 : ℝ) ^ n) := by
  induction n generalizing T d with
  | zero =>
    have he : S = T := mem_singleton_iff.mp hS
    simpa only [he, pow_zero, mul_one] using h
  | succ n ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    have he : (d / 2) * (1 / 2 : ℝ) ^ n = d * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    rw [← he]
    exact ih (child_sides T h i) hi

end NativeTriangle

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinement
