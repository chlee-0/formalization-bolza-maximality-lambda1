/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleInterior
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary

open Set Topology
open CutMeshTriangleCoordinates CutMeshTriangleInterior
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure ThinPartTriangleSquare
open scoped UpperHalfPlane

/-- The relative interior of an upstairs geodesic segment. -/
def openSpoke (p q : ℍ) : Set ℍ :=
  coordinates ⁻¹' openSegment ℝ (coordinates p) (coordinates q)

theorem spoke_symm (p q : ℍ) : spoke p q = spoke q p := by
  ext u
  simp only [spoke_mem_iff]
  rw [segment_symm ℝ (coordinates p) (coordinates q)]

theorem openSpoke_eq_sdiff {p q : ℍ} (hpq : p ≠ q) :
    openSpoke p q = spoke p q \ {p, q} := by
  ext u
  constructor
  · intro hu
    have ho : coordinates u ∈ openSegment ℝ (coordinates p) (coordinates q) := hu
    refine ⟨(spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ ho), ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · exact coordinates_injective.ne hpq (left_mem_openSegment_iff.mp ho)
    · exact coordinates_injective.ne hpq (right_mem_openSegment_iff.mp ho)
  · rintro ⟨hu, hnot⟩
    have hup : u ≠ p := fun h => hnot (mem_insert_iff.mpr (Or.inl h))
    have huq : u ≠ q := fun h => hnot (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h)))
    exact mem_openSegment_of_ne_left_right (coordinates_injective.ne hup.symm)
      (coordinates_injective.ne huq.symm) ((spoke_mem_iff _ _ _).mp hu)

theorem leftSpoke_subset_triangle (z p q : ℍ) : spoke z p ⊆ triangle z p q :=
  fun u hu => (triangle_nested z p q u).mp
    ⟨p, (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _), hu⟩

theorem rightSpoke_subset_triangle (z p q : ℍ) : spoke z q ⊆ triangle z p q :=
  fun u hu => (triangle_nested z p q u).mp
    ⟨q, (spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _), hu⟩

theorem baseSpoke_subset_triangle (z p q : ℍ) : spoke p q ⊆ triangle z p q :=
  fun u hu => (triangle_nested z p q u).mp
    ⟨u, hu, (spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)⟩

private theorem mem_boundary_spokes {z p q u : ℍ} (hd : determinant z p q ≠ 0)
    (hu : u ∈ triangle z p q) (hi : u ∉ interior (triangle z p q)) :
    u ∈ spoke z p ∨ u ∈ spoke p q ∨ u ∈ spoke z q := by
  let t := faceWeights z p q (coordinates u)
  have ht : 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ t.1 + t.2 ≤ 1 := by
    rw [triangle_eq_preimage_weights z p q hd] at hu
    exact hu
  have hc : coordinates u = faceAffine z p q t :=
    (faceAffine_weights z p q hd (coordinates u)).symm
  by_cases h₂ : t.2 = 0
  · left
    refine ⟨t.1, ht.1, ?_, ?_⟩
    · simpa only [h₂, add_zero] using ht.2.2
    · simpa only [faceAffine, h₂, sub_zero, zero_smul, add_zero] using hc
  by_cases h₁ : t.1 = 0
  · right
    right
    refine ⟨t.2, ht.2.1, ?_, ?_⟩
    · simpa only [h₁, zero_add] using ht.2.2
    · simpa only [faceAffine, h₁, sub_zero, zero_smul, add_zero] using hc
  have hsum : t.1 + t.2 = 1 := by
    apply le_antisymm ht.2.2
    by_contra! hlt
    exact hi ((mem_triangle_interior_iff_weights z p q hd u).mpr
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h₁), lt_of_le_of_ne ht.2.1 (Ne.symm h₂), hlt⟩)
  have hz : 1 - t.1 - t.2 = 0 := by linarith only [hsum]
  have hp : t.1 = 1 - t.2 := by linarith only [hsum]
  right
  left
  refine ⟨t.2, ht.2.1, by linarith only [hsum, ht.1], ?_⟩
  dsimp only [faceAffine] at hc
  rw [hz, zero_smul, zero_add, hp] at hc
  exact hc

/-- The boundary of a nondegenerate native triangle consists of its
three actual closed segments. -/
theorem triangle_sdiff_interior_eq_spokes (z p q : ℍ) (hd : determinant z p q ≠ 0) :
    triangle z p q \ interior (triangle z p q) = spoke z p ∪ (spoke p q ∪ spoke z q) := by
  ext u
  constructor
  · rintro ⟨hu, hi⟩
    exact mem_boundary_spokes hd hu hi
  · rintro (h | h | h)
    · exact ⟨leftSpoke_subset_triangle z p q h, spoke_left_not_mem_triangleInterior hd h⟩
    · exact ⟨baseSpoke_subset_triangle z p q h, spoke_base_not_mem_triangleInterior hd h⟩
    · exact ⟨rightSpoke_subset_triangle z p q h, spoke_right_not_mem_triangleInterior hd h⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
