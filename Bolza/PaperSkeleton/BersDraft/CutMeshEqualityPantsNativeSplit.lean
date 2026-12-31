/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeMidpoint
import Bolza.ThinPartJunctionCorners
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSplit

open Set
open ThinPartFermi (Plane)
open ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles
open ThinPartTriangleAngles (triangle_swap)
open ThinPartJunctionCorners (triangle_cyclic)
open HyperellipticMidpoint CutMeshEqualityPantsNativeMidpoint
open scoped UpperHalfPlane

private theorem segment_split {p q m : Plane} (hm : m ∈ segment ℝ p q) :
    segment ℝ p q = segment ℝ p m ∪ segment ℝ m q := by
  apply le_antisymm
  · intro y hy
    rw [← insert_endpoints_openSegment] at hy
    rcases (mem_insert_iff.mp hy) with rfl | hy
    · exact Or.inl (left_mem_segment ℝ _ _)
    rcases (mem_insert_iff.mp hy) with rfl | hy
    · exact Or.inr (right_mem_segment ℝ _ _)
    have hmr : m ∈ range (AffineMap.lineMap p q : ℝ → Plane) := by
      rw [segment_eq_image_lineMap] at hm
      obtain ⟨t, _, ht⟩ := hm
      exact ⟨t, ht⟩
    rcases mem_insert_iff.mp (openSegment_subset_union p q hmr hy) with rfl | h
    · exact Or.inl (right_mem_segment ℝ _ _)
    · exact h.elim (fun h => Or.inl (openSegment_subset_segment ℝ _ _ h))
        (fun h => Or.inr (openSegment_subset_segment ℝ _ _ h))
  · exact union_subset
      ((convex_segment (𝕜 := ℝ) p q).segment_subset (left_mem_segment ℝ _ _) hm)
      ((convex_segment (𝕜 := ℝ) p q).segment_subset hm (right_mem_segment ℝ _ _))

theorem spoke_split {p q m : ℍ} (hm : m ∈ spoke p q) :
    spoke p q = spoke p m ∪ spoke m q := by
  ext y
  simp only [mem_union, spoke_mem_iff]
  rw [segment_split ((spoke_mem_iff _ _ _).mp hm)] <;> rfl

/-- A point of the opposite side divides the actual closed triangle. -/
theorem triangle_split {x p q m : ℍ} (hm : m ∈ spoke p q) :
    triangle x p q = triangle x p m ∪ triangle x m q := by
  ext y
  simp only [mem_union, ← triangle_nested]
  rw [spoke_split hm]
  constructor
  · rintro ⟨w, (hw | hw), hy⟩
    · exact Or.inl ⟨w, hw, hy⟩
    · exact Or.inr ⟨w, hw, hy⟩
  · rintro (⟨w, hw, hy⟩ | ⟨w, hw, hy⟩)
    · exact ⟨w, Or.inl hw, hy⟩
    · exact ⟨w, Or.inr hw, hy⟩

private theorem triangle_first_swap (x p q : ℍ) : triangle x p q = triangle p x q :=
  (triangle_cyclic x p q).trans (triangle_swap p q x)

private theorem wedge_decomposition {x p q m : ℍ} (hm : m ∈ spoke p q) :
    triangle x p q = triangle m x p ∪ triangle m x q := by
  rw [triangle_split hm, triangle_cyclic m x p, triangle_cyclic m x q, triangle_swap x m q]

/-- If the two diagonals meet, either choice of diagonal covers the same
closed quadrilateral. The argument uses its four triangles at the contact. -/
private theorem flip_diagonal {x p y q m : ℍ}
    (hm₁ : m ∈ spoke x y) (hm₂ : m ∈ spoke p q) :
    triangle x p y ∪ triangle x y q = triangle x p q ∪ triangle y p q := by
  have h₁ := (triangle_first_swap x p y).trans (wedge_decomposition hm₁)
  have h₂ := (triangle_cyclic q x y).symm.trans (wedge_decomposition hm₁)
  rw [h₁, h₂, wedge_decomposition (x := x) hm₂, wedge_decomposition (x := y) hm₂]
  rw [triangle_swap m p x, triangle_swap m p y, triangle_swap m q x, triangle_swap m q y]
  simp only [union_assoc, union_left_comm, union_comm]

private theorem midpoint_diagonal_contact (x y z : ℍ) :
    ∃ m : ℍ, m ∈ spoke x (midpoint y z) ∧
      m ∈ spoke (midpoint x y) (midpoint x z) := by
  obtain ⟨a, ha, ha', hxy⟩ := midpoint_affine x y
  obtain ⟨b, hb, hb', hyz⟩ := midpoint_affine y z
  obtain ⟨c, hc, hc', hxz⟩ := midpoint_affine x z
  let D := c * (1 - b) + a * b
  have hD : 0 < D := add_pos (mul_pos hc (sub_pos.mpr hb')) (mul_pos ha hb)
  have hD₁ : a * c ≤ D := by
    have he : D - a * c = c * (1 - a) * (1 - b) + a * b * (1 - c) := by dsimp [D]; ring
    have hp : 0 ≤ D - a * c := by
      rw [he]
      exact add_nonneg (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr ha'.le)) (sub_nonneg.mpr hb'.le))
        (mul_nonneg (mul_nonneg ha.le hb.le) (sub_nonneg.mpr hc'.le))
    linarith only [hp]
  have hD₂ : a * b ≤ D := by dsimp [D]; linarith only [mul_nonneg hc.le (sub_nonneg.mpr hb'.le)]
  have h₀ : 0 ≤ a * c / D := div_nonneg (mul_nonneg ha.le hc.le) hD.le
  have h₁ : a * c / D ≤ 1 := (div_le_one hD).mpr hD₁
  let m := interpolate x (midpoint y z) (a * c / D) h₀ h₁
  have hm := coordinates_interpolate x (midpoint y z) (a * c / D) h₀ h₁
  refine ⟨m, ⟨a * c / D, h₀, h₁, hm⟩,
    ⟨a * b / D, div_nonneg (mul_nonneg ha.le hb.le) hD.le, (div_le_one hD).mpr hD₂, ?_⟩⟩
  change coordinates (interpolate x (midpoint y z) (a * c / D) h₀ h₁) = _
  rw [hm, hxy, hyz, hxz]
  apply Prod.ext <;> dsimp <;> field_simp [hD.ne'] <;> dsimp [D] <;> ring

/-- The three native midpoints give four closed child triangles covering
the literal parent face. -/
theorem midpoint_triangle_cover (x y z : ℍ) :
    triangle x y z =
      (triangle x (midpoint x y) (midpoint x z) ∪ triangle y (midpoint y z) (midpoint x y)) ∪
        (triangle z (midpoint x z) (midpoint y z) ∪
          triangle (midpoint x y) (midpoint y z) (midpoint x z)) := by
  let a := midpoint x y
  let b := midpoint y z
  let c := midpoint x z
  have h₁ : triangle x y b = triangle x a b ∪ triangle y b a := by
    rw [← triangle_cyclic b x y, triangle_split (midpoint_mem_spoke x y),
      triangle_cyclic b x a, triangle_cyclic y b a]
  have h₂ : triangle x b z = triangle z c b ∪ triangle x b c := by
    have hc : c ∈ spoke z x := by
      change midpoint x z ∈ spoke z x
      rw [midpoint_comm x z]
      exact midpoint_mem_spoke z x
    rw [triangle_cyclic x b z, triangle_split hc, triangle_cyclic b z c, triangle_cyclic x b c]
  obtain ⟨m, hmb, hmac⟩ := midpoint_diagonal_contact x y z
  have hflip : triangle x a b ∪ triangle x b c = triangle x a c ∪ triangle b a c :=
    flip_diagonal hmb hmac
  change triangle x y z =
    (triangle x a c ∪ triangle y b a) ∪ (triangle z c b ∪ triangle a b c)
  calc
    _ = triangle x y b ∪ triangle x b z := triangle_split (midpoint_mem_spoke y z)
    _ = (triangle x a b ∪ triangle x b c) ∪ (triangle y b a ∪ triangle z c b) := by
      rw [h₁, h₂]
      simp only [union_assoc, union_left_comm, union_comm]
    _ = _ := by
      rw [hflip, triangle_first_swap b a c]
      simp only [union_assoc, union_left_comm, union_comm]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSplit
