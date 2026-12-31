/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.CuffLength
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.CuffInjectivity
open Set
open HyperbolicPolygons.Hexagon HyperbolicPolygons.Coordinates
open ThinPartNativeHalfspaces (coordinates coordinates_injective)
open HyperbolicPants.Gluing HyperbolicPants.CuffPath HyperbolicPants.CuffLength

private theorem half_injective (H : RightAngledHexagon) (i : Fin 3) :
    Function.Injective (half H i) := by
  intro a b hab
  have hd := half_dist H i a b
  rw [hab, dist_self] at hd
  exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp
    ((mul_eq_zero.mp hd.symm).resolve_left (ne_of_gt (H.length_pos _)))))

private theorem cuff_seam_nonincident (i j : Fin 3) :
    (cuffIndex i ≠ seamIndex j ∧ cuffIndex i ≠ seamIndex j + 1) ∨
      (cuffIndex i + 1 ≠ seamIndex j ∧ cuffIndex i + 1 ≠ seamIndex j + 1) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem cuff_endpoint_strict (H : RightAngledHexagon) (i j : Fin 3) :
    affineScore (H.line (seamIndex j)) (coordinates (H.vertex (cuffIndex i))) < 0 ∨
      affineScore (H.line (seamIndex j)) (coordinates (H.vertex (cuffIndex i + 1))) < 0 := by
  rcases cuff_seam_nonincident i j with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left
    rw [score_eq]
    exact mul_neg_of_neg_of_pos (H.strict_side _ _ h₁ h₂) (by positivity)
  · right
    rw [score_eq]
    exact mul_neg_of_neg_of_pos (H.strict_side _ _ h₁ h₂) (by positivity)

/-- A half-cuff meets the glued seams only at its endpoints. -/
theorem half_mem_seam_iff (H : RightAngledHexagon) (i : Fin 3) (u : unitInterval) :
    half H i u ∈ seamSet H ↔ u = 0 ∨ u = 1 := by
  constructor
  · intro hu
    change (half H i u).val ∈ seams H at hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    let L := H.line (seamIndex j)
    let v := cuffIndex i
    have hleft : affineScore L (coordinates (H.vertex v)) ≤ 0 := by
      rw [score_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (H.vertex_in_halfPlane _ _) (by positivity)
    have hright : affineScore L (coordinates (H.vertex (v + 1))) ≤ 0 := by
      rw [score_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (H.vertex_in_halfPlane _ _) (by positivity)
    have hstrict : affineScore L (coordinates (H.vertex v)) < 0 ∨
        affineScore L (coordinates (H.vertex (v + 1))) < 0 := cuff_endpoint_strict H i j
    obtain ⟨a, ha₀, ha₁, ha⟩ := half_mem_side H i u
    have hz : affineScore L (coordinates (half H i u).val) = 0 := by
      rw [score_eq, show form (coord (half H i u).val) L.outward = 0 from
        H.side_subset_line _ hj, zero_mul]
    change coordinates (half H i u).val =
      (1 - a) • coordinates (H.vertex v) + a • coordinates (H.vertex (v + 1)) at ha
    by_cases h₀ : a = 0
    · left
      apply half_injective H i
      rw [(half H i).source]
      apply Subtype.ext
      change (half H i u).val = H.vertex v
      apply coordinates_injective
      simpa [h₀] using ha
    by_cases h₁ : a = 1
    · right
      apply half_injective H i
      rw [(half H i).target]
      apply Subtype.ext
      change (half H i u).val = H.vertex (v + 1)
      apply coordinates_injective
      simpa [h₁] using ha
    rw [ha, score_affine_two] at hz
    have ha₀' : 0 < a := lt_of_le_of_ne ha₀ (Ne.symm h₀)
    have ha₁' : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne ha₁ h₁)
    rcases hstrict with h | h
    · exact False.elim ((ne_of_lt (add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg ha₁' h) (mul_nonpos_of_nonneg_of_nonpos ha₀ hright))) hz)
    · exact False.elim ((ne_of_lt (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha₁) hleft)
        (mul_neg_of_pos_of_neg ha₀' h))) hz)
  · rintro (rfl | rfl)
    · rw [(half H i).source]
      exact start_mem_seams H i
    · rw [(half H i).target]
      exact finish_mem_seams H i

private theorem cuff_eq_cross (H : RightAngledHexagon) (i : Fin 3) (a b : unitInterval)
    (ha : (a : ℝ) ≤ 1 / 2) (hb : 1 / 2 ≤ (b : ℝ)) (hb' : (b : ℝ) < 1)
    (h : cuff H i a = cuff H i b) : a = b := by
  rw [cuff_apply_left H i a ha, cuff_apply_right H i b hb] at h
  change left H (half H i (leftParameter a ha)) =
    right H (half H i (unitInterval.symm (rightParameter b hb))) at h
  obtain ⟨he, hm⟩ := (left_eq_right_iff H _ _).mp h
  have hp := half_injective H i he
  have hsum := congrArg Subtype.val hp
  change 2 * (a : ℝ) = 1 - (2 * (b : ℝ) - 1) at hsum
  rcases (half_mem_seam_iff H i _).mp hm with h₀ | h₁
  · have ha₀ := congrArg Subtype.val h₀
    change 2 * (a : ℝ) = 0 at ha₀
    exfalso
    linarith
  · have ha₁ := congrArg Subtype.val h₁
    change 2 * (a : ℝ) = 1 at ha₁
    apply Subtype.ext
    linarith

/-- The standard G3b cuff is simple on its half-open parameter interval. -/
theorem cuff_injOn (H : RightAngledHexagon) (i : Fin 3) :
    Set.InjOn (cuff H i) {u : unitInterval | (u : ℝ) < 1} := by
  intro a ha b hb h
  change (a : ℝ) < 1 at ha
  change (b : ℝ) < 1 at hb
  have hscale : 2 * H.length (cuffIndex i) ≠ 0 :=
    mul_ne_zero two_ne_zero (ne_of_gt (H.length_pos _))
  rcases le_or_gt (a : ℝ) (1 / 2) with h₁ | h₁
  · rcases le_or_gt (b : ℝ) (1 / 2) with h₂ | h₂
    · have hd := cuff_dist_left H i h₁ h₂
      rw [h, dist_self] at hd
      exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp
        ((mul_eq_zero.mp hd.symm).resolve_left hscale)))
    · exact cuff_eq_cross H i a b h₁ h₂.le hb h
  · rcases le_or_gt (b : ℝ) (1 / 2) with h₂ | h₂
    · exact (cuff_eq_cross H i b a h₂ h₁.le ha h.symm).symm
    · have hd := cuff_dist_right H i h₁.le h₂.le
      rw [h, dist_self] at hd
      exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp
        ((mul_eq_zero.mp hd.symm).resolve_left hscale)))

end Bolza.ThetaFamily.CuffInjectivity
