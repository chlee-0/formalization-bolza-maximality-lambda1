/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.CuffCircle
import Bolza.HyperbolicPolygons.FanCoordinates
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.DoubleCuffs
open Set
open HyperbolicPolygons.Hexagon HyperbolicPolygons.FanCoordinates
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle
open ThinPartNativeHalfspaces (coordinates)
open scoped UpperHalfPlane

private theorem cuff_vertices_nonincident {i j : Fin 3} (h : i ≠ j) :
    (cuffIndex i ≠ cuffIndex j ∧ cuffIndex i ≠ cuffIndex j + 1) ∧
    (cuffIndex i + 1 ≠ cuffIndex j ∧ cuffIndex i + 1 ≠ cuffIndex j + 1) := by
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact h rfl) | decide +kernel

private theorem cuff_sides_disjoint (H : RightAngledHexagon) {i j : Fin 3} (h : i ≠ j)
    {p : ℍ} (hi : p ∈ H.side (cuffIndex i)) (hj : p ∈ H.side (cuffIndex j)) : False := by
  obtain ⟨s, hs₀, hs₁, hp⟩ := hi
  have hends := cuff_vertices_nonincident h
  have hl := vertex_score_neg H (cuffIndex j) (cuffIndex i) hends.1.1 hends.1.2
  have hr := vertex_score_neg H (cuffIndex j) (cuffIndex i + 1) hends.2.1 hends.2.2
  have hz := score_eq_zero (H.line (cuffIndex j)) (H.side_subset_line _ hj)
  change coordinates p =
    (1 - s) • coordinates (H.vertex (cuffIndex i)) +
      s • coordinates (H.vertex (cuffIndex i + 1)) at hp
  rw [hp, score_affine_two] at hz
  rcases hs₀.eq_or_lt with he | hs
  · have hs : s = 0 := he.symm
    exact hl.ne (by simpa [hs] using hz)
  · exact (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs₁) hl.le)
      (mul_neg_of_pos_of_neg hs hr)).ne hz

private theorem cuff_eq_piece (H : RightAngledHexagon) (i : Fin 3) (u : unitInterval) :
    ∃ p : Piece H, p.val ∈ H.side (cuffIndex i) ∧
      (cuff H i u = left H p ∨ cuff H i u = right H p) := by
  rcases le_total (u : ℝ) (1 / 2) with hu | hu
  · exact ⟨half H i (leftParameter u hu), half_mem_side H i _, Or.inl (cuff_apply_left H i u hu)⟩
  · exact ⟨half H i (unitInterval.symm (rightParameter u hu)), half_mem_side H i _,
      Or.inr (cuff_apply_right H i u hu)⟩

/-- Sewing the odd sides preserves the separation of the three even sides. -/
theorem cuff_disjoint (H : RightAngledHexagon) :
    Pairwise (fun i j => Disjoint (range (cuff H i)) (range (cuff H j))) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  intro z hz hw
  obtain ⟨u, hu⟩ := hz
  obtain ⟨v, hv⟩ := hw
  obtain ⟨p, hp, he⟩ := cuff_eq_piece H i u
  obtain ⟨q, hq, hf⟩ := cuff_eq_piece H j v
  have huv := hu.trans hv.symm
  have hpq : p = q := by
    rcases he with he | he <;> rcases hf with hf | hf <;> rw [he, hf] at huv
    · exact (left_isometry H).injective huv
    · exact ((left_eq_right_iff H p q).mp huv).1
    · exact ((left_eq_right_iff H q p).mp huv.symm).1.symm
    · exact (right_isometry H).injective huv
  exact cuff_sides_disjoint H hij hp (hpq.symm ▸ hq)

theorem cuffParam_disjoint (H : RightAngledHexagon) :
    Pairwise (fun i j => Disjoint (range (cuffParam H i)) (range (cuffParam H j))) := by
  intro i j hij
  rw [cuffParam_range, cuffParam_range]
  exact cuff_disjoint H hij

end Bolza.ThetaFamily.DoubleCuffs
