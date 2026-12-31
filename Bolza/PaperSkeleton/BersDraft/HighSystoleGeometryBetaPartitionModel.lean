/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaRectangularCut
public import Bolza.TorusTwoHoledCutModelBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionModel

open Set Metric
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary (interior_iff)
open HighSystoleGeometryBetaRectangularCut

def partitionCenter (side : Bool) : ℝ := if side then 1 else -1

def partitionBox (side : Bool) : Set Plane := closedBall (partitionCenter side, 0) 2

def inside (side : Bool) : Set Plane := interior fourHoledRegion ∩ interior (partitionBox side)

def outside (side : Bool) : Set Plane := interior fourHoledRegion \ partitionBox side

private def holeCenter : Fin 3 → ℝ := ![-2, 0, 2]

private def holes : Set Plane :=
  ⋃ i : Fin 3, Icc (holeCenter i - 1 / 2) (holeCenter i + 1 / 2) ×ˢ
    Icc (-(1 / 2 : ℝ)) (1 / 2)

theorem closed_square_eq (c r : ℝ) :
    closedBall ((c, 0) : Plane) r = Icc (c-r) (c+r) ×ˢ Icc (-r) r := by
  ext p
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff]
  simp only [Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
  change |p.1 - c| ≤ r ∧ |p.2 - 0| ≤ r ↔
    (c-r ≤ p.1 ∧ p.1 ≤ c+r) ∧ (-r ≤ p.2 ∧ p.2 ≤ r)
  rw [sub_zero, abs_le, abs_le]
  constructor
  · intro h
    exact ⟨⟨by linarith only [h.1.1], by linarith only [h.1.2]⟩, h.2⟩
  · intro h
    exact ⟨⟨by linarith only [h.1.1], by linarith only [h.1.2]⟩, h.2⟩

theorem open_square_eq (c r : ℝ) :
    ball ((c, 0) : Plane) r = Ioo (c-r) (c+r) ×ˢ Ioo (-r) r := by
  ext p
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
  simp only [Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
  change |p.1 - c| < r ∧ |p.2 - 0| < r ↔
    (c-r < p.1 ∧ p.1 < c+r) ∧ (-r < p.2 ∧ p.2 < r)
  rw [sub_zero, abs_lt, abs_lt]
  constructor
  · intro h
    exact ⟨⟨by linarith only [h.1.1], by linarith only [h.1.2]⟩, h.2⟩
  · intro h
    exact ⟨⟨by linarith only [h.1.1], by linarith only [h.1.2]⟩, h.2⟩

theorem open_square_zero_eq (r : ℝ) :
    ball (0 : Plane) r = Ioo (-r) r ×ˢ Ioo (-r) r := by
  change ball ((0, 0) : Plane) r = _
  simpa only [zero_sub, zero_add] using open_square_eq 0 r

private theorem square_away (p : Plane) (c r : ℝ) :
    r < ‖p - (c, 0)‖ ↔ p ∉ Icc (c-r) (c+r) ×ˢ Icc (-r) r := by
  rw [← closed_square_eq, Metric.mem_closedBall, dist_eq_norm, not_le]

private theorem model_eq : interior fourHoledRegion =
    (Ioo (-4 : ℝ) 4 ×ˢ Ioo (-4 : ℝ) 4) \ holes := by
  ext p
  rw [interior_iff p]
  have hout : ‖p‖ < 4 ↔ p ∈ Ioo (-4 : ℝ) 4 ×ˢ Ioo (-4 : ℝ) 4 := by
    rw [← open_square_zero_eq 4, Metric.mem_ball, dist_zero_right]
  rw [hout, square_away p (-2) (1/2), square_away p 2 (1/2)]
  have hm : (1 / 2 : ℝ) < ‖p‖ ↔ p ∉ Icc (0-1/2 : ℝ) (0+1/2) ×ˢ Icc (-(1/2 : ℝ)) (1/2) := by
    simpa only [show ((0 : ℝ), (0 : ℝ)) = (0 : Plane) from rfl, sub_zero]
      using square_away p 0 (1/2)
  rw [hm]
  constructor
  · rintro ⟨hp, h₀, h₁, h₂⟩
    refine ⟨hp, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    fin_cases i
    · exact h₀ hi
    · exact h₁ hi
    · exact h₂ hi
  · rintro ⟨hp, hh⟩
    exact ⟨hp, fun h => hh (mem_iUnion.mpr ⟨0, h⟩),
      fun h => hh (mem_iUnion.mpr ⟨1, h⟩), fun h => hh (mem_iUnion.mpr ⟨2, h⟩)⟩

theorem partition_open_eq (s : Bool) :
    interior (partitionBox s) =
      Ioo (partitionCenter s-2) (partitionCenter s+2) ×ˢ Ioo (-2 : ℝ) 2 := by
  rw [partitionBox, interior_closedBall (partitionCenter s, 0) (by norm_num : (2 : ℝ) ≠ 0),
    open_square_eq]

/-- The open region enclosed by the partition contains the two selected
holes in its boundary and is connected. -/
theorem inside_connected (s : Bool) : IsConnected (inside s) := by
  let c := partitionCenter s
  have hs : (Ioo (c-2) (c+2) ×ˢ Ioo (-2 : ℝ) 2) ⊆ Ioo (-4 : ℝ) 4 ×ˢ Ioo (-4 : ℝ) 4 := by
    rintro p hp
    have hc : c = -1 ∨ c = 1 := by cases s <;> simp [c, partitionCenter]
    rcases hc with hc | hc <;> rw [hc] at hp <;>
      exact ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩,
        ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩⟩
  have he : inside s = rowDomain (c-2) (c+2) 2
      (fun i : Fin 3 => holeCenter i - 1/2) (fun i => holeCenter i + 1/2) (fun _ => 1/2) := by
    rw [inside, model_eq, partition_open_eq]
    ext p
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs h.1, h.2⟩, h.1⟩⟩
  rw [he]
  apply (rowDomain_pathConnected _ _ _ _ _ _ (x₀ := c) (top := 1) ?_ ?_ ?_ ?_ ?_).isConnected
  · exact ⟨by linarith, by linarith⟩
  · intro i
    fin_cases i <;> cases s <;>
      norm_num [c, partitionCenter, holeCenter, mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_succ]
  all_goals norm_num

/-- The open region on the outside of the partition is connected. -/
theorem outside_connected (s : Bool) : IsConnected (outside s) := by
  let c := partitionCenter s
  let a : Fin 3 ⊕ Unit → ℝ := Sum.elim (fun i => holeCenter i - 1/2) (fun _ => c-2)
  let b : Fin 3 ⊕ Unit → ℝ := Sum.elim (fun i => holeCenter i + 1/2) (fun _ => c+2)
  let h : Fin 3 ⊕ Unit → ℝ := Sum.elim (fun _ => 1/2) (fun _ => 2)
  have heb : (⋃ i, Icc (a i) (b i) ×ˢ Icc (-h i) (h i)) =
      holes ∪ partitionBox s := by
    rw [partitionBox, closed_square_eq]
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      cases i with
      | inl i => exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
      | inr i => exact Or.inr hi
    · rintro (hp | hp)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
      · exact mem_iUnion.mpr ⟨Sum.inr (), hp⟩
  have he : outside s = rowDomain (-4) 4 4 a b h := by
    rw [outside, model_eq, rowDomain, heb, sdiff_sdiff]
  rw [he]
  apply (rowDomain_pathConnected _ _ _ _ _ _ (x₀ := -(7/2 : ℝ)) (top := 3) ?_ ?_ ?_ ?_ ?_).isConnected
  · norm_num
  · rintro (i | i)
    · fin_cases i <;> norm_num [a, b, holeCenter, mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_succ]
    · cases s <;> norm_num [a, b, c, partitionCenter, mem_Icc]
  · norm_num
  · norm_num
  · rintro (i | i) <;> norm_num [h]

theorem covers_except_rim (s : Bool) :
    inside s ∪ outside s = interior fourHoledRegion \ frontier (partitionBox s) := by
  have hc : IsClosed (partitionBox s) := isClosed_closedBall
  rw [hc.frontier_eq]
  ext p
  change (p ∈ interior fourHoledRegion ∧ p ∈ interior (partitionBox s)) ∨
      (p ∈ interior fourHoledRegion ∧ p ∉ partitionBox s) ↔ _
  simp only [mem_sdiff]
  constructor
  · rintro (⟨hp, hi⟩ | ⟨hp, hn⟩)
    · exact ⟨hp, fun h => h.2 hi⟩
    · exact ⟨hp, fun h => hn h.1⟩
  · rintro ⟨hp, h⟩
    by_cases hn : p ∈ partitionBox s
    · exact Or.inl ⟨hp, Classical.byContradiction fun hi => h ⟨hn, hi⟩⟩
    · exact Or.inr ⟨hp, hn⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaPartitionModel
