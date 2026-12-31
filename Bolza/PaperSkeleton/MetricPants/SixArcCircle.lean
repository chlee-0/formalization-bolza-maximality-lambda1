/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.BoundaryCycle
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.SixArcCircle

open Set Topology
open HyperbolicPants.BoundaryCycle

local instance sixPositive : Fact (0 < (6 : ℝ)) := ⟨by norm_num⟩

private abbrev Circle6 := AddCircle (6 : ℝ)

private def coordinate (i : Fin 6) (u : unitInterval) : ℝ := (i.val : ℝ) + u.val

private def edge (i : Fin 6) (u : unitInterval) : Circle6 := (coordinate i u : Circle6)

private def vertex (i : Fin 6) : Circle6 := ((i.val : ℝ) : Circle6)

private theorem coord_bounds (i : Fin 6) (u : unitInterval) : coordinate i u ∈ Icc (0 : ℝ) 6 := by
  have hi : (i.val : ℝ) + 1 ≤ 6 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  refine ⟨add_nonneg (Nat.cast_nonneg _) u.property.1, ?_⟩
  change (i.val : ℝ) + u.val ≤ 6
  linarith only [u.property.2, hi]

private theorem eq_of_coe_Ico {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 6) (hy : y ∈ Ico (0 : ℝ) 6)
    (h : (x : Circle6) = (y : Circle6)) : x = y := by
  have he := congrArg (AddCircle.equivIco (6 : ℝ) 0) h
  rw [AddCircle.equivIco_coe_eq (by simpa only [zero_add] using hx),
    AddCircle.equivIco_coe_eq (by simpa only [zero_add] using hy)] at he
  exact congrArg (fun p : Ico (0 : ℝ) (0 + 6) => p.val) he

private theorem eq_of_coe_Icc {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 6) (hy : y ∈ Icc (0 : ℝ) 6)
    (h : (x : Circle6) = (y : Circle6)) :
    x = y ∨ (x = 0 ∧ y = 6) ∨ (x = 6 ∧ y = 0) := by
  rcases hx.2.lt_or_eq with hxl | rfl
  · rcases hy.2.lt_or_eq with hyl | rfl
    · exact Or.inl (eq_of_coe_Ico ⟨hx.1, hxl⟩ ⟨hy.1, hyl⟩ h)
    · rw [AddCircle.coe_period, ← AddCircle.coe_zero] at h
      exact Or.inr (Or.inl ⟨eq_of_coe_Ico ⟨hx.1, hxl⟩ ⟨le_rfl, by norm_num⟩ h, rfl⟩)
  · rcases hy.2.lt_or_eq with hyl | rfl
    · rw [AddCircle.coe_period, ← AddCircle.coe_zero] at h
      exact Or.inr (Or.inr ⟨rfl, eq_of_coe_Ico ⟨hy.1, hyl⟩ ⟨le_rfl, by norm_num⟩ h.symm⟩)
    · exact Or.inl rfl

private theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  have hi : (i.val : ℝ) ∈ Ico (0 : ℝ) 6 := ⟨Nat.cast_nonneg _, by exact_mod_cast i.isLt⟩
  have hj : (j.val : ℝ) ∈ Ico (0 : ℝ) 6 := ⟨Nat.cast_nonneg _, by exact_mod_cast j.isLt⟩
  have he := eq_of_coe_Ico hi hj h
  exact Fin.ext (by exact_mod_cast he)

private theorem edge_injective (i : Fin 6) : Function.Injective (edge i) := by
  intro t u h
  rcases eq_of_coe_Icc (coord_bounds i t) (coord_bounds i u) h with he | hzero | hzero
  · apply Subtype.ext
    exact add_left_cancel he
  · exfalso
    change (i.val : ℝ) + t.val = 0 ∧ (i.val : ℝ) + u.val = 6 at hzero
    linarith only [hzero.1, hzero.2, t.property.1, u.property.2]
  · exfalso
    change (i.val : ℝ) + t.val = 6 ∧ (i.val : ℝ) + u.val = 0 at hzero
    linarith only [hzero.1, hzero.2, t.property.2, u.property.1]

private theorem edge_cross {i j : Fin 6} {t u : unitInterval} (hij : i ≠ j)
    (h : edge i t = edge j u) : t = 0 ∨ t = 1 := by
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  by_cases ht1 : t = 1
  · exact Or.inr ht1
  exfalso
  have h0 : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e => ht0 (Subtype.ext e.symm))
  have h1 : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => ht1 (Subtype.ext e))
  have hc0 : 0 < coordinate i t := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h0
  have hc1 : coordinate i t < 6 := by
    have hi : (i.val : ℝ) + 1 ≤ 6 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    change (i.val : ℝ) + t.val < 6
    linarith only [h1, hi]
  rcases eq_of_coe_Icc (coord_bounds i t) (coord_bounds j u) h with he | he | he
  · change (i.val : ℝ) + t.val = (j.val : ℝ) + u.val at he
    have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    rcases lt_or_gt_of_ne hne with hn | hn
    · have hb : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hn
      linarith only [he, hb, h1, u.property.1]
    · have hb : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hn
      linarith only [he, hb, h0, u.property.2]
  · exact hc0.ne' he.1
  · exact hc1.ne he.1

private theorem coordinate_cover {x : ℝ} (hx : 0 ≤ x) (hy : x < 6) :
    ∃ i : Fin 6, (i.val : ℝ) ≤ x ∧ x ≤ (i.val : ℝ) + 1 := by
  by_cases h1 : x ≤ 1
  · exact ⟨0, by norm_num <;> linarith, by norm_num <;> linarith⟩
  by_cases h2 : x ≤ 2
  · exact ⟨1, by norm_num <;> linarith, by norm_num <;> linarith⟩
  by_cases h3 : x ≤ 3
  · exact ⟨2, by norm_num <;> linarith, by norm_num <;> linarith⟩
  by_cases h4 : x ≤ 4
  · exact ⟨3, by norm_num <;> linarith, by norm_num <;> linarith⟩
  by_cases h5 : x ≤ 5
  · exact ⟨4, by norm_num <;> linarith, by norm_num <;> linarith⟩
  · exact ⟨5, by norm_num <;> linarith, by norm_num <;> linarith⟩

private theorem edge_cover (x : Circle6) : ∃ i u, edge i u = x := by
  let y := AddCircle.equivIco (6 : ℝ) 0 x
  have hyt : (y : ℝ) ∈ Ico (0 : ℝ) 6 := by simpa only [zero_add] using y.property
  obtain ⟨i, hy0, hy1⟩ := coordinate_cover hyt.1 hyt.2
  let u : unitInterval := ⟨y.val - (i.val : ℝ), sub_nonneg.mpr hy0, by linarith⟩
  refine ⟨i, u, ?_⟩
  have he : coordinate i u = y.val := by
    change (i.val : ℝ) + (y.val - (i.val : ℝ)) = y.val
    ring
  rw [edge, he]
  exact AddCircle.coe_equivIco

/-- The six consecutive unit arcs of the circle of period six. -/
@[no_expose]
def sixArcCycle : HyperbolicPants.BoundaryCycle.Cycle (AddCircle (6 : ℝ)) where
  vertex := vertex
  edge := edge
  start i := by simp [edge, coordinate, vertex]
  finish i := by fin_cases i <;> norm_num [edge, coordinate, vertex, AddCircle.coe_period]
  vertex_injective := vertex_injective
  edge_injective := edge_injective
  edge_continuous i := (AddCircle.continuous_mk' (6 : ℝ)).comp (continuous_const.add continuous_subtypeVal)
  cover := edge_cover
  cross := edge_cross

end Bolza.PaperSkeleton.MetricPants.SixArcCircle
