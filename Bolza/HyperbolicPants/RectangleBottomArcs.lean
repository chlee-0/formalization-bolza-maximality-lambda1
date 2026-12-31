/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.PlanarPants
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Convex.Segment

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.RectangleBottomArcs
open Set Function HyperbolicPants.PlanarPants
open ThinPartFermi (Plane)

/-- The six marked points are ordered by walking down the bottom edge
from left to right, with label zero at the right end. -/
def node (i : Fin 6) : ℝ :=
  if i.val = 0 then 3 else if i.val = 1 then -3 else if i.val = 2 then -3 / 2 else
  if i.val = 3 then -1 / 2 else if i.val = 4 then 1 / 2 else 3 / 2

theorem node_injective : Injective node := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [node] at h

theorem node_bounds (i : Fin 6) : node i ∈ Icc (-3 : ℝ) 3 := by
  fin_cases i <;> norm_num [node, mem_Icc]

theorem node_lt_next (i : Fin 6) (hi : i ≠ 0) : node i < node (i + 1) := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals norm_num [node, Fin.val_add]

private theorem next_le_node (i j : Fin 6) (hi : i ≠ 0) (hij : i < j) :
    node (i + 1) ≤ node j := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals
    fin_cases j <;>
      first
      | exfalso; revert hij; decide +kernel
      | norm_num [node, Fin.val_add]

/-- Each bottom arc uses the linear parameter between consecutive marks. -/
def bottom (i : Fin 6) (t : unitInterval) : Plane :=
  ((1 - (t : ℝ)) * node i + (t : ℝ) * node (i + 1), 0)

theorem bottom_start (i : Fin 6) : bottom i 0 = (node i, 0) := by simp [bottom]

theorem bottom_finish (i : Fin 6) : bottom i 1 = (node (i + 1), 0) := by simp [bottom]

theorem bottom_continuous (i : Fin 6) : Continuous (bottom i) := by unfold bottom; fun_prop

theorem bottom_injective (i : Fin 6) (hi : i ≠ 0) : Injective (bottom i) := by
  intro t u h
  have he := congrArg (fun p : Plane => p.1) h
  have hnode := node_lt_next i hi
  change (1 - (t : ℝ)) * node i + (t : ℝ) * node (i + 1) =
    (1 - (u : ℝ)) * node i + (u : ℝ) * node (i + 1) at he
  apply Subtype.ext
  by_contra htu
  have hz : ((t : ℝ) - u) * (node (i + 1) - node i) = 0 := by
    linear_combination he
  exact (mul_ne_zero (sub_ne_zero.mpr htu) (sub_ne_zero.mpr hnode.ne')) hz

theorem bottom_range (i : Fin 6) (hi : i ≠ 0) :
    range (bottom i) = Icc (node i) (node (i + 1)) ×ˢ ({0} : Set ℝ) := by
  ext p
  have hs : p.1 ∈ Icc (node i) (node (i + 1)) ↔
      ∃ t : unitInterval, (bottom i t).1 = p.1 := by
    rw [← segment_eq_Icc (node_lt_next i hi).le, segment_eq_image]
    exact ⟨fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩, fun ⟨t, he⟩ => ⟨t.val, t.property, he⟩⟩
  change (∃ t, bottom i t = p) ↔ p.1 ∈ Icc (node i) (node (i + 1)) ∧ p.2 = 0
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨hs.mpr ⟨t, rfl⟩, rfl⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨t, ht⟩ := hs.mp hx
    exact ⟨t, Prod.ext ht hy.symm⟩

theorem bottom_cross {i j : Fin 6} (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) {t u : unitInterval} (h : bottom i t = bottom j u) : t = 0 ∨ t = 1 := by
  have hs₁ : bottom i t ∈ range (bottom i) := mem_range_self t
  have hs₂ : bottom i t ∈ range (bottom j) := h.symm ▸ mem_range_self u
  rw [bottom_range i hi] at hs₁
  rw [bottom_range j hj] at hs₂
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hx : (bottom i t).1 = node (i + 1) :=
      le_antisymm hs₁.1.2 ((next_le_node i j hi hlt).trans hs₂.1.1)
    exact Or.inr (bottom_injective i hi (by rw [bottom_finish]; exact Prod.ext hx rfl))
  · have hx : (bottom i t).1 = node i :=
      le_antisymm (hs₂.1.2.trans (next_le_node j i hj hgt)) hs₁.1.1
    exact Or.inl (bottom_injective i hi (by rw [bottom_start]; exact Prod.ext hx rfl))

theorem bottom_cover (x : ℝ) (hx : x ∈ Icc (-3 : ℝ) 3) :
    ∃ (i : Fin 6), i ≠ 0 ∧ (x, 0) ∈ range (bottom i) := by
  have h₁ : (1 : Fin 6) ≠ 0 := by decide +kernel
  have h₂ : (2 : Fin 6) ≠ 0 := by decide +kernel
  have h₃ : (3 : Fin 6) ≠ 0 := by decide +kernel
  have h₄ : (4 : Fin 6) ≠ 0 := by decide +kernel
  have h₅ : (5 : Fin 6) ≠ 0 := by decide +kernel
  by_cases ha : x ≤ -3 / 2
  · refine ⟨1, h₁, ?_⟩
    rw [bottom_range 1 h₁]
    exact ⟨⟨hx.1, ha⟩, rfl⟩
  by_cases hb : x ≤ -1 / 2
  · refine ⟨2, h₂, ?_⟩
    rw [bottom_range 2 h₂]
    exact ⟨⟨le_of_not_ge ha, hb⟩, rfl⟩
  by_cases hc : x ≤ 1 / 2
  · refine ⟨3, h₃, ?_⟩
    rw [bottom_range 3 h₃]
    exact ⟨⟨le_of_not_ge hb, hc⟩, rfl⟩
  by_cases hd : x ≤ 3 / 2
  · refine ⟨4, h₄, ?_⟩
    rw [bottom_range 4 h₄]
    exact ⟨⟨le_of_not_ge hc, hd⟩, rfl⟩
  · refine ⟨5, h₅, ?_⟩
    rw [bottom_range 5 h₅]
    exact ⟨⟨le_of_not_ge hd, hx.2⟩, rfl⟩

end Bolza.HyperbolicPants.RectangleBottomArcs
