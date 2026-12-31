/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorHalfRectangle
public import Bolza.HyperbolicPants.BoundaryCycle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorFlatBoundary

open Set Function
open HyperellipticQuotientG9SeparatorHalfRectangle (flatHalf)
open ThinPartFermi (Plane)

private def mark (i : Fin 6) : Plane :=
  ![(3 / 2, 0), (1 / 2, 0), (0, 0), (0, 1), (2, 1), (2, 0)] i

private theorem side_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> decide +kernel

/-- Boundary labels alternate between the three cuffs and the three seams.
The left bank is cuff 1 and the right bank is cuff 2. -/
@[no_expose] def side (i : Fin 6) (t : unitInterval) : Plane :=
  ((1 - t.val) * (mark i).1 + t.val * (mark (i + 1)).1,
    (1 - t.val) * (mark i).2 + t.val * (mark (i + 1)).2)

private theorem side_zero (i : Fin 6) : side i 0 = mark i := by simp [side]
private theorem side_one (i : Fin 6) : side i 1 = mark (i + 1) := by simp [side]

theorem side_values (t : unitInterval) :
    side 0 t = (3 / 2 - t.val, 0) ∧ side 1 t = ((1 - t.val) / 2, 0) ∧
    side 2 t = (0, t.val) ∧ side 3 t = (2 * t.val, 1) ∧
    side 4 t = (2, 1 - t.val) ∧ side 5 t = (2 - t.val / 2, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Prod.ext <;> norm_num [side, mark] <;> linarith

theorem frontier_iff (p : Plane) : p ∈ frontier flatHalf ↔
    (p.1 ∈ Icc (0 : ℝ) 2 ∧ (p.2 = 0 ∨ p.2 = 1)) ∨
    ((p.1 = 0 ∨ p.1 = 2) ∧ p.2 ∈ Icc (0 : ℝ) 1) := by
  rw [flatHalf, frontier_prod_eq,
    frontier_Icc (by norm_num : (0 : ℝ) ≤ 2), frontier_Icc (by norm_num : (0 : ℝ) ≤ 1),
    isClosed_Icc.closure_eq, isClosed_Icc.closure_eq]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]

private theorem side_frontier (i : Fin 6) (t : unitInterval) : side i t ∈ frontier flatHalf := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := side_values t
  rw [frontier_iff]
  rcases side_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0]
    exact Or.inl ⟨⟨by linarith [t.property.2], by linarith [t.property.1]⟩, Or.inl rfl⟩
  · rw [h1]
    exact Or.inl ⟨⟨by linarith [t.property.2], by linarith [t.property.1]⟩, Or.inl rfl⟩
  · rw [h2]
    exact Or.inr ⟨Or.inl rfl, t.property⟩
  · rw [h3]
    exact Or.inl ⟨⟨by linarith [t.property.1], by linarith [t.property.2]⟩, Or.inr rfl⟩
  · rw [h4]
    exact Or.inr ⟨Or.inr rfl, ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
  · rw [h5]
    exact Or.inl ⟨⟨by linarith [t.property.2], by linarith [t.property.1]⟩, Or.inl rfl⟩

private def arc (i : Fin 6) (t : unitInterval) : frontier flatHalf :=
  ⟨side i t, side_frontier i t⟩

private theorem side_cover (p : frontier flatHalf) : ∃ i t, arc i t = p := by
  rcases p with ⟨⟨x, y⟩, hp⟩
  rcases (frontier_iff (x, y)).mp hp with ⟨hx, rfl | rfl⟩ | ⟨rfl | rfl, hy⟩
  · by_cases h : x ≤ 1 / 2
    · let t : unitInterval := ⟨1 - 2 * x, ⟨by linarith, by linarith [hx.1]⟩⟩
      refine ⟨1, t, Subtype.ext ?_⟩
      change side 1 t = (x, 0)
      rw [(side_values t).2.1]
      exact Prod.ext (by dsimp [t]; linarith) rfl
    · by_cases h' : x ≤ 3 / 2
      · let t : unitInterval := ⟨3 / 2 - x, ⟨by linarith, by linarith [le_of_not_ge h]⟩⟩
        refine ⟨0, t, Subtype.ext ?_⟩
        change side 0 t = (x, 0)
        rw [(side_values t).1]
        exact Prod.ext (by dsimp [t]; linarith) rfl
      · let t : unitInterval := ⟨2 * (2 - x), ⟨by linarith [hx.2],
          by linarith [le_of_not_ge h']⟩⟩
        refine ⟨5, t, Subtype.ext ?_⟩
        change side 5 t = (x, 0)
        rw [(side_values t).2.2.2.2.2]
        exact Prod.ext (by dsimp [t]; linarith) rfl
  · let t : unitInterval := ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    refine ⟨3, t, Subtype.ext ?_⟩
    change side 3 t = (x, 1)
    rw [(side_values t).2.2.2.1]
    exact Prod.ext (by dsimp [t]; linarith) rfl
  · let t : unitInterval := ⟨y, hy⟩
    exact ⟨2, t, Subtype.ext (side_values t).2.2.1⟩
  · let t : unitInterval := ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
    refine ⟨4, t, Subtype.ext ?_⟩
    change side 4 t = (2, y)
    rw [(side_values t).2.2.2.2.1]
    exact Prod.ext rfl (by dsimp [t]; linarith)

private theorem side_injective (i : Fin 6) : Injective (arc i) := by
  intro t u h
  have he : side i t = side i u := congrArg Subtype.val h
  have hx : (side i t).1 = _ := congrArg Prod.fst he
  have hy : (side i t).2 = _ := congrArg Prod.snd he
  have ht := side_values t
  have hu := side_values u
  apply Subtype.ext
  rcases side_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2,
      hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2] at hx hy <;>
    linarith only [hx, hy]

private theorem side_cross {i j : Fin 6} {t u : unitInterval} (hij : i ≠ j)
    (h : arc i t = arc j u) : t = 0 ∨ t = 1 := by
  have he : side i t = side j u := congrArg Subtype.val h
  have hx : (side i t).1 = _ := congrArg Prod.fst he
  have hy : (side i t).2 = _ := congrArg Prod.snd he
  have ht := side_values t
  have hu := side_values u
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hu0 := u.property.1
  have hu1 := u.property.2
  rcases side_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases side_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    try exact (hij rfl).elim
  all_goals
    simp only [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2,
      hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2] at hx hy <;>
    first
    | exfalso; linarith only [hx, hy, ht0, ht1, hu0, hu1]
    | left; apply Subtype.ext; change t.val = 0; linarith only [hx, hy, ht0, ht1, hu0, hu1]
    | right; apply Subtype.ext; change t.val = 1; linarith only [hx, hy, ht0, ht1, hu0, hu1]

/-- The straightened half has the six boundary arcs of a hexagon in
their cuff and seam order. -/
@[no_expose] def cycle : HyperbolicPants.BoundaryCycle.Cycle (frontier flatHalf) where
  vertex i := arc i 0
  edge := arc
  start _ := rfl
  finish i := Subtype.ext ((side_one i).trans (side_zero (i + 1)).symm)
  vertex_injective := by
    intro i j h
    have he : side i 0 = side j 0 := congrArg Subtype.val h
    rw [side_zero, side_zero] at he
    rcases side_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases side_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | norm_num [mark, Prod.mk.injEq] at he
  edge_injective := side_injective
  edge_continuous i := by
    apply Continuous.subtype_mk
    unfold side
    fun_prop
  cover := side_cover
  cross := side_cross

theorem cycle_edge_val (i : Fin 6) (t : unitInterval) : (cycle.edge i t).val = side i t := by
  unfold cycle arc
  rfl

end Bolza.HyperellipticQuotientG9SeparatorFlatBoundary
