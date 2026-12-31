/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.BoundaryCycle
public import Bolza.HyperbolicPants.PlanarHalfDisk
public import Bolza.HyperbolicPants.RectangleBottomArcs
public import Bolza.HyperbolicPants.RectangleOuterArc
public import Bolza.HyperbolicPants.Gluing
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPants.RectangleBoundary
open Set Function HyperbolicPants.Gluing
open HyperbolicPants.PlanarHalfDisk HyperbolicPants.PlanarPants
open HyperbolicPants.RectangleBottomArcs HyperbolicPants.RectangleOuterArc
open ThinPartFermi (Plane)

private theorem frontier_iff (p : Plane) :
    p ∈ frontier rectangle ↔
      (p.1 ∈ Icc (-3 : ℝ) 3 ∧ (p.2 = 0 ∨ p.2 = 3)) ∨
      ((p.1 = -3 ∨ p.1 = 3) ∧ p.2 ∈ Icc (0 : ℝ) 3) := by
  rw [rectangle, frontier_prod_eq, frontier_Icc (by norm_num : (-3 : ℝ) ≤ 3),
    frontier_Icc (by norm_num : (0 : ℝ) ≤ 3), isClosed_Icc.closure_eq,
    isClosed_Icc.closure_eq]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]

private def trace (i : Fin 6) : unitInterval → Plane :=
  if i = 0 then outer else bottom i

private theorem trace_frontier (i : Fin 6) (t : unitInterval) :
    trace i t ∈ frontier rectangle := by
  rw [frontier_iff]
  by_cases hi : i = 0
  · rw [trace, if_pos hi]
    rcases (outer_range (outer t)).mp (mem_range_self t) with h | h
    · exact Or.inr h
    · exact Or.inl ⟨h.1, Or.inr h.2⟩
  · rw [trace, if_neg hi]
    have h : bottom i t ∈ range (bottom i) := mem_range_self t
    rw [bottom_range i hi] at h
    exact Or.inl ⟨⟨(node_bounds i).1.trans h.1.1,
      h.1.2.trans (node_bounds (i + 1)).2⟩, Or.inl h.2⟩

private def arc (i : Fin 6) (t : unitInterval) : frontier rectangle :=
  ⟨trace i t, trace_frontier i t⟩

private def vertex (i : Fin 6) : frontier rectangle := arc i 0

private theorem trace_start (i : Fin 6) : trace i 0 = (node i, 0) := by
  by_cases hi : i = 0
  · subst i
    change trace 0 0 = (3, 0)
    exact outer_start
  · rw [trace, if_neg hi, bottom_start]

private theorem trace_finish (i : Fin 6) : trace i 1 = (node (i + 1), 0) := by
  by_cases hi : i = 0
  · subst i
    change trace 0 1 = (-3, 0)
    exact outer_finish
  · rw [trace, if_neg hi, bottom_finish]

private theorem trace_injective (i : Fin 6) : Injective (trace i) := by
  by_cases hi : i = 0
  · simpa only [trace, if_pos hi] using outer_injective
  · simpa only [trace, if_neg hi] using bottom_injective i hi

private theorem trace_continuous (i : Fin 6) : Continuous (trace i) := by
  by_cases hi : i = 0
  · simpa only [trace, if_pos hi] using outer_continuous
  · simpa only [trace, if_neg hi] using bottom_continuous i

private theorem trace_cover (p : frontier rectangle) : ∃ i t, arc i t = p := by
  have h := (frontier_iff p.val).mp p.property
  rcases h with ⟨hx, hy | hy⟩ | hs
  · obtain ⟨i, hi, t, ht⟩ := bottom_cover p.val.1 hx
    exact ⟨i, t, Subtype.ext (by
      change trace i t = p.val
      rw [trace, if_neg hi, ht]
      exact Prod.ext rfl hy.symm)⟩
  · obtain ⟨t, ht⟩ := (outer_range p.val).mpr (Or.inr ⟨hx, hy⟩)
    exact ⟨0, t, Subtype.ext (by
      change trace 0 t = p.val
      exact ht)⟩
  · obtain ⟨t, ht⟩ := (outer_range p.val).mpr (Or.inl hs)
    exact ⟨0, t, Subtype.ext (by
      change trace 0 t = p.val
      exact ht)⟩

private theorem bottom_outer_cross {i : Fin 6} (hi : i ≠ 0) {t u : unitInterval}
    (h : bottom i t = outer u) : t = 0 ∨ t = 1 := by
  have hu : (outer u).2 = 0 := (congrArg (fun p : Plane => p.2) h).symm
  have ht : bottom i t ∈ range (bottom i) := mem_range_self t
  rw [bottom_range i hi] at ht
  rcases outer_on_axis hu with rfl | rfl
  · rw [outer_start] at h
    have hx : (bottom i t).1 = 3 := congrArg (fun p : Plane => p.1) h
    have hn : node (i + 1) = 3 := le_antisymm (node_bounds (i + 1)).2 (hx.symm.trans_le ht.1.2)
    exact Or.inr (bottom_injective i hi (by rw [bottom_finish, hn]; exact h))
  · rw [outer_finish] at h
    have hx : (bottom i t).1 = -3 := congrArg (fun p : Plane => p.1) h
    have hn : node i = -3 := le_antisymm (ht.1.1.trans_eq hx) (node_bounds i).1
    exact Or.inl (bottom_injective i hi (by rw [bottom_start, hn]; exact h))

private theorem trace_cross {i j : Fin 6} {t u : unitInterval} (hij : i ≠ j)
    (h : arc i t = arc j u) : t = 0 ∨ t = 1 := by
  have he : trace i t = trace j u := congrArg (fun p : frontier rectangle => p.val) h
  by_cases hi : i = 0
  · subst i
    simp only [trace, if_pos (rfl : (0 : Fin 6) = 0), if_neg (Ne.symm hij)] at he
    exact outer_on_axis (congrArg (fun p : Plane => p.2) he)
  · by_cases hj : j = 0
    · subst j
      simp only [trace, if_neg hi, if_pos (rfl : (0 : Fin 6) = 0)] at he
      exact bottom_outer_cross hi he
    · simp only [trace, if_neg hi, if_neg hj] at he
      exact bottom_cross hi hj hij he

/-- The three bottom seams alternate with the two bottom gaps and the outer arc. -/
@[no_expose] def cycle : BoundaryCycle.Cycle (frontier rectangle) where
  vertex := vertex
  edge := arc
  start := fun _ => rfl
  finish := fun i => Subtype.ext ((trace_finish i).trans (trace_start (i + 1)).symm)
  vertex_injective := by
    intro i j h
    have he : trace i 0 = trace j 0 := congrArg (fun p : frontier rectangle => p.val) h
    simp only [trace_start] at he
    exact node_injective (congrArg (fun p : Plane => p.1) he)
  edge_injective := by
    intro i t u h
    have he := congrArg (fun p : frontier rectangle => p.val) h
    exact trace_injective i he
  edge_continuous := fun i => (trace_continuous i).subtype_mk _
  cover := trace_cover
  cross := trace_cross

private theorem seamIndex_ne_zero (i : Fin 3) : seamIndex i ≠ 0 := by
  fin_cases i <;> decide +kernel

private theorem seam_interval (i : Fin 3) :
    Icc (node (seamIndex i)) (node (seamIndex i + 1)) ×ˢ ({0} : Set ℝ) = axisSeam i := by
  fin_cases i <;> rfl

theorem mem_cycle_edge (i : Fin 3) (p : frontier rectangle) :
    p.val ∈ axisSeam i ↔ ∃ t : unitInterval, cycle.edge (seamIndex i) t = p := by
  rw [← seam_interval, ← bottom_range _ (seamIndex_ne_zero i)]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, Subtype.ext ?_⟩
    change trace (seamIndex i) t = p.val
    simpa only [trace, if_neg (seamIndex_ne_zero i)] using ht
  · rintro ⟨t, ht⟩
    have he : trace (seamIndex i) t = p.val :=
      congrArg (fun p : frontier rectangle => p.val) ht
    exact ⟨t, by simpa only [trace, if_neg (seamIndex_ne_zero i)] using he⟩

theorem axisSeam_subset_frontier (i : Fin 3) : axisSeam i ⊆ frontier rectangle := by
  intro p hp
  rw [← seam_interval, ← bottom_range _ (seamIndex_ne_zero i)] at hp
  obtain ⟨t, rfl⟩ := hp
  simpa only [trace, if_neg (seamIndex_ne_zero i)] using trace_frontier (seamIndex i) t

end Bolza.HyperbolicPants.RectangleBoundary
