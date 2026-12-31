/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.ActualCollars
import Mathlib.Data.Fintype.Card

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideClosureLabels

open Set Topology Model Theta MetricPants.ActualCollars

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {A : Collars D} {b : Bool}

/-- A cuff on the frontier is approached through an inward half of its open collar. -/
theorem adjacent_label_surjective
    (hfrontier : frontier (D.side b) = ⋃ i, range (D.curves i).path) :
    Function.Surjective (fun c : Adjacent A b => c.val.1) := by
  intro i
  let x := (D.curves i).path 0
  have hx : x ∈ range (D.curves i).path := mem_range_self _
  have ht : x ∈ tubeImage A A.width i := by
    rw [tubeImage_split A A.positive]
    exact Or.inl (Or.inl hx)
  have hc : x ∈ closure (D.side b) :=
    frontier_subset_closure (hfrontier.symm ▸ mem_iUnion.mpr ⟨i, hx⟩)
  obtain ⟨y, hyt, hys⟩ := mem_closure_iff_nhds.mp hc _
    ((tubeImage_open A _ i).mem_nhds ht)
  rw [tubeImage_split A A.positive] at hyt
  rcases hyt with (hy | hy) | hy
  · have hu : y ∈ D.side false ∪ D.side true := by
      cases b
      · exact Or.inl hys
      · exact Or.inr hys
    rw [D.complement] at hu
    exact (hu (mem_iUnion.mpr ⟨i, hy⟩)).elim
  · exact ⟨⟨(i, false), adjacent_of_half_meets A b le_rfl hys hy⟩, rfl⟩
  · exact ⟨⟨(i, true), adjacent_of_half_meets A b le_rfl hys hy⟩, rfl⟩

/-- The three signed boundaries of a side with full frontier have distinct ambient labels. -/
theorem adjacent_label_injective (q : Fin 3 ≃ Adjacent A b)
    (hfrontier : frontier (D.side b) = ⋃ i, range (D.curves i).path) :
    Function.Injective (fun c : Adjacent A b => c.val.1) := by
  have hi : Function.Injective (fun i : Fin 3 => (q i).val.1) :=
    Finite.injective_iff_surjective.mpr ((adjacent_label_surjective (A := A) hfrontier).comp
      q.surjective)
  intro c c' h
  obtain ⟨i, rfl⟩ := q.surjective c
  obtain ⟨j, rfl⟩ := q.surjective c'
  exact congrArg q (hi h)

end Bolza.PaperSkeleton.MetricPants.ActualSideClosureLabels
