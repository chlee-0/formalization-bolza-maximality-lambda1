/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PeakTriple.AnnularCut
public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.HolePair
import Mathlib.Tactic.Tauto

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PeakTriple.AnnularJordan

open Set TauCeti AnnularCut
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs
open Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.HolePair

/-- The closed four-edge walk with its two labelled rim arcs. -/
def walk (P : Cut) (outer inner : Bool) : Set ℂ :=
  (banks P ∪ range (P.innerArcs.arc inner)) ∪ range (P.outerArcs.arc outer)

private theorem banks_range_cases (P : Cut) {z : ℂ} (h : z ∈ banks P) :
    z ∈ inside P.outer \ filledHull P.inner ∨
      z ∈ ({P.x₀, P.y₀} : Set ℂ) ∨ z ∈ ({P.x₁, P.y₁} : Set ℂ) := by
  rcases h with h | h
  · rcases P.first.range_cases h with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases P.second.range_cases h with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl (Or.inr rfl))

private theorem outer_feet (P : Cut) : ({P.x₀, P.y₀} : Set ℂ) ⊆ P.outer := by
  rintro _ (rfl | rfl)
  · exact P.outerArcs.source_mem
  · exact P.outerArcs.target_mem

private theorem inner_feet (P : Cut) : ({P.x₁, P.y₁} : Set ℂ) ⊆ P.inner := by
  rintro _ (rfl | rfl)
  · exact P.innerArcs.source_mem
  · exact P.innerArcs.target_mem

theorem walk_inter_outer (P : Cut) (s t : Bool) :
    walk P s t ∩ P.outer = range (P.outerArcs.arc s) := by
  apply Subset.antisymm
  · intro z hz
    rcases hz.1 with (hb | hi) | ho
    · rcases banks_range_cases P hb with hA | hf | hf
      · exact (hA.1.2 hz.2).elim
      · rcases hf with rfl | rfl
        · exact (P.outerArcs.arc s).source_mem_range
        · exact (P.outerArcs.arc s).target_mem_range
      · exact (Set.disjoint_left.mp (rims_disjoint P) hz.2 (inner_feet P hf)).elim
    · exact (Set.disjoint_left.mp (rims_disjoint P) hz.2 (P.innerArcs.range_subset t hi)).elim
    · exact ho
  · exact fun _ h => ⟨Or.inr h, P.outerArcs.range_subset s h⟩

theorem walk_inter_inner (P : Cut) (s t : Bool) :
    walk P s t ∩ P.inner = range (P.innerArcs.arc t) := by
  apply Subset.antisymm
  · intro z hz
    rcases hz.1 with (hb | hi) | ho
    · rcases banks_range_cases P hb with hA | hf | hf
      · exact (hA.2 (subset_filledHull hz.2)).elim
      · exact (Set.disjoint_left.mp (rims_disjoint P) (outer_feet P hf) hz.2).elim
      · rcases hf with rfl | rfl
        · exact (P.innerArcs.arc t).source_mem_range
        · exact (P.innerArcs.arc t).target_mem_range
    · exact hi
    · exact (Set.disjoint_left.mp (rims_disjoint P) (P.outerArcs.range_subset s ho) hz.2).elim
  · exact fun _ h => ⟨Or.inl (Or.inr h), P.innerArcs.range_subset t h⟩

private theorem inside_inner_disjoint_banks (P : Cut) : Disjoint (inside P.inner) (banks P) := by
  refine Set.disjoint_left.mpr fun z h hz => ?_
  rcases banks_range_cases P hz with hA | ho | hi
  · exact hA.2 h.1
  · exact (P.nested h.1).2 (outer_feet P ho)
  · exact h.2 (inner_feet P hi)

private theorem replace_inner (P : Cut) (s : Bool) :
    (walk P s false \ (range (P.innerArcs.arc false) \ {P.x₁, P.y₁})) ∪
      range (P.innerArcs.arc true) = walk P s true := by
  ext z
  have ho (h : z ∈ range (P.outerArcs.arc s)) : z ∉ range (P.innerArcs.arc false) :=
    fun h' => Set.disjoint_left.mp (rims_disjoint P) (P.outerArcs.range_subset s h)
      (P.innerArcs.range_subset false h')
  have hb (h : z ∈ banks P) (h' : z ∈ range (P.innerArcs.arc false)) :
      z ∈ ({P.x₁, P.y₁} : Set ℂ) := by
    have hi := P.innerArcs.range_subset false h'
    rcases banks_range_cases P h with hA | ho' | hi'
    · exact (hA.2 (subset_filledHull hi)).elim
    · exact (Set.disjoint_left.mp (rims_disjoint P) (outer_feet P ho') hi).elim
    · exact hi'
  have hf : z ∈ ({P.x₁, P.y₁} : Set ℂ) → z ∈ range (P.innerArcs.arc true) := by
    rintro (rfl | rfl)
    · exact (P.innerArcs.arc true).source_mem_range
    · exact (P.innerArcs.arc true).target_mem_range
  simp only [walk, mem_union, mem_sdiff]
  tauto

private theorem new_arc_disjoint (P : Cut) (s : Bool) :
    Disjoint (range (P.innerArcs.arc true) \ {P.x₁, P.y₁}) (walk P s false) := by
  refine Set.disjoint_left.mpr fun z hz h => ?_
  have hi := P.innerArcs.range_subset true hz.1
  rcases h with (h | h) | h
  · rcases banks_range_cases P h with hA | ho | h
    · exact hA.2 (subset_filledHull hi)
    · exact Set.disjoint_left.mp (rims_disjoint P) (outer_feet P ho) hi
    · exact hz.2 h
  · exact hz.2 (P.innerArcs.inter_eq ▸ ⟨h, hz.1⟩)
  · exact Set.disjoint_left.mp (rims_disjoint P) (P.outerArcs.range_subset s h) hi

/-- Excising the inner disk replaces precisely one of the walks' inner
arcs. The resulting open chambers exhaust the cut annulus. -/
theorem split_annulus (P : Cut) :
    ∃ i : Bool,
      let J₀ := walk P false (!i)
      let J₁ := walk P true i
      IsJordanCurve J₀ ∧ IsJordanCurve J₁ ∧ Disjoint (inside J₀) (inside J₁) ∧
        inside J₀ ∪ inside J₁ = (inside P.outer \ filledHull P.inner) \ banks P := by
  let J (s : Bool) := walk P s false
  have hj : (∀ s, IsJordanCurve (J s)) ∧ Disjoint (inside (J false)) (inside (J true)) ∧
      inside (J false) ∪ inside (J true) = inside P.outer \ range (traverse P) := by
    simpa only [traverse_range, walk, J] using split_outer P
  have hloc : inside P.inner ⊆ inside (J false) ∪ inside (J true) := by
    rw [hj.2.2, traverse_range]
    intro z hz
    refine ⟨P.nested hz.1, ?_⟩
    rintro (hb | hi)
    · exact Set.disjoint_left.mp (inside_inner_disjoint_banks P) hz hb
    · exact hz.2 (P.innerArcs.range_subset false hi)
  have hi : range (P.innerArcs.arc true) ∪ range (P.innerArcs.arc false) = P.inner :=
    (union_comm _ _).trans P.innerArcs.union_eq
  obtain ⟨i, hJ, hd, hcover⟩ := excise_from_pair J (P.innerArcs.arc false) (P.innerArcs.arc true)
    hj.1 hj.2.1 P.innerArcs.isJordanCurve hi hloc (P.innerArcs.injective false)
    (P.innerArcs.injective true) (fun _ _ h => Or.inl (Or.inr h)) (new_arc_disjoint P)
  have hreplace (s : Bool) : replace J (P.innerArcs.arc false) (P.innerArcs.arc true) i s =
      walk P s (if s = i then true else false) := by
    by_cases h : s = i
    · simpa only [replace, J, if_pos h] using replace_inner P s
    · simp only [replace, J, if_neg h]
  simp only [hreplace] at hJ hd hcover
  have hset : (inside P.outer \ range (traverse P)) \ filledHull P.inner =
      (inside P.outer \ filledHull P.inner) \ banks P := by
    rw [traverse_range]
    ext z
    have hs : z ∈ range (P.innerArcs.arc false) → z ∈ filledHull P.inner :=
      fun hz => subset_filledHull (P.innerArcs.range_subset false hz)
    simp only [mem_sdiff, mem_union]
    tauto
  rw [hj.2.2, hset] at hcover
  refine ⟨i, ?_⟩
  cases i
  · exact ⟨hJ false, hJ true, hd, hcover⟩
  · exact ⟨hJ false, hJ true, hd, hcover⟩

end Bolza.PeakTriple.AnnularJordan
