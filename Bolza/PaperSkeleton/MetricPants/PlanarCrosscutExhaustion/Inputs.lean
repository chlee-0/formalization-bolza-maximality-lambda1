/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs

open Set TauCeti
open Domain

/-- The two closed arcs of a cuff, with both paths directed between the same
two seam feet. -/
structure CuffArcs (C : Set ℂ) (x y : ℂ) where
  arc : Bool → Path x y
  injective : ∀ s, Function.Injective (arc s)
  union_eq : range (arc false) ∪ range (arc true) = C
  inter_eq : range (arc false) ∩ range (arc true) = {x, y}

namespace CuffArcs

variable {C : Set ℂ} {x y : ℂ}

theorem range_subset (c : CuffArcs C x y) (s : Bool) : range (c.arc s) ⊆ C := by
  cases s
  · exact subset_union_left.trans c.union_eq.subset
  · exact subset_union_right.trans c.union_eq.subset

theorem source_mem (c : CuffArcs C x y) : x ∈ C :=
  c.range_subset false (c.arc false).source_mem_range

theorem target_mem (c : CuffArcs C x y) : y ∈ C :=
  c.range_subset false (c.arc false).target_mem_range

theorem isJordanCurve (c : CuffArcs C x y) : IsJordanCurve C :=
  c.union_eq ▸ isJordanCurve_range_union_range_of_inter_eq_pair
    (c.injective false) (c.injective true) c.inter_eq

end CuffArcs

/-- A seam with its non-endpoint values in the specified pant interior. -/
structure Seam (U : Set ℂ) (x y : ℂ) where
  path : Path x y
  injective : Function.Injective path
  proper : range path \ {x, y} ⊆ U

namespace Seam

variable {U : Set ℂ} {x y : ℂ} (S : Seam U x y)

theorem range_cases {z : ℂ} (hz : z ∈ range S.path) : z ∈ U ∨ z = x ∨ z = y := by
  classical
  by_cases he : z ∈ ({x, y} : Set ℂ)
  · exact Or.inr (by simpa only [mem_insert_iff, mem_singleton_iff] using he)
  · exact Or.inl (S.proper ⟨hz, he⟩)

theorem inter_target {F : Set ℂ} (h : Disjoint U F) (hx : x ∉ F) (hy : y ∈ F) :
    range S.path ∩ F = {y} := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    rcases S.range_cases hz.1 with hU | he | he
    · exact (Set.disjoint_left.mp h hU hz.2).elim
    · exact (hx (he ▸ hz.2)).elim
    · exact mem_singleton_iff.mpr he
  · rintro _ rfl
    exact ⟨S.path.target_mem_range, hy⟩

theorem inter_source {F : Set ℂ} (h : Disjoint U F) (hx : x ∈ F) (hy : y ∉ F) :
    range S.path ∩ F = {x} := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    rcases S.range_cases hz.1 with hU | he | he
    · exact (Set.disjoint_left.mp h hU hz.2).elim
    · exact mem_singleton_iff.mpr he
    · exact (hy (he ▸ hz.2)).elim
  · rintro _ rfl
    exact ⟨S.path.source_mem_range, hx⟩

theorem disjoint_range {F : Set ℂ} (h : Disjoint U F) (hx : x ∉ F) (hy : y ∉ F) :
    Disjoint (range S.path) F := by
  refine Set.disjoint_left.mpr fun z hz hF => ?_
  rcases S.range_cases hz with hU | rfl | rfl
  · exact Set.disjoint_left.mp h hU hF
  · exact hx hF
  · exact hy hF

end Seam

/-- The open region inside the outer cuff and outside both closed holes. -/
def pantInterior (C₀ C₁ C₂ : Set ℂ) : Set ℂ :=
  inside C₀ \ (filledHull C₁ ∪ filledHull C₂)

/-- Supplied planar cuff arcs and disjoint proper seams in cyclic order. -/
structure PlanarPantSeams where
  C₀ : Set ℂ
  C₁ : Set ℂ
  C₂ : Set ℂ
  x₀ : ℂ
  y₀ : ℂ
  x₁ : ℂ
  y₁ : ℂ
  x₂ : ℂ
  y₂ : ℂ
  cuff₀ : CuffArcs C₀ x₀ y₀
  cuff₁ : CuffArcs C₁ x₁ y₁
  cuff₂ : CuffArcs C₂ x₂ y₂
  hole₁_subset : filledHull C₁ ⊆ inside C₀
  hole₂_subset : filledHull C₂ ⊆ inside C₀
  holes_disjoint : Disjoint (filledHull C₁) (filledHull C₂)
  seam₀₁ : Seam (pantInterior C₀ C₁ C₂) x₀ x₁
  seam₁₂ : Seam (pantInterior C₀ C₁ C₂) y₁ x₂
  seam₂₀ : Seam (pantInterior C₀ C₁ C₂) y₂ y₀
  seams₀₁₁₂ : Disjoint (range seam₀₁.path) (range seam₁₂.path)
  seams₀₁₂₀ : Disjoint (range seam₀₁.path) (range seam₂₀.path)
  seams₁₂₂₀ : Disjoint (range seam₁₂.path) (range seam₂₀.path)

namespace PlanarPantSeams

variable (P : PlanarPantSeams)

/-- The closed seam traces. -/
def seamTrace : Set ℂ :=
  range P.seam₀₁.path ∪ (range P.seam₁₂.path ∪ range P.seam₂₀.path)

/-- The boundary trace of the walk with one selected arc from each cuff. -/
def walkTrace (s a b : Bool) : Set ℂ :=
  P.seamTrace ∪ (range (P.cuff₀.arc s) ∪ (range (P.cuff₁.arc a) ∪ range (P.cuff₂.arc b)))

theorem cuff₀_disjoint_hole₁ : Disjoint P.C₀ (filledHull P.C₁) :=
  Set.disjoint_left.mpr fun _ hc hh => (P.hole₁_subset hh).2 hc

theorem cuff₀_disjoint_hole₂ : Disjoint P.C₀ (filledHull P.C₂) :=
  Set.disjoint_left.mpr fun _ hc hh => (P.hole₂_subset hh).2 hc

theorem cuffs₀₁ : Disjoint P.C₀ P.C₁ :=
  P.cuff₀_disjoint_hole₁.mono_right subset_filledHull

theorem cuffs₀₂ : Disjoint P.C₀ P.C₂ :=
  P.cuff₀_disjoint_hole₂.mono_right subset_filledHull

theorem cuffs₁₂ : Disjoint P.C₁ P.C₂ :=
  P.holes_disjoint.mono subset_filledHull subset_filledHull

theorem interior_disjoint_cuff₁ : Disjoint (pantInterior P.C₀ P.C₁ P.C₂) P.C₁ :=
  Set.disjoint_left.mpr fun _ hu hc => hu.2 (Or.inl (subset_filledHull hc))

theorem interior_disjoint_cuff₂ : Disjoint (pantInterior P.C₀ P.C₁ P.C₂) P.C₂ :=
  Set.disjoint_left.mpr fun _ hu hc => hu.2 (Or.inr (subset_filledHull hc))

theorem seamTrace_subset {z : ℂ} (hz : z ∈ P.seamTrace) :
    z ∈ pantInterior P.C₀ P.C₁ P.C₂ ∨
      z ∈ ({P.x₀, P.y₀} : Set ℂ) ∨ z ∈ ({P.x₁, P.y₁} : Set ℂ) ∨
        z ∈ ({P.x₂, P.y₂} : Set ℂ) := by
  rcases hz with h | h | h
  · rcases P.seam₀₁.range_cases h with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
  · rcases P.seam₁₂.range_cases h with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rcases P.seam₂₀.range_cases h with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inl (Or.inr rfl))

theorem feet₀_subset : ({P.x₀, P.y₀} : Set ℂ) ⊆ P.C₀ := by
  rintro _ (rfl | rfl)
  · exact P.cuff₀.source_mem
  · exact P.cuff₀.target_mem

theorem feet₁_subset : ({P.x₁, P.y₁} : Set ℂ) ⊆ P.C₁ := by
  rintro _ (rfl | rfl)
  · exact P.cuff₁.source_mem
  · exact P.cuff₁.target_mem

theorem feet₂_subset : ({P.x₂, P.y₂} : Set ℂ) ⊆ P.C₂ := by
  rintro _ (rfl | rfl)
  · exact P.cuff₂.source_mem
  · exact P.cuff₂.target_mem

end PlanarPantSeams

end Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs
