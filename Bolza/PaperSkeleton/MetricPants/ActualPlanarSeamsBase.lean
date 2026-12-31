/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsBase

open Set
open MetricPants.PlanarCrosscutExhaustion.Inputs

theorem parameter_cases (u : unitInterval) : u = 0 ∨ u = 1 ∨ u ∈ Ioo 0 1 := by
  rcases u.property.1.eq_or_lt with h | h
  · exact Or.inl (Subtype.ext h.symm)
  · rcases u.property.2.lt_or_eq with h' | h'
    · exact Or.inr (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inl (Subtype.ext h'))

theorem iUnion_three (V : Fin 3 → Set ℂ) : (⋃ i, V i) = V 0 ∪ (V 1 ∪ V 2) := by
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

def reverseCuff {C : Set ℂ} {x y : ℂ} (c : CuffArcs C x y) : CuffArcs C y x where
  arc bit := (c.arc bit).symm
  injective bit := (c.injective bit).comp unitInterval.symmHomeomorph.injective
  union_eq := by simp only [Path.symm_range, c.union_eq]
  inter_eq := by rw [Path.symm_range, Path.symm_range, c.inter_eq, pair_comm]

def reverseSeam {U : Set ℂ} {x y : ℂ} (s : Seam U x y) : Seam U y x where
  path := s.path.symm
  injective := s.injective.comp unitInterval.symmHomeomorph.injective
  proper := by
    rw [Path.symm_range, pair_comm y x]
    exact s.proper

def castCuff {C C' : Set ℂ} {x y : ℂ} (h : C = C') (c : CuffArcs C x y) :
    CuffArcs C' x y := h ▸ c

theorem range_castCuff {C C' : Set ℂ} {x y : ℂ} (h : C = C') (c : CuffArcs C x y)
    (bit : Bool) : range ((castCuff h c).arc bit) = range (c.arc bit) := by
  subst C'
  rfl

def castSeam {U : Set ℂ} {x y x' y' : ℂ} (hx : x' = x) (hy : y' = y) (s : Seam U x y) :
    Seam U x' y' := by
  subst x'
  subst y'
  exact s

theorem range_castSeam {U : Set ℂ} {x y x' y' : ℂ} (hx : x' = x) (hy : y' = y)
    (s : Seam U x y) : range (castSeam hx hy s).path = range s.path := by
  subst x'
  subst y'
  rfl

/-- Cuffs directed from their preceding seam to their succeeding seam. -/
structure Cycle (C : Fin 3 → Set ℂ) (U : Set ℂ) where
  entry : Fin 3 → ℂ
  exit : Fin 3 → ℂ
  cuff : ∀ i, CuffArcs (C i) (entry i) (exit i)
  seam : ∀ i, Seam U (exit i) (entry (i + 1))
  feet_ne : ∀ i, entry i ≠ exit i
  disjoint : Pairwise (fun i j => Disjoint (range (seam i).path) (range (seam j).path))

/-- The labelled curves, marked feet, and individual edge traces in the actual chart. -/
structure Realizes (P : PlanarPantSeams) (C : Fin 3 → Set ℂ) (U : Set ℂ)
    (feet : Fin 3 → Set ℂ) (arcs : Fin 3 → Bool → Set ℂ) (seams : Fin 3 → Set ℂ) : Prop where
  curves : P.C₀ = C 0 ∧ P.C₁ = C 1 ∧ P.C₂ = C 2
  endpoints : ({P.x₀, P.y₀} : Set ℂ) = feet 0 ∧
    ({P.x₁, P.y₁} : Set ℂ) = feet 1 ∧ ({P.x₂, P.y₂} : Set ℂ) = feet 2
  distinct : P.x₀ ≠ P.y₀ ∧ P.x₁ ≠ P.y₁ ∧ P.x₂ ≠ P.y₂
  cuff_ranges : ∀ bit, range (P.cuff₀.arc bit) = arcs 0 bit ∧
    range (P.cuff₁.arc bit) = arcs 1 bit ∧ range (P.cuff₂.arc bit) = arcs 2 bit
  seam_ranges : ∃ σ : Equiv.Perm (Fin 3),
    range P.seam₀₁.path = seams (σ 0) ∧
    range P.seam₁₂.path = seams (σ 1) ∧ range P.seam₂₀.path = seams (σ 2)
  seam_trace : P.seamTrace = ⋃ i, seams i
  interior_eq : pantInterior P.C₀ P.C₁ P.C₂ = U

theorem Realizes.walk_eq {P : PlanarPantSeams} {C : Fin 3 → Set ℂ} {U : Set ℂ}
    {feet : Fin 3 → Set ℂ} {arcs : Fin 3 → Bool → Set ℂ} {seams : Fin 3 → Set ℂ}
    (h : Realizes P C U feet arcs seams) (s a b : Bool) :
    P.walkTrace s a b = (⋃ i, seams i) ∪ (arcs 0 s ∪ (arcs 1 a ∪ arcs 2 b)) := by
  rw [PlanarPantSeams.walkTrace, h.seam_trace, (h.cuff_ranges s).1,
    (h.cuff_ranges a).2.1, (h.cuff_ranges b).2.2]

end Bolza.PaperSkeleton.MetricPants.ActualPlanarSeamsBase
