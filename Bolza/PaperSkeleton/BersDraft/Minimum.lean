/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ClosedGeodesicsLengths
import Bolza.PaperSkeleton.Theta
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
G2b → G5. Minimize the length of a longest cuff, ranging over all realized
pants decompositions. This reduces attainment to the existing G2b minimum
theorem for an arbitrary nonempty set of actual simple closed geodesics.
No enumeration of parametrizations or of triples is needed.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.Minimum
open Bolza.PaperSkeleton Bolza.PaperSkeleton.Model Bolza.PaperSkeleton.Theta
open Bolza.PaperSkeleton.Geodesics

def HasPants (X : GenusTwo) : Prop := ∃ l : Lengths, Nonempty (PantsDecomposition X l)

def cost (l : Lengths) : ℝ := Finset.univ.sup' Finset.univ_nonempty l.val

def costs (X : GenusTwo) : Set ℝ :=
  {r | ∃ l : Lengths, Nonempty (PantsDecomposition X l) ∧ cost l = r}

def b (X : GenusTwo) : ℝ := sInf (costs X)

def longest (X : GenusTwo) : Set (SimpleGeodesic X.val) :=
  {c | ∃ (l : Lengths) (P : PantsDecomposition X l) (i : Fin 3),
    P.curves i = c ∧ cost l = c.length}

theorem realized_cost {X : GenusTwo} {l : Lengths} (P : PantsDecomposition X l) :
    ∃ c ∈ longest X, cost l = c.length := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty l.val
  have he : cost l = (P.curves i).length := hi.trans (P.lengths i).symm
  exact ⟨P.curves i, ⟨l, P, i, rfl, he⟩, he⟩

theorem b_spec (X : GenusTwo) (hp : HasPants X) :
    (∃ l : Lengths, Nonempty (PantsDecomposition X l) ∧ cost l = b X) ∧
    ∀ l : Lengths, Nonempty (PantsDecomposition X l) → b X ≤ cost l := by
  obtain ⟨l₀, ⟨P₀⟩⟩ := hp
  obtain ⟨c₀, hc₀, _⟩ := realized_cost P₀
  obtain ⟨c, hc, hmin⟩ :=
    ClosedGeodesicsLengths.exists_min_length_simpleGeodesic X.val (longest X) ⟨c₀, hc₀⟩
  obtain ⟨l, P, _, _, he⟩ := hc
  have hleast : IsLeast (costs X) c.length := by
    refine ⟨⟨l, ⟨P⟩, he⟩, ?_⟩
    rintro r ⟨l', ⟨P'⟩, rfl⟩
    obtain ⟨d, hd, hd'⟩ := realized_cost P'
    exact (hmin d hd).trans_eq hd'.symm
  have hb : b X = c.length := hleast.csInf_eq
  exact ⟨⟨l, ⟨P⟩, he.trans hb.symm⟩,
    fun m hm => hb.trans_le (hleast.2 ⟨m, hm, rfl⟩)⟩

/-- For the surface-specific auxiliary system, identify by trace at this
stage. In a marked family one must later pass to unoriented classes. -/
def auxiliary {X : GenusTwo} (ξ : SimpleGeodesic X.val) : Set (SimpleGeodesic X.val) :=
  {c | Set.range c.path = Set.range ξ.path ∨ (Set.range c.path ∩ Set.range ξ.path).ncard = 2}

def auxSys {X : GenusTwo} (ξ : SimpleGeodesic X.val) : ℝ :=
  sInf ((fun c : SimpleGeodesic X.val => c.length) '' auxiliary (X := X) ξ)

theorem auxiliary_minimum (X : GenusTwo) (ξ : SimpleGeodesic X.val) :
    ∃ c ∈ auxiliary (X := X) ξ, c.length = auxSys (X := X) ξ ∧
      ∀ q ∈ auxiliary (X := X) ξ, c.length ≤ q.length := by
  obtain ⟨c, hc, hm⟩ := ClosedGeodesicsLengths.exists_min_length_simpleGeodesic
    X.val (auxiliary (X := X) ξ) ⟨ξ, Or.inl rfl⟩
  have hl : IsLeast ((fun d : SimpleGeodesic X.val => d.length) ''
      auxiliary (X := X) ξ) c.length := by
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro r ⟨q, hq, rfl⟩
    exact hm q hq
  exact ⟨c, hc, hl.csInf_eq.symm, hm⟩

end Bolza.PaperSkeleton.BersDraft.Minimum
