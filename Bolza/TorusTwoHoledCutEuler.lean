/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutPieces
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutEuler

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutTopologyCoreEuler (eulerCount)
open TorusTwoHoledGeomMinimum TorusTwoHoledCutPieces
open scoped BigOperators

/-- If there are two components, their Euler counts are both −1.
Four banks and the genus formula then give a component with one bank. -/
theorem one_or_single_bank {n : ℕ} (χ : Fin n → ℤ) (g b : Fin n → ℕ)
    (hχ : (∑ k, χ k) = -2) (hb : (∑ k, b k) = 4)
    (he : ∀ k, χ k = 2 - 2 * (g k : ℤ) - (b k : ℤ))
    (hneg : ∀ k, χ k < 0) (hpos : ∀ k, 0 < b k) :
    n = 1 ∨ ∃ k, b k = 1 := by
  have hle : (∑ k, χ k) ≤ ∑ _ : Fin n, (-1 : ℤ) :=
    Finset.sum_le_sum fun k _ => by
      have hk := hneg k
      omega
  have hnle : (-2 : ℤ) ≤ -(n : ℤ) := by
    simpa only [hχ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_neg, mul_one] using hle
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    simp at hb
  by_cases hn1 : n = 1
  · exact Or.inl hn1
  · have hn2 : n = 2 := by omega
    subst n
    rw [Fin.sum_univ_two] at hχ hb
    have he₀ := he 0
    have he₁ := he 1
    have hn₀ := hneg 0
    have hn₁ := hneg 1
    have hp₀ := hpos 0
    have hp₁ := hpos 1
    have h : b 0 = 1 ∨ b 1 = 1 := by omega
    exact Or.inr (h.elim (fun h₀ => ⟨0, h₀⟩) (fun h₁ => ⟨1, h₁⟩))

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

private theorem side_in_complement (D : EulerPieces c₀ α) (k : Fin D.count) :
    D.side k ⊆ (range c₀.path ∪ range α.path)ᶜ := by
  intro x hx
  rw [← D.cover]
  exact mem_iUnion.mpr ⟨k, hx⟩

private theorem frontier_of_single_bank (D : EulerPieces c₀ α) (k : Fin D.count)
    (hb : boundaryCount D.incident k = 1) :
    ∃ i, frontier (D.side k) = trace c₀ α i := by
  change Nat.card {q : Fin 2 × Bool // D.incident q = k} = 1 at hb
  obtain ⟨q, hq⟩ := Nat.card_eq_one_iff_exists.mp hb
  refine ⟨q.val.1, ?_⟩
  rw [D.sideFrontier]
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := mem_iUnion.mp hx
    simpa only [hq r] using hr
  · intro hx
    exact mem_iUnion.mpr ⟨q, hx⟩

/-- A component whose only frontier is one cuff is clopen relative to
that cuff's complement. The other cuff gives a point outside it. -/
private theorem cuff_separates_of_frontier (D : EulerPieces c₀ α) (k : Fin D.count)
    (hd : α ∈ alphaFamily c₀) (i : Fin 2)
    (hf : frontier (D.side k) = trace c₀ α i) :
    ¬ IsPreconnected (trace c₀ α i)ᶜ := by
  have hs := side_in_complement D k
  have hdis : Disjoint (range α.path) (range c₀.path) := hd
  have hsub : D.side k ⊆ (trace c₀ α i)ᶜ := by
    intro x hx
    fin_cases i
    · exact fun h => hs hx (Or.inl h)
    · exact fun h => hs hx (Or.inr h)
  have hout : ((trace c₀ α i)ᶜ \ D.side k).Nonempty := by
    fin_cases i
    · exact ⟨α.path 0, (fun h => Set.disjoint_left.mp hdis (mem_range_self 0) h),
        (fun h => hs h (Or.inr (mem_range_self 0)))⟩
    · exact ⟨c₀.path 0, (fun h => Set.disjoint_left.mp hdis h (mem_range_self 0)),
        (fun h => hs h (Or.inl (mem_range_self 0)))⟩
  intro hc
  obtain ⟨x, hx⟩ := (D.sideConnected k).nonempty
  have hclosed : closure (D.side k) ∩ (trace c₀ α i)ᶜ ⊆ D.side k := by
    intro y hy
    by_contra hn
    have hmem : y ∈ frontier (D.side k) := by
      rw [(D.sideOpen k).frontier_eq]
      exact ⟨hy.1, hn⟩
    exact hy.2 (hf ▸ hmem)
  have hall := hc.subset_of_closure_inter_subset (D.sideOpen k) ⟨x, hsub hx, hx⟩ hclosed
  obtain ⟨y, hy⟩ := hout
  exact hy.2 (hall hy.1)

theorem count_eq_one (D : EulerPieces c₀ α)
    (h₀ : IsPreconnected (range c₀.path)ᶜ) (hα : IsPreconnected (range α.path)ᶜ)
    (hd : α ∈ alphaFamily c₀) : D.count = 1 := by
  rcases one_or_single_bank (fun k => eulerCount (D.cw k)) D.genus (boundaryCount D.incident)
    D.eulerSum (boundaryCount_sum D.incident) D.eulerFormula D.eulerNegative D.boundaryPositive
    with h | ⟨k, hk⟩
  · exact h
  · obtain ⟨i, hi⟩ := frontier_of_single_bank D k hk
    have hn := cuff_separates_of_frontier D k hd i hi
    exfalso
    fin_cases i
    · exact hn h₀
    · exact hn hα

theorem side_eq_complement (D : EulerPieces c₀ α) (h : D.count = 1) (k : Fin D.count) :
    D.side k = (range c₀.path ∪ range α.path)ᶜ := by
  refine Subset.antisymm (side_in_complement D k) ?_
  intro x hx
  rw [← D.cover] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have hEq : j = k := Fin.ext (by
    have hjLt := j.isLt
    have hkLt := k.isLt
    omega)
  exact hEq ▸ hj

theorem doubleCutConnected_of_upstream (hPieces : TwoCutEulerData) :
    DoubleCutConnected := by
  intro S c₀ α h₀ hα hd
  obtain ⟨D⟩ := hPieces S c₀ α hd
  have h := count_eq_one D h₀ hα hd
  let k : Fin D.count := ⟨0, by omega⟩
  rw [← side_eq_complement D h k]
  exact (D.sideConnected k).isPreconnected

end Bolza.TorusTwoHoledCutEuler
