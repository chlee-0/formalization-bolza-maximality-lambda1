/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYLegendreDyadicRows

/-! Reflect checked nonnegative dyadic rows and identify reflection in the
ordered enumeration of the actual Gauss–Legendre rule. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYLegendreLiteralSymmetry

open Set
open KYLegendreDyadicRows (Row radius rootDen)
open KYLegendreOrderedRule (exists_ordered_rule)
open ThinPartVertexLegendreRoots (nodes nodes_injective nodes_root ordinary_rule)
open ThinPartVertexLegendreQuadrature (weight reflection)

def mirror (row : Row) : Row := { row with c := -row.c }

def actualReflection (n : ℕ) : Equiv.Perm (Fin n) :=
  reflection n (nodes n) (nodes_injective n) (nodes_root n)

def lower (row : Row) : ℝ := (row.center : ℝ) - (radius : ℝ)
def upper (row : Row) : ℝ := (row.center : ℝ) + (radius : ℝ)

def Fits (n : ℕ) (row : Row) (j : Fin n) : Prop :=
  nodes n j ∈ Ioo (lower row) (upper row) ∧
    weight n (nodes n) j ∈ Icc (row.weightLo : ℝ) (row.weightHi : ℝ)

/-- An assignment of the actual rule to the source rows that commutes with reflection. -/
def Ordered (n : ℕ) (rows : Fin n → Row) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, Fits n (rows i) (σ i)) ∧ (∀ i, σ i.rev = actualReflection n (σ i))

private theorem center_mirror (row : Row) : ((mirror row).center : ℝ) = - (row.center : ℝ) := by
  simp only [mirror, KYLegendreDyadicRows.Row.center, Rat.cast_div, Rat.cast_intCast, Rat.cast_neg,
    Int.cast_neg, neg_div]

/-- Reflection preserves the actual integral weight and negates the node. -/
theorem fits_mirror (n : ℕ) (hn : 0 < n) (row : Row) (j : Fin n) (hj : Fits n row j) :
    Fits n (mirror row) (actualReflection n j) := by
  have hRule := ordinary_rule n hn
  have hx : nodes n (actualReflection n j) = -nodes n j := hRule.2.2.1 j
  have hw : weight n (nodes n) (actualReflection n j) = weight n (nodes n) j :=
    hRule.2.2.2.1 j
  obtain ⟨hj, hjw⟩ := hj
  unfold Fits
  rw [hx, hw]
  refine ⟨?_, hjw⟩
  simp only [lower, upper, center_mirror, mem_Ioo] at hj ⊢
  exact ⟨by linarith [hj.2], by linarith [hj.1]⟩

private theorem separated {n : ℕ} (rows : Fin n → Row)
    (hsep : ∀ i j : Fin n, i < j → (rows i).c + 1 ≤ (rows j).c - 1)
    (i j : Fin n) (hij : i < j) : upper (rows i) ≤ lower (rows j) := by
  have h : ((rows i).c : ℝ) + 1 ≤ ((rows j).c : ℝ) - 1 := by exact_mod_cast hsep i j hij
  have hD : (0 : ℝ) ≤ (rootDen : ℝ) := by norm_num [rootDen]
  simpa only [upper, lower, KYLegendreDyadicRows.Row.center, radius, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_one, add_div, sub_div] using div_le_div_of_nonneg_right h hD

private theorem unique_row {n : ℕ} (rows : Fin n → Row)
    (hsep : ∀ i j : Fin n, i < j → upper (rows i) ≤ lower (rows j)) {i j : Fin n} {x : ℝ}
    (hi : x ∈ Ioo (lower (rows i)) (upper (rows i)))
    (hj : x ∈ Ioo (lower (rows j)) (upper (rows j))) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (not_lt_of_ge ((hsep i j hij).trans hj.1.le)) hi.2
  · exact (not_lt_of_ge ((hsep j i hji).trans hi.1.le)) hj.2

private theorem all_rows (n : ℕ) (hn : 0 < n) (rows : Fin n → Row)
    (hsym : ∀ i, rows i.rev = mirror (rows i))
    (hhalf : ∀ i, i.rev ≤ i → ∃ j, Fits n (rows i) j) :
    ∀ i, ∃ j, Fits n (rows i) j := by
  intro i
  by_cases hi : i.rev ≤ i
  · exact hhalf i hi
  · have hj : i.rev.rev ≤ i.rev := by
      rw [Fin.rev_rev]
      exact (lt_of_not_ge hi).le
    obtain ⟨j, hj⟩ := hhalf i.rev hj
    refine ⟨actualReflection n j, ?_⟩
    have hrow := hsym i.rev
    rw [Fin.rev_rev] at hrow
    rw [hrow]
    exact fits_mirror n hn (rows i.rev) j hj

/-- Check only the nonnegative half. The full assignment uses the existing
ordered rule, and reversed indices are reflected actual rule indices. -/
theorem ordered_of_half (n : ℕ) (hn : 0 < n) (rows : Fin n → Row)
    (hsym : ∀ i, rows i.rev = mirror (rows i))
    (hsep : ∀ i j : Fin n, i < j → (rows i).c + 1 ≤ (rows j).c - 1)
    (hhalf : ∀ i, i.rev ≤ i → ∃ j, Fits n (rows i) j) :
    ∃ σ : Equiv.Perm (Fin n), Ordered n rows σ := by
  have hRsep := separated rows hsep
  obtain ⟨σ, hσ⟩ := exists_ordered_rule
    (fun i => lower (rows i)) (fun i => upper (rows i))
    (fun i => ((rows i).weightLo : ℝ)) (fun i => ((rows i).weightHi : ℝ))
    hRsep (all_rows n hn rows hsym hhalf)
  refine ⟨σ, hσ, ?_⟩
  intro i
  let j := σ.symm (actualReflection n (σ i))
  have hj : σ j = actualReflection n (σ i) := σ.apply_symm_apply _
  have hfit : Fits n (rows i.rev) (σ j) := by
    rw [hsym i, hj]
    exact fits_mirror n hn (rows i) (σ i) (hσ i)
  have hji : j = i.rev := unique_row rows hRsep (hσ j).1 hfit.1
  rw [← hji, hj]

/-- In the ordered rule, reverse indices have opposite nodes and equal weights. -/
theorem ordered_node_weight_symmetry {n : ℕ} (hn : 0 < n) {rows : Fin n → Row}
    {σ : Equiv.Perm (Fin n)} (h : Ordered n rows σ) (i : Fin n) :
    nodes n (σ i.rev) = -nodes n (σ i) ∧
      weight n (nodes n) (σ i.rev) = weight n (nodes n) (σ i) := by
  rw [h.2 i]
  have hRule := ordinary_rule n hn
  exact ⟨hRule.2.2.1 (σ i), hRule.2.2.2.1 (σ i)⟩

end Bolza.KYBall.KYLegendreLiteralSymmetry
