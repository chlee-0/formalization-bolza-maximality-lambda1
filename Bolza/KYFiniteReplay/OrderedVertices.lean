/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.OrderedVertices

open Basic (LengthCell)
open PaperSkeleton.Theta (Triple)
open scoped BigOperators

private def weight (t : Triple) (s : Equiv.Perm (Fin 3)) (j : Fin 4) : ℝ :=
  match j.val with
  | 0 => 1 - t (s 0)
  | 1 => t (s 0) - t (s 1)
  | 2 => t (s 1) - t (s 2)
  | _ => t (s 2)

private def mask (s : Equiv.Perm (Fin 3)) (j : Fin 4) (i : Fin 3) : ℝ :=
  if (s.symm i).val < j.val then 1 else 0

private theorem weight_sum (t : Triple) (s : Equiv.Perm (Fin 3)) :
    ∑ j, weight t s j = 1 := by
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, weight] <;> ring

private theorem mask_sum (t : Triple) (s : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (∑ j, weight t s j * mask s j i) = t i := by
  obtain ⟨k, rfl⟩ := s.surjective i
  fin_cases k <;>
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, weight, mask, Fin.val_succ,
      Equiv.symm_apply_apply] <;> ring

private theorem weight_nonneg (t : Triple) (s : Equiv.Perm (Fin 3))
    (ht₀ : ∀ i, 0 ≤ t i) (ht₁ : ∀ i, t i ≤ 1) (hs : Antitone (t ∘ s)) :
    ∀ j, 0 ≤ weight t s j := by
  intro j
  fin_cases j
  · exact sub_nonneg.mpr (ht₁ _)
  · exact sub_nonneg.mpr (hs (show (0 : Fin 3) ≤ 1 by decide))
  · exact sub_nonneg.mpr (hs (show (1 : Fin 3) ≤ 2 by decide))
  · exact ht₀ _

/-- A positive weight means there is a strict drop across this prefix.
Coordinates tied in value cannot violate a face order at positive weight. -/
private theorem strict_drop {t : Triple} {s : Equiv.Perm (Fin 3)}
    (hs : Antitone (t ∘ s)) {j : Fin 4} {i k : Fin 3}
    (hj : 0 < weight t s j) (hi : (s.symm i).val < j.val)
    (hk : j.val ≤ (s.symm k).val) : t k < t i := by
  fin_cases j
  · change (s.symm i).val < 0 at hi
    omega
  · change (s.symm i).val < 1 at hi
    change 1 ≤ (s.symm k).val at hk
    change 0 < t (s 0) - t (s 1) at hj
    have hleft : s.symm i ≤ (0 : Fin 3) := by change (s.symm i).val ≤ 0; omega
    have hright : (1 : Fin 3) ≤ s.symm k := hk
    have h₁ : t (s 0) ≤ t i := by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs hleft
    have h₂ : t k ≤ t (s 1) := by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs hright
    linarith only [hj, h₁, h₂]
  · change (s.symm i).val < 2 at hi
    change 2 ≤ (s.symm k).val at hk
    change 0 < t (s 1) - t (s 2) at hj
    have hleft : s.symm i ≤ (1 : Fin 3) := by change (s.symm i).val ≤ 1; omega
    have hright : (2 : Fin 3) ≤ s.symm k := hk
    have h₁ : t (s 1) ≤ t i := by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs hleft
    have h₂ : t k ≤ t (s 2) := by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs hright
    linarith only [hj, h₁, h₂]
  · change 3 ≤ (s.symm k).val at hk
    have hlt := (s.symm k).isLt
    omega

/-- Every point of the normalized cube is a convex combination of four
corners. Every order relation on its coordinates holds on all four chosen
corners. A zero-weight corner can be replaced with the all-zero corner. -/
theorem normalized_vertices (t : Triple) (ht₀ : ∀ i, 0 ≤ t i) (ht₁ : ∀ i, t i ≤ 1) :
    ∃ (v : Fin 4 → Triple) (w : Fin 4 → ℝ),
      (∀ j i, v j i = 0 ∨ v j i = 1) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ i, (∑ j, w j * v j i) = t i) ∧
      ∀ i k, t i ≤ t k → ∀ j, v j i ≤ v j k := by
  let s := Tuple.sort (fun i => -t i)
  have hs : Antitone (t ∘ s) := fun _ _ hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -t i) hij)
  let w := weight t s
  have hw := weight_nonneg t s ht₀ ht₁ hs
  let v (j : Fin 4) (i : Fin 3) := if 0 < w j then mask s j i else 0
  refine ⟨v, w, ?_, hw, weight_sum t s, ?_, ?_⟩
  · intro j i
    by_cases hj : 0 < w j
    · by_cases hi : (s.symm i).val < j.val <;> simp [v, mask, hj, hi]
    · simp [v, hj]
  · intro i
    calc
      (∑ j, w j * v j i) = ∑ j, weight t s j * mask s j i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : 0 < w j
        · simp only [v, if_pos hj, w]
        · have hz : w j = 0 := le_antisymm (le_of_not_gt hj) (hw j)
          change w j * v j i = w j * mask s j i
          rw [hz, zero_mul, zero_mul]
      _ = t i := mask_sum t s i
  · intro i k hik j
    by_cases hj : 0 < w j
    · by_cases hi : (s.symm i).val < j.val
      · by_cases hk : (s.symm k).val < j.val
        · simp [v, mask, hj, hi, hk]
        · exact False.elim ((not_lt_of_ge hik) (strict_drop hs hj hi (le_of_not_gt hk)))
      · simp [v, mask, hj, hi] <;> split <;> norm_num
    · simp [v, hj]

/-- An ordered length vector in a cell with monotone indices is a
convex combination of ordered corners of the same cell. -/
theorem length_vertices (L : LengthCell) (l : Triple)
    (hw : 0 < L.width) (hIndex : Monotone L.index) (hlOrder : Monotone l)
    (hBox : ∀ i, (L.lo i : ℝ) ≤ l i ∧ l i ≤ (L.hi i : ℝ)) :
    ∃ (v : Fin 4 → Triple) (w : Fin 4 → ℝ),
      (∀ j i, v j i = (L.lo i : ℝ) ∨ v j i = (L.hi i : ℝ)) ∧
      (∀ j, Monotone (v j)) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      ∀ i, (∑ j, w j * v j i) = l i := by
  let d : ℝ := L.width
  have hd : 0 < d := Rat.cast_pos.mpr hw
  have hHi (i : Fin 3) : (L.hi i : ℝ) = (L.lo i : ℝ) + d := by
    simp only [LengthCell.hi, Rat.cast_add, d]
  let t (i : Fin 3) := (l i - (L.lo i : ℝ)) / d
  have ht₀ (i : Fin 3) : 0 ≤ t i := div_nonneg (sub_nonneg.mpr (hBox i).1) hd.le
  have ht₁ (i : Fin 3) : t i ≤ 1 := by
    apply (div_le_one hd).2
    have h := (hBox i).2
    rw [hHi] at h
    linarith only [h]
  obtain ⟨b, w, hb, hw₀, hw₁, ht, hOrder⟩ := normalized_vertices t ht₀ ht₁
  let v (j : Fin 4) (i : Fin 3) : ℝ := (L.lo i : ℝ) + d * b j i
  have hv (j : Fin 4) (i : Fin 3) : v j i = (L.lo i : ℝ) ∨ v j i = (L.hi i : ℝ) := by
    rcases hb j i with h | h
    · left
      simp [v, h]
    · right
      rw [hHi]
      simp [v, h]
  have hEnds (j : Fin 4) (i : Fin 3) : (L.lo i : ℝ) ≤ v j i ∧ v j i ≤ (L.hi i : ℝ) := by
    rcases hv j i with h | h <;> rw [h, hHi] <;> constructor <;> linarith only [hd]
  refine ⟨v, w, hv, ?_, hw₀, hw₁, ?_⟩
  · intro j i k hik
    by_cases hEq : L.index i = L.index k
    · have hlo : L.lo i = L.lo k := by simp [LengthCell.lo, hEq]
      have htOrder : t i ≤ t k := by
        dsimp only [t]
        rw [hlo]
        exact div_le_div_of_nonneg_right (sub_le_sub_right (hlOrder hik) _) hd.le
      dsimp only [v]
      rw [hlo]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hOrder i k htOrder j) hd.le) _
    · have hstep : L.index i + 1 ≤ L.index k :=
        Nat.succ_le_of_lt (lt_of_le_of_ne (hIndex hik) hEq)
      have hcast : (L.index i : ℝ) + 1 ≤ (L.index k : ℝ) := by exact_mod_cast hstep
      have hSep : (L.hi i : ℝ) ≤ (L.lo k : ℝ) := by
        simp only [LengthCell.hi, LengthCell.lo, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
        have h := mul_le_mul_of_nonneg_left hcast hd.le
        dsimp only [d] at h
        linarith only [h]
      exact (hEnds j i).2.trans (hSep.trans (hEnds j k).1)
  · intro i
    have ht' : (∑ j, w j * b j i) * d = l i - (L.lo i : ℝ) :=
      (eq_div_iff (ne_of_gt hd)).mp (ht i)
    simp only [v, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul]
    have hsum : (∑ j, w j * (d * b j i)) = (∑ j, w j * b j i) * d := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    linarith only [ht']

end Bolza.KYFiniteReplay.OrderedVertices

#print axioms Bolza.KYFiniteReplay.OrderedVertices.normalized_vertices
#print axioms Bolza.KYFiniteReplay.OrderedVertices.length_vertices
