/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22TrialCoefficientCheck

/-! Use the certified intervals to choose the corrected trial coefficients
at a point, uniformly for every signed mean admitted by the error bound. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialCoefficientWitness

open Analytic (Coefficients eval lowerEntry monomial)
open Basic (Interval)
open PaperSkeleton.Theta (Triple)
open PaperSkeleton.IntegratedChart.TrialTaylor.Model (lk lk_symm qv)
open PaperSkeleton.IntegratedChart.TrialTaylor.Compare (pol)
open Order22TrialCoefficientData (Slot data)
open Order22TrialCoefficientCheck

private def corrected (t : List ℤ) (d : ℝ) (k : Fin 10) : ℝ :=
  (coefficient t k : ℝ) + if k = 0 then d else 0

private theorem cons_of_length {t : List ℤ} {n : Nat} (h : t.length = n + 1) :
    ∃ a s, t = a :: s ∧ s.length = n := by
  cases t with
  | nil => simp at h
  | cons a s => exact ⟨a, s, rfl, Nat.add_right_cancel h⟩

private theorem eval_corrected (t : List ℤ) (ht : t.length = 10) (x : Triple) (d : ℝ) :
    eval (corrected t d) x = qv x t / 2 ^ 40 + d := by
  obtain ⟨a0, t1, rfl, h1⟩ := cons_of_length (n := 9) ht
  obtain ⟨a1, t2, rfl, h2⟩ := cons_of_length (n := 8) h1
  obtain ⟨a2, t3, rfl, h3⟩ := cons_of_length (n := 7) h2
  obtain ⟨a3, t4, rfl, h4⟩ := cons_of_length (n := 6) h3
  obtain ⟨a4, t5, rfl, h5⟩ := cons_of_length (n := 5) h4
  obtain ⟨a5, t6, rfl, h6⟩ := cons_of_length (n := 4) h5
  obtain ⟨a6, t7, rfl, h7⟩ := cons_of_length (n := 3) h6
  obtain ⟨a7, t8, rfl, h8⟩ := cons_of_length (n := 2) h7
  obtain ⟨a8, t9, rfl, h9⟩ := cons_of_length (n := 1) h8
  obtain ⟨a9, t10, rfl, h10⟩ := cons_of_length (n := 0) h9
  have hnil : t10 = [] := List.length_eq_zero_iff.mp h10
  subst t10
  simp [eval, Fin.sum_univ_succ, corrected, coefficient, monomial, qv] <;>
    push_cast <;> ring

private theorem lowerEntry_diag {n : Nat} (j k : Fin n) :
    (lowerEntry j k).val.1 = (lowerEntry j k).val.2 ↔ j = k := by
  by_cases h : j ≤ k
  · simp only [lowerEntry, max_eq_right h, min_eq_left h]
    exact eq_comm
  · have h' : k ≤ j := le_of_not_ge h
    simp only [lowerEntry, max_eq_left h', min_eq_right h']

private theorem lk_lowerEntry {n : Nat} (j k : Fin n) (o : Nat) (T : List (List (List ℤ))) :
    lk [] o T (o + (lowerEntry j k).val.1.val) (o + (lowerEntry j k).val.2.val) =
      lk [] o T (o + j.val) (o + k.val) := by
  by_cases h : j ≤ k
  · simp only [lowerEntry, max_eq_right h, min_eq_left h]
    exact lk_symm [] o T (o + k.val) (o + j.val)
  · have h' : k ≤ j := le_of_not_ge h
    simp only [lowerEntry, max_eq_left h', min_eq_right h']

private theorem contains_cast {I : Interval} {v : ℚ} (h : inInterval I v) :
    I.contains (v : ℝ) :=
  ⟨Rat.cast_le.mpr h.1, Rat.cast_le.mpr h.2⟩

private theorem contains_corrected_mean (I : Interval) (t : List ℤ) (k : Fin 10)
    (r : ℚ) (d : ℝ) (hd : |d| ≤ (r : ℝ))
    (hlo : inInterval I (coefficient t k - if k = 0 then r else 0))
    (hhi : inInterval I (coefficient t k + if k = 0 then r else 0)) :
    I.contains (corrected t d k) := by
  by_cases hk : k = 0
  · have hlo' := (Rat.cast_le (K := ℝ)).mpr hlo.1
    have hhi' := (Rat.cast_le (K := ℝ)).mpr hhi.2
    simp only [if_pos hk, Rat.cast_sub, Rat.cast_add] at hlo' hhi'
    rw [corrected, if_pos hk, Interval.contains]
    exact ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩
  · simp only [if_neg hk, sub_zero] at hlo
    simpa only [corrected, if_neg hk, add_zero] using contains_cast hlo

/-- Choose the trial coefficients inside the replay intervals. The mean row
uses the actual signed correction, while the quadratic correction is fixed. -/
theorem coefficient_witness (i : Slot) (x : Triple) (m : Fin 5 → ℝ)
    (hm : ∀ k, |m k - qv x (meanRow (data i) k) / 2 ^ 40| ≤ (meanAllowance (data i) : ℝ)) :
    let B := Order22Data.data.blocks[i.val]
    let D := data i
    ∃ a : Coefficients, (∀ e k, (B.P e k).contains (a.P e k)) ∧
      (∀ j k, (B.H j k).contains (a.H j k)) ∧
      (∀ j k : Fin 5, eval (a.P (.inl (lowerEntry j k))) x =
        pol x 0 D.tP j k + if j = k then (diagonalCorrection D : ℝ) else 0) ∧
      (∀ j k : Fin 3, eval (a.P (.inr (lowerEntry j k))) x =
        pol x 5 D.tQ j k + if j = k then (diagonalCorrection D : ℝ) else 0) ∧
      (∀ j, eval (a.H j) x = m j) := by
  let D := data i
  obtain ⟨hP, hH, _⟩ := all_checks i
  let a : Coefficients :=
    { P := fun e => corrected (quadraticRow D e) (quadraticCorrection D e : ℝ)
      H := fun j => corrected (meanRow D j) (m j - qv x (meanRow D j) / 2 ^ 40)
      q := fun _ => 0 }
  refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
  · intro e k
    by_cases hk : k = 0
    · simpa only [a, corrected, if_pos hk, Rat.cast_add] using contains_cast ((hP e).2 k)
    · simpa only [a, corrected, if_neg hk, Rat.cast_add, Rat.cast_zero] using
        contains_cast ((hP e).2 k)
  · intro j k
    exact contains_corrected_mean _ _ _ _ _ (hm j) ((hH j).2 k).1 ((hH j).2 k).2
  · intro j k
    rw [show a.P (.inl (lowerEntry j k)) =
      corrected (quadraticRow D (.inl (lowerEntry j k)))
        (quadraticCorrection D (.inl (lowerEntry j k)) : ℝ) from rfl,
      eval_corrected _ (hP _).1]
    have hRow : quadraticRow D (.inl (lowerEntry j k)) = lk [] 0 D.tP (0 + j.val) (0 + k.val) := by
      simpa only [quadraticRow, Nat.zero_add] using lk_lowerEntry j k 0 D.tP
    rw [hRow]
    simp only [quadraticCorrection, pol, lowerEntry_diag]
    split_ifs <;> first | rfl | simpa only [Rat.cast_zero, add_zero, D]
  · intro j k
    rw [show a.P (.inr (lowerEntry j k)) =
      corrected (quadraticRow D (.inr (lowerEntry j k)))
        (quadraticCorrection D (.inr (lowerEntry j k)) : ℝ) from rfl,
      eval_corrected _ (hP _).1]
    simp only [quadraticRow, quadraticCorrection, pol, lk_lowerEntry, lowerEntry_diag]
    split_ifs <;> first | rfl | simpa only [Rat.cast_zero, add_zero, D]
  · intro j
    rw [show a.H j = corrected (meanRow D j) (m j - qv x (meanRow D j) / 2 ^ 40) from rfl,
      eval_corrected _ (hH j).1]
    ring

end Bolza.KYFiniteReplay.Order22TrialCoefficientWitness

#print axioms Bolza.KYFiniteReplay.Order22TrialCoefficientWitness.coefficient_witness
