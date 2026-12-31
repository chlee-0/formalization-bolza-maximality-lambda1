/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Diagonal dominance of the integer Gram residual. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.IntegerMatrix
open scoped BigOperators

def ce {n : ℕ} (K : ℕ) (N G : Fin n → Fin n → ℤ) (i j : Fin n) : ℤ := K * N i j - ∑ k, G k i * G k j
def cu {n : ℕ} (K : ℕ) (N G : Fin n → Fin n → ℤ) (i j : Fin n) : ℤ := if i = j then -ce K N G i j else |ce K N G i j|
/-- `K N = Gᵀ G + e` with a diagonally dominant rest; `b` bounds the terms that depend on `ξ`, `ρ` is the room -/
def Cert {n : ℕ} (K b : ℕ) (ρ : ℤ) (N G : Fin n → Fin n → ℤ) : Prop := 0 < K ∧ (∀ i j, N i j = N j i) ∧ ∀ i, ∑ j, cu K N G i j + K * b * n + K * ρ ≤ 0
instance certDecidable {n : ℕ} (K b : ℕ) (ρ : ℤ) (N G : Fin n → Fin n → ℤ) : Decidable (Cert K b ρ N G) := by unfold Cert; infer_instance
theorem Cert.psd {n K b : ℕ} {ρ : ℤ} {N G : Fin n → Fin n → ℤ} (h : Cert K b ρ N G) {D : Fin n → Fin n → ℝ} (hD : ∀ i j, |D i j - N i j| ≤ (b : ℝ)) (y : Fin n → ℝ) : (ρ : ℝ) * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, y i * y j * D i j := by
  obtain ⟨hK, hs, hc⟩ := h
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have es (i j) : ce K N G i j = ce K N G j i := by simp only [ce, hs i j, mul_comm]
  have us (i j) : cu K N G i j = cu K N G j i := by simp only [cu, es i j, eq_comm]
  have sq : ∑ i, ∑ j, y i * y j * (∑ k, (G k i : ℝ) * G k j) = ∑ k, (∑ i, G k i * y i) ^ 2 := by
    calc _ = ∑ i, ∑ k, ∑ j, y i * y j * ((G k i : ℝ) * G k j) := Finset.sum_congr rfl fun i _ => by simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, y i * y j * ((G k i : ℝ) * G k j) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [pow_two, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have pt (i j) : -(((cu K N G i j : ℤ) : ℝ) + K * b) * ((y i ^ 2 + y j ^ 2) / 2) ≤ y i * y j * ((ce K N G i j : ℤ) + K * (D i j - N i j)) := by
    have a : |y i * y j| ≤ (y i ^ 2 + y j ^ 2) / 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y i + y j), sq_nonneg (y i - y j)]
    have b1 : |y i * y j * (K * (D i j - N i j))| ≤ (y i ^ 2 + y j ^ 2) / 2 * (K * b) := by
      rw [abs_mul, abs_mul (K : ℝ), abs_of_pos K0]; exact mul_le_mul a (mul_le_mul_of_nonneg_left (hD i j) K0.le) (by positivity) (by positivity)
    have b2 : -((cu K N G i j : ℤ) : ℝ) * ((y i ^ 2 + y j ^ 2) / 2) ≤ y i * y j * (ce K N G i j : ℤ) := by
      by_cases e : i = j
      · subst e; simp only [cu, ite_true]; push_cast; exact le_of_eq (by ring)
      · simp only [cu, if_neg e, Int.cast_abs]
        have := (abs_le.1 (show |y i * y j * ((ce K N G i j : ℤ) : ℝ)| ≤ (y i ^ 2 + y j ^ 2) / 2 * |((ce K N G i j : ℤ) : ℝ)| by rw [abs_mul]; gcongr)).1
        linarith
    linarith [(abs_le.1 b1).1]
  have S := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => pt i j
  have L : ∑ i, ∑ j, -(((cu K N G i j : ℤ) : ℝ) + K * b) * ((y i ^ 2 + y j ^ 2) / 2) = ∑ i, y i ^ 2 * -(∑ j, (((cu K N G i j : ℤ) : ℝ) + K * b)) := by
    have h1 : ∑ i, ∑ j, (((cu K N G i j : ℤ) : ℝ) + K * b) * y j ^ 2 = ∑ i, ∑ j, (((cu K N G i j : ℤ) : ℝ) + K * b) * y i ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [us j i]
    have h2 : ∑ i, ∑ j, -(((cu K N G i j : ℤ) : ℝ) + K * b) * ((y i ^ 2 + y j ^ 2) / 2) = -(∑ i, ∑ j, (((cu K N G i j : ℤ) : ℝ) + K * b) * y i ^ 2) / 2 - (∑ i, ∑ j, (((cu K N G i j : ℤ) : ℝ) + K * b) * y j ^ 2) / 2 := by
      rw [neg_div, ← neg_add', ← add_div, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h1, neg_div, ← neg_add', add_halves, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]; ring
  have R : ∑ i, y i ^ 2 * (K * ρ : ℝ) ≤ ∑ i, y i ^ 2 * -(∑ j, (((cu K N G i j : ℤ) : ℝ) + K * b)) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have := (Int.cast_le (R := ℝ)).2 (hc i); push_cast at this
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  have E : ∑ i, ∑ j, y i * y j * ((ce K N G i j : ℤ) + K * (D i j - N i j)) = K * ∑ i, ∑ j, y i * y j * D i j - ∑ k, (∑ i, (G k i : ℝ) * y i) ^ 2 := by
    rw [← sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ce]; push_cast; ring
  have P : 0 ≤ ∑ k, (∑ i, (G k i : ℝ) * y i) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [← Finset.sum_mul] at R
  refine le_of_mul_le_mul_left ?_ K0
  rw [L, E] at S; linarith

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.IntegerMatrix
