/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! All-shift comparison at a node and across the rule. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.NodeForms
open scoped BigOperators

open Model

theorem delta_symm (v : Nf) (m : Nm) (i j : ℕ) : v.δ m i j = v.δ m j i := by rw [Nf.δ, Nf.δ]; ring
theorem tΦ_symm (l : List Qn) (i j : ℕ) : tΦ l i j = tΦ l j i := by rw [tΦ, tΦ]; congr 1; exact List.map_congr_left fun q _ => delta_symm _ _ _ _
theorem δ_sum (v : Nf) (m : Nm) (o : ℕ) {n : ℕ} (y : Fin n → ℝ) : ∑ i, ∑ j, y i * y j * v.δ m (o + i) (o + j) =
    v.W * (m.a * lc o y v.x ^ 2 + 2 * m.b * (lc o y v.x * lc o y v.y) + m.d * lc o y v.y ^ 2 - 383818 / 100000 * m.j * lc o y v.f ^ 2) := by
  have e (i j : Fin n) : y i * y j * v.δ m (o + i) (o + j) = v.W * m.a * (y i * v.x (o + i) * (y j * v.x (o + j))) + v.W * m.b * (y i * v.x (o + i) * (y j * v.y (o + j))) + v.W * m.b * (y i * v.y (o + i) * (y j * v.x (o + j))) +
      v.W * m.d * (y i * v.y (o + i) * (y j * v.y (o + j))) - v.W * (383818 / 100000) * m.j * (y i * v.f (o + i) * (y j * v.f (o + j))) := by rw [Nf.δ]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, lc]; ring
theorem form_le {q : Qn} (h : q.2.ok q.1.1) (W0 : 0 ≤ q.1.2.W) (o : ℕ) {n : ℕ} (y : Fin n → ℝ) (c : ℝ) :
    form o y c q.1 ≤ ∑ i, ∑ j, y i * y j * q.1.2.δ q.2 (o + i) (o + j) + 2 * (383818 / 100000) * c * ∑ i, y i * (q.1.2.W * q.1.2.f (o + i) * q.2.j) - 383818 / 100000 * c ^ 2 * (q.1.2.W * q.1.1.2.2.2 - 2 * (q.1.2.W * q.2.e)) := by
  have e : ∑ i, y i * (q.1.2.W * q.1.2.f (o + i) * q.2.j) = q.1.2.W * q.2.j * lc o y q.1.2.f := by rw [lc, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [δ_sum, e, form]
  have a := h.form (lc o y q.1.2.x) (lc o y q.1.2.y)
  have b := mul_nonneg h.lo (sq_nonneg (lc o y q.1.2.f - c))
  have d := mul_nonneg (sub_nonneg.2 h.hi) (sq_nonneg c)
  have := mul_le_mul_of_nonneg_left (show q.1.1.1 * lc o y q.1.2.x ^ 2 + 2 * q.1.1.2.1 * (lc o y q.1.2.x * lc o y q.1.2.y) + q.1.1.2.2.1 * lc o y q.1.2.y ^ 2 - 383818 / 100000 * q.1.1.2.2.2 * (lc o y q.1.2.f - c) ^ 2 ≤
    (q.2.a * lc o y q.1.2.x ^ 2 + 2 * q.2.b * (lc o y q.1.2.x * lc o y q.1.2.y) + q.2.d * lc o y q.1.2.y ^ 2 - 383818 / 100000 * q.2.j * lc o y q.1.2.f ^ 2) + 2 * (383818 / 100000) * c * (q.2.j * lc o y q.1.2.f) - 383818 / 100000 * c ^ 2 * (q.1.1.2.2.2 - 2 * q.2.e) by linarith) W0
  linarith
theorem forms_le {l : List Qn} (h : ∀ q ∈ l, q.2.ok q.1.1 ∧ 0 ≤ q.1.2.W) (o : ℕ) {n : ℕ} (y : Fin n → ℝ) (c : ℝ) :
    ((l.map Prod.fst).map (form o y c)).sum ≤ ∑ i, ∑ j, y i * y j * tΦ l (o + i) (o + j) + 2 * (383818 / 100000) * c * ∑ i, y i * tφ l (o + i) - 383818 / 100000 * c ^ 2 * (((l.map Prod.fst).map fun q => q.2.W * q.1.2.2.2).sum - 2 * tU l) := by
  induction l with
  | nil => simp [tΦ, tφ, tU]
  | cons q l ih =>
    rw [List.forall_mem_cons] at h
    have a := form_le h.1.1 h.1.2 o y c
    have b := ih h.2
    have e1 (i j) : tΦ (q :: l) i j = q.1.2.δ q.2 i j + tΦ l i j := by simp [tΦ]
    have e2 (k) : tφ (q :: l) k = q.1.2.W * q.1.2.f k * q.2.j + tφ l k := by simp [tφ]
    have e3 : tU (q :: l) = q.1.2.W * q.2.e + tU l := by simp [tU]
    simp only [List.map_cons, List.sum_cons, e1, e2, e3, mul_add, Finset.sum_add_distrib]
    linarith

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.NodeForms
