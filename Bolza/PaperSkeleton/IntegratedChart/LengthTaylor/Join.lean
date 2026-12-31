/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
import Bolza.PaperSkeleton.IntegratedChart.LengthBlockEnclosure

/-! The premise `hQ` of `LengthBlockEnclosure.blockEnclosure_of_rule23`, from a checked block. -/
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
open Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Bolza.KYBall.KYNativeZQuadrature (Rule)
open Bolza.KYFiniteReplay.Analytic (Block eval monomial)
open Bolza.PaperSkeleton.Theta (Lengths)

/-- the centre is rounded to the nearest integer and the radius is rounded down; the sum of both errors is below one -/
theorem near_block (k : ℕ) {l : ℝ} (h : |(l - (2795 + 130 * k) / 1000) / (65 / 1000)| ≤ 1) :
    Ne (((2795 + 130 * (k : ℤ)) * 2 ^ 40 + 500) / 1000) (65 * 2 ^ 40 / 1000) ((l - (2795 + 130 * k) / 1000) / (65 / 1000)) l := by
  have hm := Int.emod_nonneg ((2795 + 130 * (k : ℤ)) * 2 ^ 40 + 500) (show (1000 : ℤ) ≠ 0 by norm_num); have hM := Int.emod_lt_of_pos ((2795 + 130 * (k : ℤ)) * 2 ^ 40 + 500) (show (0 : ℤ) < 1000 by norm_num)
  have e := Int.emod_add_mul_ediv ((2795 + 130 * (k : ℤ)) * 2 ^ 40 + 500) 1000
  generalize ((2795 + 130 * (k : ℤ)) * 2 ^ 40 + 500) % 1000 = m at *; generalize ((2795 + 130 * (k : ℤ)) * 2 ^ 40 + 500) / 1000 = z at *
  have e : (m : ℝ) + 1000 * z = (2795 + 130 * k) * 2 ^ 40 + 500 := by exact_mod_cast e
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : (m : ℝ) ≤ 999 := by exact_mod_cast Int.lt_add_one_iff.1 hM
  generalize hy : (l - (2795 + 130 * (k : ℝ)) / 1000) / (65 / 1000) = y at *
  have hl : l = (2795 + 130 * k) / 1000 + 65 / 1000 * y := by rw [← hy]; field_simp; ring
  have h := abs_le.1 h
  rw [Ne, show (65 * 2 ^ 40 / 1000 : ℤ) = 71468255805 by norm_num, hl, abs_le]; push_cast; norm_num at e ⊢; constructor <;> linarith [h.1, h.2]

/-- the coefficients of the polynomial of the block -/
noncomputable def co (q : List ℤ) (j : Fin 10) : ℝ := (q.getD j.val 0 : ℝ) / 2 ^ 40
theorem eval_co (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℤ) (x : Fin 3 → ℝ) : eval (co [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9]) x = qv x [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9] / 2 ^ 40 := by
  simp [eval, Fin.sum_univ_succ, co, monomial, qv]; ring

theorem contains_of {B : Block} {iv : Fin 10 → ℤ × ℤ} (hB : ∀ j, B.q j = ⟨((iv j).1 : ℚ) / 2 ^ 49, ((iv j).2 : ℚ) / 2 ^ 49⟩) {q : List ℤ}
    (h : ∀ j : Fin 10, (iv j).1 ≤ q.getD j.val 0 * 512 ∧ q.getD j.val 0 * 512 ≤ (iv j).2) (j) : (B.q j).contains (co q j) := by
  obtain ⟨a, b⟩ := h j
  have a : ((iv j).1 : ℝ) ≤ (q.getD j.val 0 : ℤ) * 512 := by exact_mod_cast a
  have b : ((q.getD j.val 0 : ℤ) : ℝ) * 512 ≤ (iv j).2 := by exact_mod_cast b
  rw [hB, Bolza.KYFiniteReplay.Basic.Interval.contains, co]; generalize q.getD j.val 0 = z at *; push_cast; constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith

/-- **The premise `hQ` of main for one block.** `hT` is the block check, `h` the table check. -/
theorem hQ_of_check (Q : Rule 23) {σ : Equiv.Perm (Fin 23)} {leg : List (Int × Int × Int)}
    (hL : List.Forall₂ (fun t i => Fit t (Q.nodes (σ i)) (Q.weights (σ i)))
      leg (List.ofFn fun i : Fin 23 => i)) {ps : List (Ba × Ba)} (hps : leg.map rowBall = ps) {R : List Dat} (h : Rows ps R) {jB : ℤ} (hj : jB * 1099511627776 ≤ (R.map fun t => t.2.2.2).sum)
    (B : Block) (k : Fin 3 → ℕ) (hk : ∀ i, k i ≤ 5) (hB : ∀ i, B.center i = (2795 + 130 * (k i : ℚ)) / 1000) {q : List ℤ} (hq : ∀ j, (B.q j).contains (co q j)) (he : ∀ x, eval (co q) x = qv x q / 2 ^ 40)
    (hT : ∀ {ξ l : Fin 3 → ℝ}, (∀ i, |ξ i| ≤ 1) → (∀ i, Ne (((2795 + 130 * (k i : ℤ)) * 2 ^ 40 + 500) / 1000) (65 * 2 ^ 40 / 1000) (ξ i) (l i)) → (∀ i, |l i| ≤ 4) → ∀ {tR gR}, TabOk (R.map fun t => (t.1, t.2.1)) tR →
      List.Forall₂ (List.Forall₂ Nd.ok) (R.map fun t => t.2.2.1) gR → total l tR gR ≤ (qv ξ q - ((1099513 - jB : ℤ) : ℝ)) / 2 ^ 40) :
    ∃ q : Fin 10 → ℝ, (∀ k, (B.q k).contains (q k)) ∧ ∀ l : Lengths, B.contains l → programRule l.val Q Q ≤ eval q (B.xi l) - 1 / 1000000 := by
  refine ⟨co q, hq, fun l hl => ?_⟩
  have xe (i) : B.xi l i = (l.val i - (2795 + 130 * (k i : ℝ)) / 1000) / (65 / 1000) := by rw [Block.xi, hB]; push_cast; rfl
  have hx (i) : |(l.val i - (2795 + 130 * (k i : ℝ)) / 1000) / (65 / 1000)| ≤ 1 := by rw [← xe]; exact hl i
  have hr (i) : l.val i ≤ 3.51 := by
    have a := (div_le_iff₀ (by norm_num : (0 : ℝ) < 65 / 1000)).1 (abs_le.1 (hx i)).2; have b : (k i : ℝ) ≤ 5 := by exact_mod_cast hk i
    norm_num at a ⊢; linarith
  have b := rule_le Q σ hL hps h hj l.2 hr (A := qv (B.xi l) q) (m := 1099513) fun tR gR a b => by
    have := hT hl (fun i => by rw [xe]; exact near_block (k i) (hx i)) (fun i => by have := l.2 i; have := hr i; rw [abs_of_pos (l.2 i)]; norm_num at this ⊢; linarith) a b
    simpa using this
  rw [he]; refine b.trans ?_; rw [sub_div]; norm_num; linarith

end Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.hQ_of_check
