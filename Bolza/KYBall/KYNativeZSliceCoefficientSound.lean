/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZSliceArithmetic
import Mathlib.Data.Rat.BigOperators

/-! The absolute coefficient test bounds the complex bivariate evaluation. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSliceCoefficientSound

open Finset
open KYNativeZSliceArithmetic (coefficientSum)

private theorem sum_fold (n : ℕ) (f : ℕ → ℚ) :
    (List.range n).foldl (fun a i => a + f i) 0 = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, sum_range_succ]; simpa only
      [List.foldl_cons, List.foldl_nil, ih]

private theorem coefficientSum_value (table : Array (Array ℚ)) (Y W : ℚ) :
    coefficientSum table Y W false false =
      ∑ j ∈ range table.size, W ^ j *
        ∑ i ∈ range (table[j]?.getD #[]).size, |(table[j]?.getD #[])[i]?.getD 0| * Y ^ i := by
  unfold coefficientSum
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  rw [sum_fold]
  apply sum_congr rfl
  intro j _
  rw [sum_fold]

theorem norm_eval_le (table : Array (Array ℚ)) {y w : ℂ} {Y W : ℚ}
    (hy : ‖y‖ ≤ (Y : ℝ)) (hw : ‖w‖ ≤ (W : ℝ)) :
    ‖∑ j ∈ range table.size, (∑ i ∈ range (table[j]?.getD #[]).size,
        (((table[j]?.getD #[])[i]?.getD 0 : ℚ) : ℂ) * y ^ i) * w ^ j‖ ≤
      (coefficientSum table Y W false false : ℝ) := by
  rw [coefficientSum_value, Rat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_sum, norm_mul, norm_pow, mul_comm]
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw j) ?_ (norm_nonneg _)
    (pow_nonneg ((norm_nonneg w).trans hw) j)
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  let b := (table[j]?.getD #[])[i]?.getD (0 : ℚ)
  change ‖(b : ℂ) * y ^ i‖ ≤ ((|b| * Y ^ i : ℚ) : ℝ)
  rw [norm_mul, norm_pow, Rat.cast_mul, Rat.cast_pow, Rat.cast_abs, ← Complex.ofReal_ratCast,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy i) (abs_nonneg _)

end Bolza.KYBall.KYNativeZSliceCoefficientSound

#print axioms Bolza.KYBall.KYNativeZSliceCoefficientSound.norm_eval_le
