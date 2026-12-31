/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYInverseSchwarzRows

/-! A telescoping bound for the ordinary Gauss coefficients at the
shifted endpoint. The same tail bound is used in the quadrature sums. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEulerTail

open Polynomial Finset

private theorem coefficient_nonneg {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient a b c n := by
  unfold ordinaryHypergeometricCoefficient
  have h₁ := ascPochhammer_pos n a ha
  have h₂ := ascPochhammer_pos n b hb
  have h₃ := ascPochhammer_pos n c hc
  positivity

private theorem coefficient_succ (a b c : ℝ) (hc : 0 < c) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      ordinaryHypergeometricCoefficient a b c n * (a + n) * (b + n) /
        ((c + n) * (n + 1)) := by
  have h₁ := (ascPochhammer_pos n c hc).ne'
  have h₂ : c + (n : ℝ) ≠ 0 := by positivity
  have h₃ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₄ : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold ordinaryHypergeometricCoefficient
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  push_cast
  field_simp
  <;> ring

private def tailMajorant (a b c : ℝ) (n : ℕ) : ℝ :=
  n * (c + n - 1) * ordinaryHypergeometricCoefficient a b c n

private theorem tail_difference (a b c : ℝ) (hc : 0 < c) (n : ℕ) :
    tailMajorant a b c n - tailMajorant a b c (n + 1) =
      ((c - 1 - a - b) * n - a * b) * ordinaryHypergeometricCoefficient a b c n := by
  have h₁ : c + (n : ℝ) ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold tailMajorant
  rw [coefficient_succ a b c hc n]
  push_cast
  field_simp
  <;> ring

/-- A positive cutoff denominator controls all later partial sums and
their limit. Neither a numerical tail value nor summability is assumed. -/
theorem endpoint_tail {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hSlope : 0 ≤ c - 1 - a - b)
    (N : ℕ) (hCut : 0 < (c - 1 - a - b) * N - a * b) :
    Summable (fun n => ordinaryHypergeometricCoefficient a b c (N + n)) ∧
      (∑' n, ordinaryHypergeometricCoefficient a b c (N + n)) ≤
        (N : ℝ) * (c + N - 1) * ordinaryHypergeometricCoefficient a b c N /
          ((c - 1 - a - b) * N - a * b) := by
  have hc : 0 < c := by linarith
  let d : ℝ := (c - 1 - a - b) * N - a * b
  have hd : 0 < d := hCut
  have hn (n : ℕ) : 0 ≤ ordinaryHypergeometricCoefficient a b c (N + n) :=
    coefficient_nonneg ha hb hc _
  have hMajor (k : ℕ) : 0 ≤ tailMajorant a b c k := by
    unfold tailMajorant
    have hPos := coefficient_nonneg ha hb hc k
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    exact mul_nonneg (mul_nonneg hk (by linarith)) hPos
  have hPartial (m : ℕ) :
      d * (∑ n ∈ range m, ordinaryHypergeometricCoefficient a b c (N + n)) ≤
        tailMajorant a b c N - tailMajorant a b c (N + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, Nat.add_succ]
      have hLe : d ≤ (c - 1 - a - b) * ((N + m : ℕ) : ℝ) - a * b := by
        dsimp [d]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right N m)
          hSlope) _
      have hStep := mul_le_mul_of_nonneg_right hLe (hn m)
      rw [← tail_difference a b c hc (N + m)] at hStep
      linarith only [ih, hStep]
  have hBound (m : ℕ) :
      (∑ n ∈ range m, ordinaryHypergeometricCoefficient a b c (N + n)) ≤
        tailMajorant a b c N / d := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    linarith only [hPartial m, hMajor (N + m)]
  exact ⟨summable_of_sum_range_le hn hBound, Real.tsum_le_of_sum_range_le hn hBound⟩

end Bolza.KYBall.KYNativeZEulerTail

#print axioms Bolza.KYBall.KYNativeZEulerTail.endpoint_tail
