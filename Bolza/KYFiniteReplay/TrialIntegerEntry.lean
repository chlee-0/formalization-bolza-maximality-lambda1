/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialIntegerInterval
import Bolza.KYFiniteReplay.TrialPolarMatrix

/-! The centered entries and outward shifts of the trial
evaluator. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialIntegerEntry

open Analytic (Coefficients)
open LengthPolarization (polarEval)
open PaperSkeleton.Theta (Triple)
open TrialIntegerInterval (Interval add mul scale roundShift contains_add contains_mul
  contains_scale contains_roundShift)
open TrialPolarMatrix (centered row)

/-- Align the uncentered even row with the centering product, then round
to the matrix grid in units of `2^-25`. -/
def even (d : ℕ) (β P H K : Interval) : Interval :=
  roundShift (add (scale (2 ^ (112 + 2 * d)) P) (mul β (mul H K))) (138 + 4 * d)

/-- In odd parity only the uncentered row contributes. -/
def odd (d : ℕ) (P : Interval) : Interval :=
  roundShift P (26 + 2 * d)

theorem contains_even (d : ℕ) (a : Coefficients) (v w : Triple) (βR : ℝ)
    (i j : Fin 5) {β P H K : Interval}
    (hβ : β.Contains ((2 : ℝ) ^ (61 : ℕ) * βR))
    (hP : P.Contains ((2 : ℝ) ^ (51 + 2 * d) * polarEval (row a (.inl i) (.inl j)) v w))
    (hH : H.Contains ((2 : ℝ) ^ (51 + 2 * d) * polarEval (a.H i) v w))
    (hK : K.Contains ((2 : ℝ) ^ (51 + 2 * d) * polarEval (a.H j) v w)) :
    (even d β P H K).Contains ((2 : ℝ) ^ (25 : ℕ) * centered a v w βR (.inl i) (.inl j)) := by
  let p := polarEval (row a (.inl i) (.inl j)) v w
  let h := polarEval (a.H i) v w
  let k := polarEval (a.H j) v w
  have hScaleP : (2 : ℝ) ^ (112 + 2 * d) * 2 ^ (51 + 2 * d) =
      2 ^ (138 + 4 * d) * 2 ^ (25 : ℕ) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hScaleH : (2 : ℝ) ^ (61 : ℕ) * (2 ^ (51 + 2 * d) * 2 ^ (51 + 2 * d)) =
      2 ^ (138 + 4 * d) * 2 ^ (25 : ℕ) := by
    simp only [← pow_add]
    congr 1
    omega
  have hA := contains_scale ((2 : ℤ) ^ (112 + 2 * d)) hP
  have hB := contains_mul hβ (contains_mul hH hK)
  have hRound := contains_roundShift (138 + 4 * d) (contains_add hA hB)
  simp only [Int.cast_pow, Int.cast_ofNat] at hRound
  have hValue :
      ((2 : ℝ) ^ (112 + 2 * d) * (2 ^ (51 + 2 * d) * p) +
        (2 ^ (61 : ℕ) * βR) * ((2 ^ (51 + 2 * d) * h) * (2 ^ (51 + 2 * d) * k))) /
        2 ^ (138 + 4 * d) = (2 : ℝ) ^ (25 : ℕ) * (p + βR * h * k) := by
    rw [show
        (2 : ℝ) ^ (112 + 2 * d) * (2 ^ (51 + 2 * d) * p) +
          (2 ^ (61 : ℕ) * βR) * ((2 ^ (51 + 2 * d) * h) * (2 ^ (51 + 2 * d) * k)) =
        (2 ^ (112 + 2 * d) * 2 ^ (51 + 2 * d)) * p +
          (2 ^ (61 : ℕ) * (2 ^ (51 + 2 * d) * 2 ^ (51 + 2 * d))) * (βR * h * k) by ring,
      hScaleP, hScaleH, ← mul_add, mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  change (even d β P H K).Contains _ at hRound
  have hRounded : (even d β P H K).Contains
      (((2 : ℝ) ^ (112 + 2 * d) * (2 ^ (51 + 2 * d) * p) +
        (2 ^ (61 : ℕ) * βR) * ((2 ^ (51 + 2 * d) * h) * (2 ^ (51 + 2 * d) * k))) /
        2 ^ (138 + 4 * d)) := hRound
  rw [hValue] at hRounded
  exact hRounded

theorem contains_odd (d : ℕ) (a : Coefficients) (v w : Triple) (βR : ℝ)
    (i j : Fin 3) {P : Interval}
    (hP : P.Contains ((2 : ℝ) ^ (51 + 2 * d) * polarEval (row a (.inr i) (.inr j)) v w)) :
    (odd d P).Contains ((2 : ℝ) ^ (25 : ℕ) * centered a v w βR (.inr i) (.inr j)) := by
  let p := polarEval (row a (.inr i) (.inr j)) v w
  have hScale : (2 : ℝ) ^ (51 + 2 * d) = 2 ^ (26 + 2 * d) * 2 ^ (25 : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  have hRound : (odd d P).Contains ((2 : ℝ) ^ (51 + 2 * d) * p / 2 ^ (26 + 2 * d)) :=
    contains_roundShift (26 + 2 * d) hP
  rw [hScale, mul_assoc, mul_div_cancel_left₀ _ (by positivity)] at hRound
  have hp : centered a v w βR (.inr i) (.inr j) = p := by
    change p + βR * 0 * 0 = p
    simp
  simpa only [hp] using hRound

end Bolza.KYFiniteReplay.TrialIntegerEntry

#print axioms Bolza.KYFiniteReplay.TrialIntegerEntry.contains_even
#print axioms Bolza.KYFiniteReplay.TrialIntegerEntry.contains_odd
