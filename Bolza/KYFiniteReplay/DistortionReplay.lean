/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Replay
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.DistortionReplay

open Analytic (Block BlockEnclosure ScalarEnclosure Tables)
open Basic (Cell Interval Problem)
open Replay (Action InBlock)
open PaperSkeleton.ThetaCoordinates (coordinates)
open scoped BigOperators

/-- The four corner evaluations for one twist coordinate and the
shared enclosure of the native Bolza ratio. -/
def twistUpper (I J : Interval) : ℚ :=
  8 * max (max ((I.lo - J.lo) ^ 2) ((I.lo - J.hi) ^ 2))
    (max ((I.hi - J.lo) ^ 2) ((I.hi - J.hi) ^ 2))

theorem twist_le_upper {I J : Interval} {x y : ℝ} (hx : I.contains x) (hy : J.contains y) :
    8 * (x - y) ^ 2 ≤ (twistUpper I J : ℝ) := by
  let l : ℝ := (I.lo : ℝ) - J.hi
  let u : ℝ := (I.hi : ℝ) - J.lo
  let m := max |l| |u|
  have hl : l ≤ x - y := sub_le_sub hx.1 hy.2
  have hu : x - y ≤ u := sub_le_sub hx.2 hy.1
  have hm : 0 ≤ m := (abs_nonneg l).trans (le_max_left _ _)
  have hz : |x - y| ≤ m := by
    rw [abs_le]
    exact ⟨(neg_le_neg ((neg_le_abs l).trans (le_max_left _ _))).trans (by simpa using hl),
      hu.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hsq := (sq_le_sq₀ (abs_nonneg (x - y)) hm).2 hz
  rw [sq_abs] at hsq
  simp only [twistUpper, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_max, Rat.cast_pow, Rat.cast_sub]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine hsq.trans ?_
  change (max |l| |u|) ^ 2 ≤ _
  rcases le_total |l| |u| with h | h
  · rw [max_eq_right h, sq_abs]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [max_eq_left h, sq_abs]
    exact (le_max_right _ _).trans (le_max_left _ _)

/-- The block's length-energy bound and the four-corner twist bounds
supply the distortion leaf's certified upper value. -/
theorem checked_distortion {problem : Problem} {data : Tables} {Q : Cell}
    {slot : Nat} {upper lengthUpper : ℚ} {B : Block}
    (hUpper : upper < -1 / 10000) (hLookup : data.blocks[slot]? = some B)
    (hInBlock : InBlock Q B)
    (hLength : BlockEnclosure problem B →
      ∀ p, problem.admissible p → Q.box.contains (coordinates p) →
        problem.lengthEnergy p ≤ (lengthUpper : ℝ))
    (hBudget : lengthUpper - 1 / 12 +
      (∑ i : Fin 3, twistUpper (Q.twists i) data.scalars.bolzaRatio) ≤ upper) :
    Action.checked problem data Q (.distortion slot upper) := by
  refine ⟨hUpper, B, hLookup, hInBlock, ?_⟩
  intro hBlock hScalars p hp hx
  have hRatio : data.scalars.bolzaRatio.contains problem.bolzaRatio :=
    (show ScalarEnclosure problem data.scalars from hScalars).2.1
  have hTwist (i : Fin 3) :
      8 * (p.ratios i - problem.bolzaRatio) ^ 2 ≤
        (twistUpper (Q.twists i) data.scalars.bolzaRatio : ℝ) :=
    twist_le_upper (show (Q.twists i).contains (p.ratios i) from hx (.inr i)) hRatio
  have hTwists := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hTwist i)
  have hBudgetReal :
      (lengthUpper : ℝ) - 1 / 12 +
        (∑ i : Fin 3, (twistUpper (Q.twists i) data.scalars.bolzaRatio : ℝ)) ≤ (upper : ℝ) := by
    have h : ((lengthUpper - 1 / 12 +
      (∑ i : Fin 3, twistUpper (Q.twists i) data.scalars.bolzaRatio) : ℚ) : ℝ) ≤ (upper : ℝ) :=
      Rat.cast_le.mpr hBudget
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_sum] using h
  unfold Problem.distortion
  rw [Finset.mul_sum]
  linarith only [hLength hBlock p hp hx, hTwists, hBudgetReal]

end Bolza.KYFiniteReplay.DistortionReplay

#print axioms Bolza.KYFiniteReplay.DistortionReplay.twist_le_upper
#print axioms Bolza.KYFiniteReplay.DistortionReplay.checked_distortion
