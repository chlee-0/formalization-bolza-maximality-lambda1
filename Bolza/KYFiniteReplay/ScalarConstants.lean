/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Basic
import Bolza.KYFiniteReplay.ScalarLiterals
import Bolza.PaperSkeleton.BolzaFN.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.ScalarConstants

open Basic (Interval)
open PaperSkeleton.BolzaFN (a x cosh_a cosh_two_x a_pos x_pos ratio_eq root_sq)
open PaperSkeleton.WPLeaf (bolzaRatio)

/-- The four rational checks use the outer cosh endpoints of the
certified interval at each proposed cut. -/
structure RatioChecks (al au yl yu : Interval) : Prop where
  aLower_sign : 1 ≤ al.hi
  aLower_sq : (al.hi - 1) ^ 2 < 2
  aUpper_sign : 1 < au.lo
  aUpper_sq : 2 < (au.lo - 1) ^ 2
  yLower_sign : 5 ≤ 7 * yl.hi
  yLower_sq : ((7 * yl.hi - 5) / 4) ^ 2 < 2
  yUpper_sign : 5 < 7 * yu.lo
  yUpper_sq : 2 < ((7 * yu.lo - 5) / 4) ^ 2

/-- Numerators in units of `2^-96` from the four scalar table evaluations. -/
def aLowerCosh : Interval :=
  ⟨191273704463740139900317354283 / 2 ^ 96, 191273704463740139900317354315 / 2 ^ 96⟩
def aUpperCosh : Interval :=
  ⟨191273704463898476967965705393 / 2 ^ 96, 191273704463898476967965705424 / 2 ^ 96⟩
def yLowerCosh : Interval :=
  ⟨120617568624206824108805685896 / 2 ^ 96, 120617568624206824108805685929 / 2 ^ 96⟩
def yUpperCosh : Interval :=
  ⟨120617568624289540620046007472 / 2 ^ 96, 120617568624289540620046007505 / 2 ^ 96⟩

theorem ratio_checks : RatioChecks aLowerCosh aUpperCosh yLowerCosh yUpperCosh := by
  constructor <;> norm_num [aLowerCosh, aUpperCosh, yLowerCosh, yUpperCosh]

private theorem below_sqrt_two {t : ℝ} (ht : 0 ≤ t) (ht2 : t ^ 2 < 2) :
    t < Real.sqrt 2 := (sq_lt_sq₀ ht (Real.sqrt_nonneg _)).mp (by rwa [root_sq])

private theorem above_sqrt_two {t : ℝ} (ht : 0 ≤ t) (ht2 : 2 < t ^ 2) :
    Real.sqrt 2 < t := (sq_lt_sq₀ (Real.sqrt_nonneg _) ht).mp (by rwa [root_sq])

private theorem lt_of_cosh_lt {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Real.cosh s < Real.cosh t) : s < t :=
  (Real.cosh_strictMonoOn.lt_iff_lt hs ht).mp h

theorem ratio_contains_between {aLower aUpper yLower yUpper : ℚ} {al au yl yu : Interval}
    (hal : 0 < (aLower : ℝ)) (hau : 0 < (aUpper : ℝ))
    (hyl : 0 ≤ (yLower : ℝ)) (hyu : 0 ≤ (yUpper : ℝ)) (h : RatioChecks al au yl yu)
    (haL : al.contains (Real.cosh (aLower : ℝ))) (haU : au.contains (Real.cosh (aUpper : ℝ)))
    (hyL : yl.contains (Real.cosh (yLower : ℝ))) (hyU : yu.contains (Real.cosh (yUpper : ℝ))) :
    (⟨yLower / (2 * aUpper), yUpper / (2 * aLower)⟩ : Interval).contains bolzaRatio := by
  have hy : 0 < 2 * x := mul_pos (by norm_num) x_pos
  have hcaL : (al.hi : ℝ) - 1 < Real.sqrt 2 :=
    below_sqrt_two (sub_nonneg.mpr (by exact_mod_cast h.aLower_sign))
      (by exact_mod_cast h.aLower_sq)
  have hcaU : Real.sqrt 2 < (au.lo : ℝ) - 1 :=
    above_sqrt_two (sub_nonneg.mpr (by exact_mod_cast h.aUpper_sign.le))
      (by exact_mod_cast h.aUpper_sq)
  have hcyL : (7 * (yl.hi : ℝ) - 5) / 4 < Real.sqrt 2 := by
    apply below_sqrt_two
    · have hr : (5 : ℝ) ≤ 7 * (yl.hi : ℝ) := by exact_mod_cast h.yLower_sign
      linarith
    · exact_mod_cast h.yLower_sq
  have hcyU : Real.sqrt 2 < (7 * (yu.lo : ℝ) - 5) / 4 := by
    apply above_sqrt_two
    · have hr : (5 : ℝ) < 7 * (yu.lo : ℝ) := by exact_mod_cast h.yUpper_sign
      linarith
    · exact_mod_cast h.yUpper_sq
  have haLo : (aLower : ℝ) < a := by
    apply lt_of_cosh_lt hal.le a_pos.le
    exact haL.2.trans_lt (by rw [cosh_a, PaperSkeleton.BolzaFN.C]; linarith only [hcaL])
  have haHi : a < (aUpper : ℝ) := by
    apply lt_of_cosh_lt a_pos.le hau.le
    exact (by rw [cosh_a, PaperSkeleton.BolzaFN.C]; linarith only [hcaU] :
      Real.cosh a < (au.lo : ℝ)).trans_le haU.1
  have hyLo : (yLower : ℝ) < 2 * x := by
    apply lt_of_cosh_lt hyl hy.le
    exact hyL.2.trans_lt (by rw [cosh_two_x, PaperSkeleton.BolzaFN.T]; linarith only [hcyL])
  have hyHi : 2 * x < (yUpper : ℝ) := by
    apply lt_of_cosh_lt hy.le hyu
    exact (by rw [cosh_two_x, PaperSkeleton.BolzaFN.T]; linarith only [hcyU] :
      Real.cosh (2 * x) < (yu.lo : ℝ)).trans_le hyU.1
  have haDen : 0 < (2 : ℝ) * a := mul_pos (by norm_num) a_pos
  rw [ratio_eq, show x / a = (2 * x) / (2 * a) by ring]
  constructor
  · change ((yLower / (2 * aUpper) : ℚ) : ℝ) ≤ _
    push_cast
    exact (div_le_div_of_nonneg_left hyl haDen (by linarith only [haHi])).trans
      (div_le_div_of_nonneg_right hyLo.le haDen.le)
  · change _ ≤ ((yUpper / (2 * aLower) : ℚ) : ℝ)
    push_cast
    exact (div_le_div_of_nonneg_left hy.le (by positivity) (by linarith only [haLo])).trans
      (div_le_div_of_nonneg_right hyHi.le (by positivity))

theorem ratio_contains {al au yl yu : Interval} (h : RatioChecks al au yl yu)
    (haL : al.contains (Real.cosh (aLower : ℝ))) (haU : au.contains (Real.cosh (aUpper : ℝ)))
    (hyL : yl.contains (Real.cosh (yLower : ℝ))) (hyU : yu.contains (Real.cosh (yUpper : ℝ))) :
    ratioInterval.contains bolzaRatio :=
  ratio_contains_between (by norm_num [aLower]) (by norm_num [aUpper])
    (by norm_num [yLower]) (by norm_num [yUpper]) h haL haU hyL hyU

theorem ratio_contains_of_table
    (haL : aLowerCosh.contains (Real.cosh (aLower : ℝ)))
    (haU : aUpperCosh.contains (Real.cosh (aUpper : ℝ)))
    (hyL : yLowerCosh.contains (Real.cosh (yLower : ℝ)))
    (hyU : yUpperCosh.contains (Real.cosh (yUpper : ℝ))) :
    ratioInterval.contains bolzaRatio :=
  ratio_contains ratio_checks haL haU hyL hyU

end Bolza.KYFiniteReplay.ScalarConstants

#print axioms Bolza.KYFiniteReplay.ScalarConstants.pi_contains
#print axioms Bolza.KYFiniteReplay.ScalarConstants.ratio_contains_between
#print axioms Bolza.KYFiniteReplay.ScalarConstants.ratio_contains
#print axioms Bolza.KYFiniteReplay.ScalarConstants.ratio_checks
#print axioms Bolza.KYFiniteReplay.ScalarConstants.ratio_contains_of_table
