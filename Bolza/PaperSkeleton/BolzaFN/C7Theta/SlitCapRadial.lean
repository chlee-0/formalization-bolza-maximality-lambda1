/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCapChart
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticRadius
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitRadialGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapRadial

open Complex Set
open SlitLocalRadicand (offset offset_pos)
open SlitLocalCapChart (disk)
open SlitLocalCapFormula (radiusSq radiusSq_bounds)
open SlitQuadraticCover (point)
open SlitRadialGap (gap gap_nonneg)

/-- Outer radial readout in the direction `u` at squared cap radius `R`. -/
def capGap (a R : ℝ) (u : ℂ) : ℝ := 2 * Real.sqrt (R / a ^ 2 - u.re ^ 2)

theorem capGap_continuous (a R : ℝ) : Continuous (capGap a R) :=
  continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_const.sub (Complex.continuous_re.pow 2)))

private theorem capGap_arg_pos {a R : ℝ} (ha : 0 < a) (hR : a ^ 2 < R)
    {u : ℂ} (hu : normSq u = 1) : 0 < R / a ^ 2 - u.re ^ 2 := by
  have hUnit : u.re ^ 2 + u.im ^ 2 = 1 := by simpa only [normSq_apply, pow_two] using hu
  have hR' : 1 < R / a ^ 2 := (lt_div_iff₀ (sq_pos_of_pos ha)).mpr (by simpa only [one_mul] using hR)
  nlinarith only [hUnit, hR', sq_nonneg u.im]

theorem capGap_pos {a R : ℝ} (ha : 0 < a) (hR : a ^ 2 < R)
    {u : ℂ} (hu : normSq u = 1) : 0 < capGap a R u :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (capGap_arg_pos ha hR hu))

theorem capGap_lt {a R S : ℝ} (ha : 0 < a) (hR : a ^ 2 < R) (hRS : R < S)
    {u : ℂ} (hu : normSq u = 1) : capGap a R u < capGap a S u := by
  have hh : R / a ^ 2 < S / a ^ 2 :=
    (div_lt_div_iff_of_pos_right (sq_pos_of_pos ha)).mpr hRS
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (capGap_arg_pos ha hR hu).le (sub_lt_sub_right hh _)) (by norm_num)

theorem normSq_point_le_iff {a r R : ℝ} (ha : 0 < a) (hr : 1 ≤ r) (hR : a ^ 2 < R)
    {u : ℂ} (hu : normSq u = 1) :
    normSq (point (a : ℂ) ((r : ℂ) * u)).1 ≤ R ↔ gap r ≤ capGap a R u := by
  have hB : capGap a R u ^ 2 = 4 * (R / a ^ 2 - u.re ^ 2) := by
    rw [capGap, mul_pow, Real.sq_sqrt (capGap_arg_pos ha hR hu).le, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [SlitQuadraticRadius.normSq_point_first a r (zero_lt_one.trans_le hr).ne' hu,
    ← sq_le_sq₀ (gap_nonneg hr) (capGap_pos ha hR hu).le, hB]
  change a ^ 2 * (u.re ^ 2 + (gap r / 2) ^ 2) ≤ R ↔ _
  have hdiv : (u.re ^ 2 + (gap r / 2) ^ 2 ≤ R / a ^ 2) ↔
      a ^ 2 * (u.re ^ 2 + (gap r / 2) ^ 2) ≤ R := by
    rw [le_div_iff₀ (sq_pos_of_pos ha), mul_comm (u.re ^ 2 + (gap r / 2) ^ 2)]
  rw [← hdiv]
  constructor <;> intro h <;> nlinarith only [h]

/-- The literal cap disk imposes just an upper bound on the outer-bank
radial coordinate. -/
theorem point_mem_disk_iff {d r : ℝ} (hd : 0 < d) (h₁ : d < 1) (hr : 1 ≤ r)
    {u : ℂ} (hu : normSq u = 1) :
    (point (offset : ℂ) ((r : ℂ) * u)).1 ∈ disk d ↔ gap r ≤ capGap offset (radiusSq d) u :=
  normSq_point_le_iff offset_pos hr (radiusSq_bounds hd h₁).1 hu

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitCapRadial
