/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise comparisons for the inverse Abel integrand after the translation
`v = u + t`. They separate the integrable singularity at `t = 0` from the
logarithmic contribution on `t ≥ u`. -/

noncomputable section

namespace Bolza.SpectralTrace.AbelHalfTestDensityBound

def density (c u t : ℝ) : ℝ :=
  c / Real.sqrt ((u + t) * (u + t + 4)) / Real.sqrt t

theorem density_nonneg {c u t : ℝ} (hc : 0 ≤ c) : 0 ≤ density c u t :=
  div_nonneg (div_nonneg hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem density_le_of_le_add {c u t b : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (hb : 0 < b) (hbu : b ≤ u + t) :
    density c u t ≤ c / (2 * Real.sqrt b * Real.sqrt t) := by
  have hv : 0 < u + t := hb.trans_le hbu
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden : 2 * Real.sqrt b ≤ Real.sqrt ((u + t) * (u + t + 4)) := calc
    2 * Real.sqrt b ≤ 2 * Real.sqrt (u + t) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbu) (by norm_num)
    _ = Real.sqrt ((u + t) * 4) := by
      rw [Real.sqrt_mul hv.le, hsqrt4, mul_comm]
    _ ≤ Real.sqrt ((u + t) * (u + t + 4)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hv.le)
  calc
    density c u t = c / (Real.sqrt ((u + t) * (u + t + 4)) * Real.sqrt t) := div_div _ _ _
    _ ≤ c / (2 * Real.sqrt b * Real.sqrt t) :=
      div_le_div_of_nonneg_left hc (by positivity)
        (mul_le_mul_of_nonneg_right hden (Real.sqrt_nonneg _))

/-- On the part next to zero, use the positive lower limit `u`. -/
theorem density_le_rpow {c u t : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (ht : 0 < t) :
    density c u t ≤ (c / (2 * Real.sqrt u)) * t ^ (-1 / 2 : ℝ) := by
  calc
    density c u t ≤ c / (2 * Real.sqrt u * Real.sqrt t) :=
      density_le_of_le_add hc ht hu (by linarith)
    _ = (c / (2 * Real.sqrt u)) * t ^ (-1 / 2 : ℝ) := by
      rw [← div_div, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ht.le,
        ← Real.sqrt_eq_rpow, div_eq_mul_inv (c / (2 * Real.sqrt u)) (Real.sqrt t)]

/-- Beyond the split, bound by the reciprocal of the translated variable. -/
theorem density_le_inv {c u t : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (ht : 0 < t) :
    density c u t ≤ (c / 2) / t := by
  calc
    density c u t ≤ c / (2 * Real.sqrt t * Real.sqrt t) :=
      density_le_of_le_add hc ht ht (by linarith)
    _ = (c / 2) / t := by rw [mul_assoc, Real.mul_self_sqrt ht.le, div_div]

end Bolza.SpectralTrace.AbelHalfTestDensityBound

#print axioms Bolza.SpectralTrace.AbelHalfTestDensityBound.density_nonneg
#print axioms Bolza.SpectralTrace.AbelHalfTestDensityBound.density_le_rpow
#print axioms Bolza.SpectralTrace.AbelHalfTestDensityBound.density_le_inv
