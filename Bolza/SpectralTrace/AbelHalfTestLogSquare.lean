/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The squared logarithmic majorant for the Abel half-test in the radial
variable `u`. The hyperbolic area factor is handled by a separate transport. -/

noncomputable section

open MeasureTheory Set

namespace Bolza.SpectralTrace.AbelHalfTestLogSquare

theorem log_square_le_rpow {U u : ℝ} (hu : 0 < u) (huU : u ≤ U) :
    (2 + Real.log (U / u)) ^ 2 ≤ 16 * U ^ (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) := by
  have hU := hu.trans_le huU
  have hq : 0 < U / u := div_pos hU hu
  have hq1 : 1 ≤ U / u := (le_div_iff₀ hu).2 (by simpa using huU)
  have hpos : 0 ≤ 2 + Real.log (U / u) := by linarith [Real.log_nonneg hq1]
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq (1 / 4))
  rw [Real.log_rpow hq] at hlog
  have hle : 2 + Real.log (U / u) ≤ 4 * (U / u) ^ (1 / 4 : ℝ) := by linarith
  calc
    (2 + Real.log (U / u)) ^ 2 ≤ (4 * (U / u) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hpos hle 2
    _ = 16 * (U / u) ^ (1 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hq.le]
      norm_num
    _ = 16 * U ^ (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) := by
      rw [Real.div_rpow hU.le hu.le, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
        Real.rpow_neg hu.le, div_eq_mul_inv, mul_assoc]

/-- The radial logarithmic majorant is square-integrable at the centre. -/
theorem integrableOn_log_square {U : ℝ} (hU : 0 < U) :
    IntegrableOn (fun u : ℝ => (2 + Real.log (U / u)) ^ 2) (Ioo 0 U) := by
  have hpower : IntegrableOn (fun u : ℝ => u ^ (-1 / 2 : ℝ)) (Ioo 0 U) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hU).2 (by norm_num)
  refine (hpower.const_mul (16 * U ^ (1 / 2 : ℝ))).mono' ?_ ?_
  · exact (measurable_const.add (Real.measurable_log.comp (measurable_const.div measurable_id))
      |>.pow_const 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact log_square_le_rpow hu.1 hu.2.le

end Bolza.SpectralTrace.AbelHalfTestLogSquare

#print axioms Bolza.SpectralTrace.AbelHalfTestLogSquare.log_square_le_rpow
#print axioms Bolza.SpectralTrace.AbelHalfTestLogSquare.integrableOn_log_square
