/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelTriangularHalfTest
import Bolza.SpectralTrace.AbelHalfTestDensityBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrate the two bounds for the triangular Abel kernel. -/

noncomputable section

open MeasureTheory Set

namespace Bolza.SpectralTrace.AbelHalfTestIntegralBound

open AbelInversionBasic (phi)
open AbelInversionTest (pointPairArg testQ)
open AbelTriangularHalfTest (triangular phi_eq_triangular_integral)
open AbelHalfTestDensityBound (density density_nonneg density_le_rpow density_le_inv)

private theorem intervalIntegrable_density {c u b : ℝ} (hc : 0 ≤ c) (hu : 0 < u)
    (hb : 0 ≤ b) : IntervalIntegrable (density c u) volume 0 b := by
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb]
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
    (hpow.const_mul (c / (2 * Real.sqrt u)))).mono' ?_ ?_
  · have hs : Measurable (fun t : ℝ => u + t) := measurable_const.add measurable_id
    have hr : Measurable (fun t : ℝ => Real.sqrt ((u + t) * (u + t + 4))) :=
      Real.continuous_sqrt.measurable.comp (hs.mul (hs.add measurable_const))
    exact ((measurable_const.div hr).div Real.continuous_sqrt.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg hc)]
    exact density_le_rpow hc hu ht.1

private theorem initial_integral_le {c u b : ℝ} (hc : 0 ≤ c) (hu : 0 < u)
    (hb : 0 ≤ b) (hbu : b ≤ u) : (∫ t in 0..b, density c u t) ≤ c := by
  let C := c / (2 * Real.sqrt u)
  have hC : 0 ≤ C := by positivity
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  calc
    (∫ t in 0..b, density c u t) ≤ ∫ t in 0..b, C * t ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hb (intervalIntegrable_density hc hu hb)
        (hpow.const_mul C) (fun _ ht => density_le_rpow hc hu ht.1)
    _ = C * (2 * Real.sqrt b) := by
      have hexp : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)), hexp,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ C * (2 * Real.sqrt u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbu)
        zero_le_two) hC
    _ = c := div_mul_cancel₀ c (ne_of_gt (by positivity))

/-- The integral in the translated variable has logarithmic growth at the centre. -/
theorem integral_density_le {c u U : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (huU : u < U) :
    (∫ t in 0..(U - u), density c u t) ≤ c / 2 * (2 + Real.log (U / u)) := by
  have hrel : 1 ≤ U / u := (le_div_iff₀ hu).2 (by simpa using huU.le)
  have hlog : 0 ≤ Real.log (U / u) := Real.log_nonneg hrel
  have hB : 0 ≤ U - u := sub_nonneg.mpr huU.le
  by_cases h : U - u ≤ u
  · exact (initial_integral_le hc hu hB h).trans (by nlinarith)
  · have huB : u ≤ U - u := le_of_lt (lt_of_not_ge h)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_density hc hu hu.le)
      ((intervalIntegrable_density hc hu hu.le).symm.trans
        (intervalIntegrable_density hc hu hB))
    have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume u (U - u) :=
      intervalIntegral.intervalIntegrable_inv
        (fun t ht => by
          rw [uIcc_of_le huB] at ht
          exact ne_of_gt (hu.trans_le ht.1))
        continuousOn_id
    have hfar : (∫ t in u..(U - u), density c u t) ≤ c / 2 * Real.log (U / u) := calc
      (∫ t in u..(U - u), density c u t) ≤ ∫ t in u..(U - u), (c / 2) * t⁻¹ := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo huB
          ((intervalIntegrable_density hc hu hu.le).symm.trans
            (intervalIntegrable_density hc hu hB))
          (hinv.const_mul _) fun t ht => ?_
        simpa only [div_eq_mul_inv] using density_le_inv hc hu.le (hu.trans ht.1)
      _ = c / 2 * Real.log ((U - u) / u) := by
        rw [intervalIntegral.integral_const_mul,
          integral_inv_of_pos hu (hu.trans_le huB)]
      _ ≤ c / 2 * Real.log (U / u) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hu.trans_le huB) hu)
          (div_le_div_of_nonneg_right (sub_le_self U hu.le) hu.le)) (by positivity)
    rw [← hsplit]
    linarith [initial_integral_le hc hu hu.le le_rfl]

/-- Absolute bound for the actual inverse profile on the interior of its support. -/
theorem abs_phi_le {c R u : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hu : 0 < u)
    (huR : u < pointPairArg R) :
    |phi (testQ (triangular c R)) u| ≤
      (c / 2 * (2 + Real.log (pointPairArg R / u))) / Real.pi := by
  let U := pointPairArg R
  let f := fun v : ℝ => c / Real.sqrt (v * (v + 4)) / Real.sqrt (v - u)
  have hshift : (∫ v in Ioo u U, f v) = ∫ t in 0..(U - u), density c u t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huR.le]
    have heq := intervalIntegral.integral_comp_add_left (a := 0) (b := U - u) f u
    rw [add_zero, show u + (U - u) = U by ring] at heq
    rw [← heq]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f, density, add_sub_cancel_left]
  rw [phi_eq_triangular_integral hR hu.le huR]
  change |(∫ v in Ioo u U, f v) / Real.pi| ≤ _
  rw [hshift, abs_of_nonneg (div_nonneg
    (intervalIntegral.integral_nonneg_of_forall (sub_nonneg.mpr huR.le)
      (fun _ => density_nonneg hc)) Real.pi_pos.le)]
  exact div_le_div_of_nonneg_right (integral_density_le hc hu huR) Real.pi_pos.le

end Bolza.SpectralTrace.AbelHalfTestIntegralBound

#print axioms Bolza.SpectralTrace.AbelHalfTestIntegralBound.integral_density_le
#print axioms Bolza.SpectralTrace.AbelHalfTestIntegralBound.abs_phi_le
