/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.WPDiskMeanValue
import Bolza.NativeCellCountAreaBounds

public section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.BoxTraceAreaIntegral

open Metric MeasureTheory
open scoped ENNReal

private theorem disk_density_integrable (R : ℝ) (hR : R < 1) :
    IntegrableOn WPDiskMeanValue.density (ball (0 : ℂ) R) := by
  have hc : ContinuousOn WPDiskMeanValue.density (closedBall (0 : ℂ) R) := by
    unfold WPDiskMeanValue.density
    apply continuousOn_const.div
      ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).pow 2)
    intro z hz
    have hnorm := (mem_closedBall_zero_iff.mp hz).trans_lt hR
    have hsq : ‖z‖ ^ 2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hnorm
    exact pow_ne_zero _ (sub_pos.mpr hsq).ne'
  exact (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 R) hc).mono_set
    ball_subset_closedBall

private theorem cayley_radius_area (r : ℝ) :
    4 * Real.pi * ((1 - Real.tanh (r / 2) ^ 2)⁻¹ - 1) =
      2 * Real.pi * (Real.cosh r - 1) := by
  have hne : Real.cosh (r / 2) ^ 2 ≠ 0 := pow_ne_zero _ (Real.cosh_pos _).ne'
  have hdiff := Real.cosh_sq_sub_sinh_sq (r / 2)
  have htanh : 1 - Real.tanh (r / 2) ^ 2 = 1 / Real.cosh (r / 2) ^ 2 := by
    apply (eq_div_iff hne).2
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ hne]
    exact hdiff
  have hdouble := Real.cosh_two_mul (r / 2)
  rw [show 2 * (r / 2) = r by ring] at hdouble
  have hcosh : Real.cosh r = 2 * Real.cosh (r / 2) ^ 2 - 1 := by
    linarith only [hdouble, hdiff]
  rw [htanh, one_div, inv_inv, hcosh]
  ring

/-- The Cayley coordinate disk of hyperbolic radius `r` has area `2π (cosh r - 1)`. -/
theorem disk_lintegral_eq (r : ℝ) (hr : 0 ≤ r) :
    (∫⁻ u in ball (0 : ℂ) (Real.tanh (r / 2)), ENNReal.ofReal (WPDiskMeanValue.density u)) =
      ENNReal.ofReal (2 * Real.pi * (Real.cosh r - 1)) := by
  have hR0 : 0 ≤ Real.tanh (r / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hr (by norm_num)))
      (Real.cosh_pos _).le
  have hR1 := Real.tanh_lt_one (r / 2)
  have hdensity (u : ℂ) : 0 ≤ WPDiskMeanValue.density u := by
    unfold WPDiskMeanValue.density
    exact div_nonneg (by norm_num) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (disk_density_integrable _ hR1)
      (ae_of_all _ hdensity),
    NativeCellCountAreaBounds.disk_area_integral _ hR0 hR1, cayley_radius_area]

end Bolza.PaperSkeleton.BersDraft.BoxTraceAreaIntegral
