/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClassesProfile
import Bolza.SpectralTrace.AbelHalfTestCentreL2

/-! A uniform bound on the scalar two-centre convolution from the half-test L² norm. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapClassesBound

open MeasureTheory
open scoped UpperHalfPlane
open SigmaCapClassesProfile
open TheoryFirst.CompactConvolution (convolution)

theorem profile_measurable : Measurable halfProfile :=
  AbelHalfTestUpperL2.measurable_profile radius_pos.le

private theorem mul_le_mean_sq (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith only [sq_nonneg (x - y)]

theorem convolution_bound (z w : ℍ) :
    ‖convolution volume halfProfile z w‖ ≤
      ∫ u : ℍ, ‖halfProfile (dist u UpperHalfPlane.I)‖ ^ 2 := by
  let f := fun u : ℍ => ‖halfProfile (dist z u)‖ ^ 2
  let g := fun u : ℍ => ‖halfProfile (dist w u)‖ ^ 2
  have hf : Integrable f volume :=
    (AbelHalfTestCentreL2.memLp_at height_nonneg radius_pos z).integrable_norm_pow (by simp)
  have hg : Integrable g volume :=
    (AbelHalfTestCentreL2.memLp_at height_nonneg radius_pos w).integrable_norm_pow (by simp)
  have hfg : Integrable (fun u : ℍ => (f u + g u) / 2) volume := (hf.add hg).div_const 2
  calc
    _ ≤ ∫ u : ℍ, ‖halfProfile (dist z u) * halfProfile (dist u w)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℍ, (f u + g u) / 2 := by
      have hprod : Integrable (fun u : ℍ =>
          halfProfile (dist z u) * halfProfile (dist u w)) volume := by
        apply TheoryFirst.CompactConvolution.integrable_mul_of_memLp_two
          (AbelHalfTestCentreL2.memLp_at height_nonneg radius_pos z)
        simpa only [dist_comm] using AbelHalfTestCentreL2.memLp_at height_nonneg radius_pos w
      apply integral_mono hprod.norm hfg
      intro u
      change ‖halfProfile (dist z u) * halfProfile (dist u w)‖ ≤ (f u + g u) / 2
      rw [norm_mul, dist_comm u w]
      exact mul_le_mean_sq _ _
    _ = _ := by
      rw [integral_div, integral_add hf hg]
      rw [show (∫ u : ℍ, f u) = _ from AbelHalfTestCentreL2.integral_at
          (profile_measurable.norm.pow_const 2) z,
        show (∫ u : ℍ, g u) = _ from AbelHalfTestCentreL2.integral_at
          (profile_measurable.norm.pow_const 2) w]
      ring

end Bolza.SpectralTrace.SigmaCapClassesBound
