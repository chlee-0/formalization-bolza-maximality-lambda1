/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelInversionBasic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Calculus.WeylFractionalIntegral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The twice-iterated Abel integral

TauCeti `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` proves the Weyl semigroup
law by absolute integrability and Fubini on `u < w < v`. Its real beta
integral uses the affine substitution `w = u + (v - u) * t`. For orders
`1/2, 1/2` the powers of `v - u` cancel and the beta factor is `π`.
-/

noncomputable section

open MeasureTheory Set
open Bolza.SpectralTrace.AbelInversionBasic (abel abel_eq_zero_of_le)

namespace Bolza.SpectralTrace.AbelInversionBeta

private theorem half_kernel {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt x)⁻¹ := by
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hx,
    ← Real.sqrt_eq_rpow]

/-- The inner integral after exchanging the order on `u < w < v`. -/
theorem integral_beta_kernel {u v : ℝ} (huv : u < v) :
    (∫ w in Ioo u v, 1 / (Real.sqrt (w - u) * Real.sqrt (v - w))) = Real.pi := by
  calc
    (∫ w in Ioo u v, 1 / (Real.sqrt (w - u) * Real.sqrt (v - w))) =
        ∫ w in Ioo u v, (w - u) ^ ((1 : ℝ) / 2 - 1) * (v - w) ^ ((1 : ℝ) / 2 - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
      rw [half_kernel (sub_nonneg.mpr hw.1.le), half_kernel (sub_nonneg.mpr hw.2.le)]
      simpa only [one_div] using (one_div_mul_one_div
        (Real.sqrt (w - u)) (Real.sqrt (v - w))).symm
    _ = ProbabilityTheory.beta (1 / 2) (1 / 2) * (v - u) ^ ((1 : ℝ) / 2 + 1 / 2 - 1) :=
      TauCeti.integral_Ioo_sub_rpow_mul_sub_rpow (by norm_num) (by norm_num) huv
    _ = Real.pi := by
      rw [add_halves, sub_self, Real.rpow_zero, mul_one, ProbabilityTheory.beta,
        add_halves, Real.Gamma_one, div_one, Real.Gamma_one_half_eq, ← pow_two,
        Real.sq_sqrt Real.pi_nonneg]

/-- Hejhal's `A` is the order-`1/2` Weyl operator multiplied by `√π`. -/
theorem abel_eq_sqrt_pi_mul_weyl (f : ℝ → ℝ) (u : ℝ) :
    abel f u = Real.sqrt Real.pi * TauCeti.weylFractionalIntegral (1 / 2) f u := by
  rw [abel, TauCeti.weylFractionalIntegral_def, smul_eq_mul, Real.Gamma_one_half_eq, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne', one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  rw [smul_eq_mul, half_kernel (sub_nonneg.mpr (mem_Ioi.mp hw).le), div_eq_mul_inv, mul_comm]

/-- Absolute convergence of the transform on the half-line. -/
theorem integrable_abel {f : ℝ → ℝ} {a M u : ℝ} (hf : ContinuousOn f (Ici a))
    (hs : ∀ w, M < w → f w = 0) (hu : a ≤ u) :
    IntegrableOn (fun w => f w / Real.sqrt (w - u)) (Ioi u) := by
  refine (TauCeti.integrableOn_Ioi_rpow_sub_smul (a := 1 / 2)
    (by norm_num) hf hs hu).congr_fun (fun w hw => ?_) measurableSet_Ioi
  change (w - u) ^ ((1 : ℝ) / 2 - 1) • f w = f w / Real.sqrt (w - u)
  rw [smul_eq_mul, half_kernel (sub_nonneg.mpr (mem_Ioi.mp hw).le), div_eq_mul_inv, mul_comm]

/-- Absolute convergence of the second integral in the composition. -/
theorem integrable_abel_twice {f : ℝ → ℝ} {a M u : ℝ} (hf : ContinuousOn f (Ici a))
    (hs : ∀ w, M < w → f w = 0) (hu : a ≤ u) :
    IntegrableOn (fun w => abel f w / Real.sqrt (w - u)) (Ioi u) := by
  apply integrable_abel _ (fun w hw => abel_eq_zero_of_le hs hw.le) hu
  have hW := TauCeti.continuousOn_weylFractionalIntegral (a := 1 / 2) (by norm_num) hf hs
  exact (continuousOn_const.mul hW).congr fun w _ => abel_eq_sqrt_pi_mul_weyl f w

/-- The twice-iterated Abel identity. The Weyl semigroup proof performs Fubini
on the same triangle as `integral_beta_kernel`. -/
theorem abel_twice {f : ℝ → ℝ} {a M u : ℝ} (hf : ContinuousOn f (Ici a))
    (hs : ∀ w, M < w → f w = 0) (hu : a ≤ u) :
    abel (abel f) u = Real.pi * ∫ v in Ioi u, f v := by
  calc
    abel (abel f) u = Real.sqrt Real.pi * TauCeti.weylFractionalIntegral (1 / 2) (abel f) u :=
      abel_eq_sqrt_pi_mul_weyl _ _
    _ = Real.sqrt Real.pi * (Real.sqrt Real.pi *
          TauCeti.weylFractionalIntegral (1 / 2) (TauCeti.weylFractionalIntegral (1 / 2) f) u) := by
      have hfun : abel f = Real.sqrt Real.pi • TauCeti.weylFractionalIntegral (1 / 2) f :=
        funext (abel_eq_sqrt_pi_mul_weyl f)
      rw [hfun, TauCeti.weylFractionalIntegral_smul, smul_eq_mul]
    _ = Real.pi * ∫ v in Ioi u, f v := by
      rw [TauCeti.weylFractionalIntegral_weylFractionalIntegral (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) hf hs hu, add_halves, TauCeti.weylFractionalIntegral_one,
        ← mul_assoc, ← pow_two, Real.sq_sqrt Real.pi_nonneg]

end Bolza.SpectralTrace.AbelInversionBeta
