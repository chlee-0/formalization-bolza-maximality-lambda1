/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelInversionBasic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.NormNum

/-! The real change of variables between the horocycle integral and Hejhal's `A`. -/

noncomputable section

open MeasureTheory Set
open Bolza.SpectralTrace.AbelInversionBasic (abel)

namespace Bolza.SpectralTrace.AbelInversionHorocycle

private theorem abel_translate (f : ℝ → ℝ) (u : ℝ) :
    abel f u = ∫ t in Ioi (0 : ℝ), f (t + u) / Real.sqrt t := by
  have h := (measurePreserving_add_right volume u).setIntegral_preimage_emb
    (measurableEmbedding_addRight u) (fun w => f w / Real.sqrt (w - u)) (Ioi u)
  rw [preimage_add_const_Ioi, sub_self] at h
  simpa only [abel, add_sub_cancel_right] using h.symm

private theorem integral_sq_split (f : ℝ → ℝ) (u : ℝ) :
    (∫ x : ℝ, f (x ^ 2 + u)) = 2 * (∫ x in Ioi (0 : ℝ), f (x ^ 2 + u)) := by
  let F : ℝ → ℝ := fun x => f (x ^ 2 + u)
  change (∫ x : ℝ, F x) = 2 * (∫ x in Ioi (0 : ℝ), F x)
  calc
    (∫ x : ℝ, F x) = ∫ x : ℝ, F |x| := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change f (x ^ 2 + u) = f (|x| ^ 2 + u)
      rw [sq_abs]
    _ = _ := integral_comp_abs (f := F)

private theorem integral_sq_halfline (f : ℝ → ℝ) (u : ℝ) :
    2 * (∫ x in Ioi (0 : ℝ), f (x ^ 2 + u)) =
      ∫ t in Ioi (0 : ℝ), f (t + u) / Real.sqrt t := by
  let G : ℝ → ℝ := fun t => f (t + u) / Real.sqrt t
  calc
    2 * (∫ x in Ioi (0 : ℝ), f (x ^ 2 + u)) =
        ∫ x in Ioi (0 : ℝ), 2 * f (x ^ 2 + u) :=
      (integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) (2 : ℝ)
        (fun x => f (x ^ 2 + u))).symm
    _ = ∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • G (x ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx' : 0 < x := mem_Ioi.mp hx
      change 2 * f (x ^ 2 + u) = ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • G (x ^ (2 : ℝ))
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul]
      change 2 * f (x ^ 2 + u) = 2 * x * (f (x ^ 2 + u) / Real.sqrt (x ^ 2))
      rw [Real.sqrt_sq hx'.le, mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hx'.ne']
    _ = ∫ t in Ioi (0 : ℝ), G t :=
      integral_comp_rpow_Ioi_of_pos (g := G) (p := 2) zero_lt_two

/-- Splitting the even integrand at zero gives a factor of two. The substitution
`w = u + x²` on the positive half-line cancels it. -/
theorem integral_sq_eq_abel (f : ℝ → ℝ) (u : ℝ) :
    (∫ x : ℝ, f (x ^ 2 + u)) = abel f u :=
  (integral_sq_split f u).trans ((integral_sq_halfline f u).trans (abel_translate f u).symm)

end Bolza.SpectralTrace.AbelInversionHorocycle
