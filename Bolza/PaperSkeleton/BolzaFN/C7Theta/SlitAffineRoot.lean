/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineFactors
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineRoot

open Set Topology Complex
open SlitAffineDomain (domain ne_neg_I ne_I)
open SlitAffineFactors (first second third first_mem second_mem third_mem)

private def principal (z : ℂ) : ℂ := exp (log z / 2)

private theorem principal_sq {z : ℂ} (hz : z ≠ 0) : principal z ^ 2 = z := by
  rw [principal, pow_two, ← exp_add, show log z / 2 + log z / 2 = log z by ring, exp_log hz]

private theorem principal_continuousOn {f : ℂ → ℂ} (hf : ContinuousOn f domain)
    (hslit : MapsTo f domain slitPlane) : ContinuousOn (fun z => principal (f z)) domain :=
  continuous_exp.comp_continuousOn ((hf.clog (fun z hz => hslit hz)).div_const 2)

private def scale : ℂ := -(1 - I)

private theorem scale_ne : scale ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num [scale, Complex.sub_re, Complex.neg_re] at hre

/-- Pair the six branch marks along the three selected slits. The
quadratic factors from the finite poles restore the affine polynomial. -/
private theorem factor_product {z : ℂ} (hz : z ∈ domain) :
    first z * second z * third z * (z + I) ^ 2 * (z - I) ^ 2 =
      (z ^ 5 - z) * scale := by
  have hp : z + I ≠ 0 := fun h => ne_neg_I hz (eq_neg_of_add_eq_zero_left h)
  have hm : z - I ≠ 0 := sub_ne_zero.mpr (ne_I hz)
  calc
    _ = scale * z * ((z + 1) * (z - 1)) * ((z + I) * (z - I)) := by
      unfold first second third scale
      field_simp [hp, hm] <;> ring
    _ = _ := by
      rw [show (z + I) * (z - I) = z ^ 2 - I ^ 2 by ring, I_sq]
      unfold scale
      ring

/-- A continuous square root of the actual Bolza radicand over the slit
complement. Both signs give affine points of the original curve. -/
theorem exists_square_root :
    ∃ r : ℂ → ℂ, ContinuousOn r domain ∧
      ∀ z ∈ domain, r z ≠ 0 ∧ r z ^ 2 = z ^ 5 - z := by
  let r (z : ℂ) := principal (first z) * principal (second z) * principal (third z) *
    (z + I) * (z - I) / principal scale
  have hf : ContinuousOn first domain :=
    continuous_id.continuousOn.div (continuous_id.add continuous_const).continuousOn
      (fun z hz h => ne_neg_I hz (eq_neg_of_add_eq_zero_left h))
  have hs : ContinuousOn second domain := (continuous_const.sub continuous_id).continuousOn
  have ht : ContinuousOn third domain :=
    (continuous_const.mul (continuous_id.add continuous_const)).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn (fun z hz => sub_ne_zero.mpr (ne_I hz))
  have hcont : ContinuousOn r domain :=
    (((((principal_continuousOn hf (fun _ hz => first_mem hz)).mul
      (principal_continuousOn hs (fun _ hz => second_mem hz))).mul
      (principal_continuousOn ht (fun _ hz => third_mem hz))).mul
      (continuous_id.add continuous_const).continuousOn).mul
      (continuous_id.sub continuous_const).continuousOn).div_const _
  refine ⟨r, hcont, fun z hz => ⟨?_, ?_⟩⟩
  · apply div_ne_zero
    · exact mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) (exp_ne_zero _))
          (fun h => ne_neg_I hz (eq_neg_of_add_eq_zero_left h))) (sub_ne_zero.mpr (ne_I hz))
    · exact exp_ne_zero _
  · change (principal (first z) * principal (second z) * principal (third z) *
      (z + I) * (z - I) / principal scale) ^ 2 = _
    rw [div_pow]
    simp only [mul_pow, principal_sq (slitPlane_ne_zero (first_mem hz)),
      principal_sq (slitPlane_ne_zero (second_mem hz)), principal_sq (slitPlane_ne_zero (third_mem hz)),
      principal_sq scale_ne, factor_product hz, mul_div_cancel_right₀ _ scale_ne]

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitAffineRoot
