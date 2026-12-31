/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualQuadraticMoments

/-!
# Angular recurrence for the KY residual wedge moments

The recurrence follows the residual calculation.
The wedge identities connect it to the monomial integration of the polynomial moments.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinResidualRecurrence

open MeasureTheory Set
open KleinOctagonSquare (chi)
open KleinResidualInvariantMoments (invariant_moment)
open KleinResidualQuadraticMoments (eval M integral_eq_chi_mul_eval)
open KleinResidualWedgeMoments (integral_Ioo_pow)

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

private def angularKernel (i j k : ℕ) (t : ℝ) : ℝ :=
  (1 + t ^ 2) ^ i * t ^ (2 * (j + k)) * (1 - t ^ 2) ^ (2 * j)

/-- The angular moment with the common factor `chi` removed. -/
def angularIntegral (i j k : ℕ) : ℝ :=
  (∫ t in Ioo 0 chi, angularKernel i j k t) / chi

private theorem angularKernel_integrable (i j k : ℕ) :
    IntegrableOn (angularKernel i j k) (Ioo 0 chi) := by
  have h : Continuous (angularKernel i j k) := by
    unfold angularKernel
    fun_prop
  exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem angBase (k : ℕ) :
    angularIntegral 0 0 k = (chi ^ 2) ^ k / ((2 : ℝ) * k + 1) := by
  simp only [angularIntegral, angularKernel, Nat.mul_zero, pow_zero, one_mul, mul_one,
    Nat.zero_add]
  rw [integral_Ioo_pow chi_pos.le, pow_succ, div_right_comm,
    mul_div_cancel_right₀ _ chi_pos.ne', pow_mul] <;>
    simp only [Nat.cast_mul, Nat.cast_ofNat]

private theorem angularKernel_succI (i j k : ℕ) (t : ℝ) :
    angularKernel (i + 1) j k t = angularKernel i j k t + angularKernel i j (k + 1) t := by
  simp only [angularKernel, pow_succ (1 + t ^ 2) i, Nat.mul_add, Nat.mul_one, pow_add]
  ring

theorem angSuccI (i j k : ℕ) :
    angularIntegral (i + 1) j k = angularIntegral i j k + angularIntegral i j (k + 1) := by
  unfold angularIntegral
  calc
    (∫ t in Ioo 0 chi, angularKernel (i + 1) j k t) / chi =
        (∫ t in Ioo 0 chi, angularKernel i j k t + angularKernel i j (k + 1) t) / chi := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo (fun t _ => angularKernel_succI i j k t)
    _ = _ := by
      rw [integral_add (angularKernel_integrable i j k) (angularKernel_integrable i j (k + 1)),
        add_div]

private theorem angularKernel_succJ (j k : ℕ) (t : ℝ) :
    angularKernel 0 (j + 1) k t =
      angularKernel 0 j (k + 1) t - 2 * angularKernel 0 j (k + 2) t +
        angularKernel 0 j (k + 3) t := by
  simp only [angularKernel, pow_zero, one_mul, Nat.mul_add, Nat.mul_one, pow_add]
  ring

theorem angSuccJ (j k : ℕ) :
    angularIntegral 0 (j + 1) k =
      angularIntegral 0 j (k + 1) - 2 * angularIntegral 0 j (k + 2) +
        angularIntegral 0 j (k + 3) := by
  have h₁ := angularKernel_integrable 0 j (k + 1)
  have h₂ := (angularKernel_integrable 0 j (k + 2)).const_mul (2 : ℝ)
  have h₃ := angularKernel_integrable 0 j (k + 3)
  have h₁₂ : IntegrableOn
      (fun t => angularKernel 0 j (k + 1) t - 2 * angularKernel 0 j (k + 2) t)
      (Ioo 0 chi) := h₁.sub h₂
  unfold angularIntegral
  calc
    (∫ t in Ioo 0 chi, angularKernel 0 (j + 1) k t) / chi =
        (∫ t in Ioo 0 chi, angularKernel 0 j (k + 1) t - 2 * angularKernel 0 j (k + 2) t +
          angularKernel 0 j (k + 3) t) / chi := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo (fun t _ => angularKernel_succJ j k t)
    _ = _ := by
      rw [integral_add h₁₂ h₃, integral_sub h₁ h₂, integral_const_mul, add_div, sub_div,
        mul_div_assoc]

/-- Divide out the common slope and the radial power integral. -/
theorem moment_eq_angular (i j : ℕ) :
    eval (M i j) = angularIntegral i j 0 / ((2 : ℝ) * i + 8 * j + 2) := by
  simp only [angularIntegral, angularKernel, Nat.add_zero]
  rw [div_right_comm, eq_div_iff chi_pos.ne', mul_comm (eval (M i j)) chi]
  exact (integral_eq_chi_mul_eval i j).symm.trans (invariant_moment chi_pos i j)

end Bolza.KYBall.KleinResidualRecurrence
