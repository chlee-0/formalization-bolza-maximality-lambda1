/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualInvariantMoments

/-! Binomial expansion of the one-dimensional moments for the residual bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinResidualAngularMoments

open MeasureTheory Set
open scoped BigOperators
open KleinResidualInvariantJets (radial angular)
open KleinResidualWedgeMoments (wedge integral_Ioo_pow)
open KleinResidualInvariantMoments (invariant_moment)

def angularCoeff (i j a b : ℕ) : ℝ :=
  (i.choose a : ℝ) * ((2 * j).choose b : ℝ) * (-1 : ℝ) ^ b

private theorem angular_expand (i j : ℕ) (t : ℝ) :
    (1 + t ^ 2) ^ i * t ^ (2 * j) * (1 - t ^ 2) ^ (2 * j) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (2 * j + 1),
        angularCoeff i j a b * t ^ (2 * (a + j + b)) := by
  rw [add_comm 1 (t ^ 2), sub_eq_add_neg, add_comm 1 (-(t ^ 2)), add_pow, add_pow,
    Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [one_pow, mul_one, ← neg_one_mul (t ^ 2), mul_pow, ← pow_mul, angularCoeff]
  rw [show 2 * (a + j + b) = 2 * a + 2 * j + 2 * b by omega, pow_add, pow_add]
  ring

/-- Exact moment as a finite sum in powers of the squared wedge slope. -/
theorem moment_eq_binomial {k : ℝ} (hk : 0 < k) (i j : ℕ) :
    (∫ p in wedge k, radial p ^ i * angular p ^ j) =
      k / ((2 : ℝ) * i + 8 * j + 2) *
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (2 * j + 1),
          angularCoeff i j a b * (k ^ 2) ^ (a + j + b) /
            ((2 : ℝ) * (↑a + ↑j + ↑b) + 1) := by
  have hInt (a b : ℕ) :
      IntegrableOn (fun t : ℝ => angularCoeff i j a b * t ^ (2 * (a + j + b))) (Ioo 0 k) := by
    have hC : Continuous (fun t : ℝ => angularCoeff i j a b * t ^ (2 * (a + j + b))) :=
      continuous_const.mul (continuous_id.pow _)
    exact (hC.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [invariant_moment hk]
  simp_rw [angular_expand]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hInt a b))]
  have hInner (a : ℕ) :
      (∫ t in Ioo 0 k, ∑ b ∈ Finset.range (2 * j + 1),
        angularCoeff i j a b * t ^ (2 * (a + j + b))) =
          ∑ b ∈ Finset.range (2 * j + 1),
            ∫ t in Ioo 0 k, angularCoeff i j a b * t ^ (2 * (a + j + b)) :=
    integral_finsetSum _ (fun b _ => hInt a b)
  simp_rw [hInner, integral_const_mul, integral_Ioo_pow hk.le]
  rw [mul_comm (k / _) _, ← mul_div_assoc]
  congr 1
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [pow_succ, pow_mul]
  push_cast
  ring

end Bolza.KYBall.KleinResidualAngularMoments

#print axioms Bolza.KYBall.KleinResidualAngularMoments.moment_eq_binomial
