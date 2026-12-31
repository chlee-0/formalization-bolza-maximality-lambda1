/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseVarianceAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

namespace Bolza.KYBall.AreaResponseVarianceMoments

open MeasureTheory AreaResponseVarianceAlgebra
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {S : X → ℝ} {n : X → Triple}

def entry (S : X → ℝ) (n : X → Triple) (i j : Fin 3) (p : X) : ℝ :=
  S p ^ 2 * (n p i * n p j)

/-- The second moments of the coordinate functions in KY. -/
structure Moments (μ : Measure X) (S : X → ℝ) (n : X → Triple) : Prop where
  integrable : ∀ i j, Integrable (entry S n i j) μ
  covariance : ∀ i j, (∫ p, entry S n i j p ∂μ) =
    if i = j then (∫ p, S p ^ 2 ∂μ) / 3 else 0

private theorem weighted_dot_expand (q : Triple) (p : X) :
    S p ^ 2 * dot q (n p) ^ 2 =
      ∑ i, ∑ j, (q i * q j) * entry S n i j p := by
  simp only [dot, entry, Fin.sum_univ_three]
  ring

theorem integrable_weighted_dot (hm : Moments μ S n) (q : Triple) :
    Integrable (fun p => S p ^ 2 * dot q (n p) ^ 2) μ := by
  simp only [weighted_dot_expand]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (hm.integrable i j).const_mul (q i * q j)

theorem integral_weighted_dot (hm : Moments μ S n) (q : Triple) :
    (∫ p, S p ^ 2 * dot q (n p) ^ 2 ∂μ) = (AreaResponseVarianceAlgebra.sq q / 3) * ∫ p, S p ^ 2 ∂μ := by
  have hi (i : Fin 3) :
      Integrable (fun p => ∑ j, (q i * q j) * entry S n i j p) μ :=
    integrable_finsetSum _ fun j _ => (hm.integrable i j).const_mul (q i * q j)
  have hrow (i : Fin 3) :
      (∫ p, ∑ j, (q i * q j) * entry S n i j p ∂μ) =
        ∑ j, (q i * q j) * (if i = j then (∫ p, S p ^ 2 ∂μ) / 3 else 0) := by
    rw [integral_finsetSum _ (fun j _ => (hm.integrable i j).const_mul (q i * q j))]
    simp only [integral_const_mul, hm.covariance]
  simp only [weighted_dot_expand]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [hrow]
  let a := (∫ p, S p ^ 2 ∂μ) / 3
  have hdiag (i : Fin 3) :
      (∑ j : Fin 3, (q i * q j) * (if i = j then a else 0)) = q i ^ 2 * a := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, pow_two]
  change (∑ i : Fin 3, ∑ j : Fin 3, (q i * q j) * (if i = j then a else 0)) = _
  simp only [hdiag, ← Finset.sum_mul]
  change AreaResponseVarianceAlgebra.sq q * a = _
  dsimp only [a]
  ring

theorem integral_weighted_kernel (hm : Moments μ S n) (x y : Triple) :
    (∫ p, ∑ i, S p ^ 2 * kernelApply x y (n p) i ^ 2 ∂μ) =
      (2 * ((AreaResponseVarianceAlgebra.sq x + AreaResponseVarianceAlgebra.sq y) ^ 2 - AreaResponseVarianceAlgebra.sq (cross x y)) / 3) * ∫ p, S p ^ 2 ∂μ := by
  simp only [kernelApply]
  rw [integral_finsetSum _ (fun i _ => integrable_weighted_dot hm (kernel x y i))]
  simp only [integral_weighted_dot hm, div_eq_mul_inv, ← Finset.sum_mul, kernel_sq x y]

end Bolza.KYBall.AreaResponseVarianceMoments
