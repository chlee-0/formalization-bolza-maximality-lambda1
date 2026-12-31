/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualInvariantOperators
import Bolza.KYBall.KleinTrialMonomial

/-! The residual operators on the monomial basis of the invariant plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinResidualInvariantMonomials

open ThinPartFermi (Plane)
open KleinTrialMonomial (monomial derivative)
open KleinResidualInvariantOperators (partialS partialW invariantEuler invariantLaplacian)

theorem monomial_partialS (i j : ℕ) :
    partialS (monomial i j) = fun p => (i : ℝ) * monomial (i - 1) j p := by
  funext p
  simp [partialS, derivative]

theorem monomial_partialW (i j : ℕ) :
    partialW (monomial i j) = fun p => (j : ℝ) * monomial i (j - 1) p := by
  funext p
  simp [partialW, derivative]

private theorem monomial_differentiable (i j : ℕ) : Differentiable ℝ (monomial i j) := by
  unfold monomial
  fun_prop

private theorem partialS_const_mul (c : ℝ) (i j : ℕ) :
    partialS (fun p => c * monomial i j p) = fun p => c * partialS (monomial i j) p := by
  funext p
  unfold partialS
  rw [((monomial_differentiable i j p).hasFDerivAt.const_mul c).fderiv] <;> rfl

private theorem partialW_const_mul (c : ℝ) (i j : ℕ) :
    partialW (fun p => c * monomial i j p) = fun p => c * partialW (monomial i j) p := by
  funext p
  unfold partialW
  rw [((monomial_differentiable i j p).hasFDerivAt.const_mul c).fderiv] <;> rfl

theorem invariantEuler_monomial (i j : ℕ) (p : Plane) :
    invariantEuler (monomial i j) p = ((2 : ℝ) * i + 8 * j) * monomial i j p := by
  unfold invariantEuler
  rw [monomial_partialS, monomial_partialW]
  cases i <;> cases j <;> simp [monomial, pow_succ] <;> ring

theorem invariantLaplacian_monomial (i j : ℕ) (p : Plane) :
    invariantLaplacian (monomial i j) p =
      (4 * (i : ℝ) ^ 2 + 32 * i * j) * monomial (i - 1) j p +
      (4 * (j : ℝ) ^ 2 - 2 * j) * monomial (i + 3) (j - 1) p := by
  unfold invariantLaplacian
  rw [monomial_partialS, monomial_partialW, partialS_const_mul,
    partialW_const_mul, partialW_const_mul]
  simp only [monomial_partialS, monomial_partialW]
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp [monomial, pow_succ] <;> ring <;> simp

end Bolza.KYBall.KleinResidualInvariantMonomials

#print axioms Bolza.KYBall.KleinResidualInvariantMonomials.monomial_partialS
#print axioms Bolza.KYBall.KleinResidualInvariantMonomials.monomial_partialW
#print axioms Bolza.KYBall.KleinResidualInvariantMonomials.invariantEuler_monomial
#print axioms Bolza.KYBall.KleinResidualInvariantMonomials.invariantLaplacian_monomial
