/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartConformalLaplacian

/-! Derivatives of the individual trial monomials in Klein coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinTrialMonomial

open ThinPartFermi (Plane)
open ThinPartConformalLaplacian (flatLaplacian)

/-- A monomial in the unscaled Cartesian Klein coordinates. -/
def monomial (i j : ℕ) (p : Plane) : ℝ := p.1 ^ i * p.2 ^ j

private def hasDerivative (i j : ℕ) (p : Plane) :=
  ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow i).mul
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow j)

/-- The first differential, valid also when either exponent is zero. -/
theorem derivative (i j : ℕ) (p v : Plane) :
    fderiv ℝ (monomial i j) p v =
      (i : ℝ) * monomial (i - 1) j p * v.1 + (j : ℝ) * monomial i (j - 1) p * v.2 := by
  have h := hasDerivative i j p
  change HasFDerivAt (monomial i j) _ p at h
  rw [h.fderiv]
  simp only [IsAddApply.add_apply, smul_apply, smul_eq_mul]
  rw [show (ContinuousLinearMap.fst ℝ ℝ ℝ) v = v.1 from rfl,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) v = v.2 from rfl]
  unfold monomial
  ring

/-- Euler differentiation multiplies a monomial by its total degree. -/
theorem euler_monomial (i j : ℕ) (p : Plane) :
    fderiv ℝ (monomial i j) p p = ((i : ℝ) + j) * monomial i j p := by
  rw [derivative]
  cases i <;> cases j <;> simp [monomial, pow_succ] <;> ring

/-- The flat Laplacian with the nonnegative sign convention. -/
theorem flatLaplacian_monomial (i j : ℕ) (p : Plane) :
    flatLaplacian (monomial i j) p =
      -((i : ℝ) * ((i - 1 : ℕ) : ℝ) * monomial (i - 1 - 1) j p +
        (j : ℝ) * ((j - 1 : ℕ) : ℝ) * monomial i (j - 1 - 1) p) := by
  have hx : (fun z : Plane => fderiv ℝ (monomial i j) z (1, 0)) =
      fun z => (i : ℝ) * monomial (i - 1) j z := by
    funext z
    simp [derivative]
  have hy : (fun z : Plane => fderiv ℝ (monomial i j) z (0, 1)) =
      fun z => (j : ℝ) * monomial i (j - 1) z := by
    funext z
    simp [derivative]
  have hx' : DifferentiableAt ℝ (monomial (i - 1) j) p :=
    (hasDerivative (i - 1) j p).differentiableAt
  have hy' : DifferentiableAt ℝ (monomial i (j - 1)) p :=
    (hasDerivative i (j - 1) p).differentiableAt
  unfold flatLaplacian
  rw [hx, hy, (hx'.hasFDerivAt.const_mul (i : ℝ)).fderiv,
    (hy'.hasFDerivAt.const_mul (j : ℝ)).fderiv]
  simp only [IsSMulApply.smul_apply, smul_eq_mul, derivative,
    mul_one, mul_zero, add_zero, zero_add]
  ring

end Bolza.KYBall.KleinTrialMonomial

#print axioms Bolza.KYBall.KleinTrialMonomial.derivative
#print axioms Bolza.KYBall.KleinTrialMonomial.euler_monomial
#print axioms Bolza.KYBall.KleinTrialMonomial.flatLaplacian_monomial
