/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinTrialLaplacian
import Bolza.KYBall.OctagonResidualTrial

/-! First and second derivatives of the two exact side-normal invariants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace Bolza.KYBall.KleinResidualInvariantJets

open ThinPartFermi (Plane)
open ThinPartConformalLaplacian (flatLaplacian)
open OctagonResidualTrial (radiusSq omega)

/-- The radial invariant in the normalized side plane. -/
def radial (p : Plane) : ℝ := radiusSq p.1 p.2

/-- The degree-eight invariant in the normalized side plane. -/
def angular (p : Plane) : ℝ := omega p.1 p.2

theorem radial_fderiv (p v : Plane) :
    fderiv ℝ radial p v = 2 * p.1 * v.1 + 2 * p.2 * v.2 := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hd : HasFDerivAt radial _ p := (hx.pow 2).add (hy.pow 2)
  rw [hd.fderiv]
  simp [smul_eq_mul] <;> ring

theorem angular_fderiv (p v : Plane) :
    fderiv ℝ angular p v =
      (2 * p.1 * p.2 ^ 2 * (p.1 ^ 2 - p.2 ^ 2) * (3 * p.1 ^ 2 - p.2 ^ 2)) * v.1 +
      (2 * p.2 * p.1 ^ 2 * (p.1 ^ 2 - p.2 ^ 2) * (p.1 ^ 2 - 3 * p.2 ^ 2)) * v.2 := by
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2
  have hd : HasFDerivAt angular _ p := (hx.mul hy).mul ((hx.sub hy).pow 2)
  rw [hd.fderiv]
  simp [smul_eq_mul] <;> ring

theorem radial_flatLaplacian (p : Plane) : flatLaplacian radial p = -4 := by
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 : ℝ)
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (2 : ℝ)
  unfold flatLaplacian
  simp only [radial_fderiv, mul_one, mul_zero, add_zero, zero_add]
  rw [hx.fderiv, hy.fderiv]
  norm_num [smul_eq_mul]

theorem angular_flatLaplacian (p : Plane) :
    flatLaplacian angular p = -2 * radial p ^ 3 := by
  let x : Plane → ℝ := Prod.fst
  let y : Plane → ℝ := Prod.snd
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hx₂ := hx.pow 2
  have hy₂ := hy.pow 2
  have hd := hx₂.sub hy₂
  have hxx : HasFDerivAt
      (fun q => 2 * x q * y q ^ 2 * (x q ^ 2 - y q ^ 2) * (3 * x q ^ 2 - y q ^ 2)) _ p :=
    (((hx.const_mul 2).mul hy₂).mul hd).mul ((hx₂.const_mul 3).sub hy₂)
  have hyy : HasFDerivAt
      (fun q => 2 * y q * x q ^ 2 * (x q ^ 2 - y q ^ 2) * (x q ^ 2 - 3 * y q ^ 2)) _ p :=
    (((hy.const_mul 2).mul hx₂).mul hd).mul (hx₂.sub (hy₂.const_mul 3))
  unfold flatLaplacian
  simp only [angular_fderiv, mul_one, mul_zero, add_zero, zero_add]
  rw [hxx.fderiv, hyy.fderiv]
  simp [radial, radiusSq, x, y, smul_eq_mul] <;> ring

/-- The quadratic products of the two gradients in side-normal coordinates.
The mixed product has the coefficient used by the compact moment certificate. -/
theorem gradient_products (p : Plane) :
    (fderiv ℝ radial p (1,0)) ^ 2 + (fderiv ℝ radial p (0,1)) ^ 2 = 4 * radial p ∧
    fderiv ℝ radial p (1,0) * fderiv ℝ angular p (1,0) +
      fderiv ℝ radial p (0,1) * fderiv ℝ angular p (0,1) = 16 * angular p ∧
    (fderiv ℝ angular p (1,0)) ^ 2 + (fderiv ℝ angular p (0,1)) ^ 2 =
      4 * angular p * radial p ^ 3 := by
  simp only [radial_fderiv, angular_fderiv, radial, angular, radiusSq, omega,
    mul_one, mul_zero, add_zero, zero_add]
  constructor
  · ring
  · constructor <;> ring

end Bolza.KYBall.KleinResidualInvariantJets

#print axioms Bolza.KYBall.KleinResidualInvariantJets.radial_fderiv
#print axioms Bolza.KYBall.KleinResidualInvariantJets.angular_fderiv
#print axioms Bolza.KYBall.KleinResidualInvariantJets.radial_flatLaplacian
#print axioms Bolza.KYBall.KleinResidualInvariantJets.angular_flatLaplacian
#print axioms Bolza.KYBall.KleinResidualInvariantJets.gradient_products
