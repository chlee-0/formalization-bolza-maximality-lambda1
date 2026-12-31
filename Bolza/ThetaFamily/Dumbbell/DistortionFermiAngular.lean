/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.DistortionFermiRadial
import Bolza.ThinPartHyperbolicDistance
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.DistortionFermiAngular

open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermi (Plane lift)
open ThinPartHyperbolicDistance
open ThinPartFermiPaths (hyperbolicSpeed)
open ThetaFamily.Dumbbell.DistortionFermiRadial (lift_rescale)

private theorem angular_speed (r t δ τ : ℝ) :
    hyperbolicSpeed (fermiPath 0 (r, t) (0, δ)) τ = Real.cosh r * |δ| := by
  rw [fermiPath_speed]
  change Real.sqrt ((0 : ℝ) * 0 + (1 * Real.cosh (r + τ * 0)) ^ 2 * δ * δ) = _
  rw [zero_mul, mul_zero, zero_add, add_zero, one_mul,
    show Real.cosh r ^ 2 * δ * δ = (Real.cosh r * δ) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos r)]

/-- Along a fixed-radius Fermi arc the native endpoint distance is
bounded by its constant-speed angular length. -/
theorem angular_dist_le (ell r θ η : ℝ) :
    dist (lift ell (r, θ)) (lift ell (r, η)) ≤ Real.cosh r * (|ell| * |θ - η|) := by
  let p : Plane := (r, ell * θ)
  let v : Plane := (0, ell * (η - θ))
  let G := fermiPath 0 p v
  have hG : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 G := (fermiPath_analytic 0 p v).of_le (by simp)
  have h0 : G 0 = lift ell (r, θ) := by
    rw [lift_rescale]
    simp only [G, fermiPath, zero_smul, add_zero, p, zero_vadd]
  have hpv : p + v = (r, ell * η) := by
    apply Prod.ext <;> simp [p, v, mul_sub] <;> ring
  have h1 : G 1 = lift ell (r, η) := by
    rw [lift_rescale]
    simp only [G, fermiPath, one_smul, hpv, zero_vadd]
  have hs (τ : ℝ) : speed G τ = Real.cosh r * (|ell| * |θ - η|) := by
    rw [← hyperbolicSpeed_eq_speed G hG τ]
    simpa only [G, p, v, abs_mul, abs_sub_comm η θ] using angular_speed r (ell * θ) (ell * (η - θ)) τ
  have h := dist_le_integral_speed G hG 0 1 zero_le_one
  simp only [h0, h1, hs, intervalIntegral.integral_const, sub_zero, one_smul] at h
  exact h

end Bolza.ThetaFamily.Dumbbell.DistortionFermiAngular
