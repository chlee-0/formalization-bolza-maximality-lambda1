/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HyperbolicPolarIntegral
import Bolza.KYBall.HyperbolicRadialFlux
import Bolza.KYBall.HyperbolicRadialRayAverage
import Bolza.KYBall.RadialCutoffSupport

/-! Polar integration of the annular energy once its pointwise
pairing is expressed through the radial derivative. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.HyperbolicAnnularEnergy

open MeasureTheory Metric Real Set
open scoped ContDiff UpperHalfPlane
open RadialCoordinates (circleMean)
open HyperbolicRadialRayAverage (ray)
open SpectralTrace.EigenfunctionMultiplierDisk (upperCoordinates)

/-- Integrate the radial formula for the energy density over the unit
disk. Only the transition annulus of the test contributes. -/
theorem integral_eq_annular_flux (z : ℍ) {f energy : ℍ → ℝ}
    (hf : ContDiffOn ℝ 1 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet)
    (henergy : Continuous energy) {r ε : ℝ} (hr : 0 ≤ r)
    (hε : 0 < ε) (hend : r + ε ≤ 1)
    (hpair : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      energy (ray z θ s) =
        deriv (fun t => f (ray z θ t)) s * deriv (WeakRadialCutoff.cutoff r ε) s) :
    (∫ w in ball z 1, energy w) =
      ∫ s in r..r + ε, (2 * π * sinh s * deriv (circleMean z f) s) *
        deriv (WeakRadialCutoff.cutoff r ε) s := by
  let F := fun s => 2 * π * sinh s * deriv (circleMean z f) s
  have hF : Continuous F := (continuous_const.mul Real.continuous_sinh).mul
    (HyperbolicRadialFlux.circleMean_deriv_continuous z hf)
  rw [← RadialCutoffSupport.integral_eq_annulus F hF hr hε hend,
    HyperbolicPolarIntegral.integral_eq_radial_mean z henergy zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have he : circleMean z energy s = (2 * π)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π),
        deriv (fun t => f (ray z θ t)) s * deriv (WeakRadialCutoff.cutoff r ε) s := by
    change (2 * π)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * π), energy (ray z θ s)) = _
    congr 1
    exact intervalIntegral.integral_congr fun θ _ => hpair s hs θ
  change 2 * π * sinh s * circleMean z energy s =
    F s * deriv (WeakRadialCutoff.cutoff r ε) s
  rw [he, intervalIntegral.integral_mul_const]
  dsimp only [F]
  rw [HyperbolicRadialRayAverage.weighted_circleMean_deriv_eq_ray_integral z hf]
  field_simp [Real.pi_ne_zero] <;> ring

end Bolza.KYBall.HyperbolicAnnularEnergy

#print axioms Bolza.KYBall.HyperbolicAnnularEnergy.integral_eq_annular_flux
