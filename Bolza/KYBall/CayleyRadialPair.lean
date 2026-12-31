/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EuclideanRadialPair
import Bolza.KYBall.RadialCoordinates

/-! Conversion of the Euclidean radial energy pairing to hyperbolic
radial derivatives in the Cayley disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.CayleyRadialPair

open Complex Filter
open scoped Topology
open RadialCoordinates (diskRadius diskRadiusDeriv radius_pos
  hasDerivAt_radius radius_jacobian radius_flux_factor)

private theorem scale_factor {r θ : ℝ} (hr : 0 < r) :
    WPDiskMeanValue.density (circleMap (0 : ℂ) (diskRadius r) θ) *
        diskRadiusDeriv r ^ 2 = 1 := by
  have ht := radius_pos hr
  have hnorm : ‖circleMap (0 : ℂ) (diskRadius r) θ‖ = diskRadius r := by
    rw [norm_circleMap_zero, abs_of_pos ht]
  have hscale1 : WPDiskMeanValue.density (circleMap (0 : ℂ) (diskRadius r) θ) *
      diskRadius r * diskRadiusDeriv r = Real.sinh r := by
    simpa only [WPDiskMeanValue.density, hnorm] using radius_jacobian r
  apply mul_left_cancel₀ ht.ne'
  calc
    _ = (WPDiskMeanValue.density (circleMap (0 : ℂ) (diskRadius r) θ) *
        diskRadius r * diskRadiusDeriv r) * diskRadiusDeriv r := by ring
    _ = _ := by rw [hscale1, radius_flux_factor, mul_one]

private theorem weighted_product (a b R d ρ : ℝ) (h : ρ * d ^ 2 = 1) :
    2 * a * R * b = ρ * (b * d) * (a * (2 * R * d)) := by
  calc
    _ = (2 * a * R * b) * (ρ * d ^ 2) := by rw [h, mul_one]
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
private theorem ray_deriv {F : ℂ → ℝ} {r θ : ℝ}
    (hF : DifferentiableAt ℝ F (circleMap 0 (diskRadius r) θ)) :
    deriv (fun s => F (circleMap 0 (diskRadius s) θ)) r =
      deriv (fun t => F (circleMap 0 t θ)) (diskRadius r) * diskRadiusDeriv r := by
  let c : ℝ → ℂ := fun t => circleMap (0 : ℂ) t θ
  let g : ℝ → ℝ := F ∘ c
  have hc : DifferentiableAt ℝ c (diskRadius r) :=
    (TauCeti.hasDerivAt_circleMap_radius 0 (diskRadius r) θ).differentiableAt
  change DifferentiableAt ℝ F (c (diskRadius r)) at hF
  have hg : DifferentiableAt ℝ g (diskRadius r) := hF.comp (diskRadius r) hc
  have hR : DifferentiableAt ℝ diskRadius r := (hasDerivAt_radius r).differentiableAt
  change deriv (g ∘ diskRadius) r = deriv g (diskRadius r) * diskRadiusDeriv r
  rw [deriv_comp r hg hR, (hasDerivAt_radius r).deriv]

set_option maxHeartbeats 4000000 in
private theorem profile_deriv {q τ : ℝ → ℝ} {r : ℝ}
    (hq : DifferentiableAt ℝ q (diskRadius r ^ 2))
    (hprofile : (fun s => q (diskRadius s ^ 2)) =ᶠ[𝓝 r] τ) :
    deriv τ r = deriv q (diskRadius r ^ 2) * (2 * diskRadius r * diskRadiusDeriv r) := by
  let p : ℝ → ℝ := fun s => diskRadius s ^ 2
  have hs := (hasDerivAt_radius r).pow 2
  change HasDerivAt p (2 * diskRadius r ^ (2 - 1 : ℕ) * diskRadiusDeriv r) r at hs
  rw [show (2 - 1 : ℕ) = 1 by decide, pow_one] at hs
  change (q ∘ p) =ᶠ[𝓝 r] τ at hprofile
  change DifferentiableAt ℝ q (p r) at hq
  rw [← hprofile.deriv_eq, deriv_comp r hq hs.differentiableAt, hs.deriv]

/-- The Euclidean pairing at the Cayley ray point is its hyperbolic
radial pairing multiplied by the area density. The same radial
profile is expressed in squared disk radius and hyperbolic radius. -/
theorem pairing_cayley_radial {F : ℂ → ℝ} {q τ : ℝ → ℝ} {r θ : ℝ}
    (hr : 0 < r) (hF : DifferentiableAt ℝ F (circleMap 0 (diskRadius r) θ))
    (hq : DifferentiableAt ℝ q (diskRadius r ^ 2))
    (hprofile : (fun s => q (diskRadius s ^ 2)) =ᶠ[𝓝 r] τ) :
    EuclideanRadialPair.pairing F (q ∘ normSq) (circleMap 0 (diskRadius r) θ) =
      WPDiskMeanValue.density (circleMap 0 (diskRadius r) θ) *
        deriv (fun s => F (circleMap 0 (diskRadius s) θ)) r * deriv τ r := by
  rw [EuclideanRadialPair.pairing_circleMap hF hq.hasDerivAt,
    ray_deriv hF, profile_deriv hq hprofile]
  exact weighted_product _ _ _ _ _ (scale_factor (θ := θ) hr)

end Bolza.KYBall.CayleyRadialPair

#print axioms Bolza.KYBall.CayleyRadialPair.pairing_cayley_radial
