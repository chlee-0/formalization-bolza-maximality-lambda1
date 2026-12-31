/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYFrobeniusClosedField
import Bolza.KYBall.SignedAlphaMarkedDiskMetric

/-! Read the native metric in the finite branch coordinate under the
marked inverse law. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMetric

open Complex Filter Topology GluedCurve CurveAtlas
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedDiskCoframe (diskMap)
open KYInverseSchwarzRows (squareInverse lowerRow lowerEuler)
open KYFrobeniusWronskian (lower_ne)
open scoped UpperHalfPlane

open private lower_fourth from Bolza.KYBall.KYFrobeniusClosedField

/-- The norm of the graph derivative cancels the factor four in the
Poincaré density. The inverse law refers to the actual marked chart. -/
theorem graph_density (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (side : Bool) (k : Kind) {C : ℝ} (hC : 0 < C) {ζ z m : ℂ}
    (hζ : ‖ζ‖ < 1) (hz : z ≠ 0) (hw : (z ^ 4).re < 1)
    (hq : diskMap G F e ζ ∈ (chart side k).source)
    (hAt : (chart side k : Space → ℂ) (diskMap G F e ζ) = z)
    (hm : HasDerivAt ((chart side k : Space → ℂ) ∘ diskMap G F e) m ζ)
    (he : squareInverse C ∘ ((chart side k : Space → ℂ) ∘ diskMap G F e) =ᶠ[𝓝 ζ]
      fun u : ℂ => u ^ 2) :
    G.rho side k ⟨diskMap G F e ζ, hq⟩ =
      1 / (C * ‖z‖ * ‖1 - z ^ 4‖ * ‖lowerEuler (z ^ 4)‖ ^ 4 * (1 - ‖ζ‖ ^ 2) ^ 2) := by
  let f := (chart side k : Space → ℂ) ∘ diskMap G F e
  have hv : f ζ = z := hAt
  have hW : (f ζ ^ 4).re < 1 := by rwa [hv]
  have hD := KYFrobeniusInverseDerivative.inverseBranch_derivative_sq hC.ne'
    hm.differentiableAt hW he
  rw [hm.deriv] at hD
  change m ^ 2 = 4 * (C : ℂ) * f ζ * lowerRow (f ζ ^ 4) ^ 4 at hD
  rw [hv, lower_fourth hw] at hD
  have hNorm := congrArg norm hD
  simp only [norm_pow, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos hC] at hNorm
  have hBase : 1 - z ^ 4 ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp only [sub_re, one_re, zero_re] at hRe
    linarith
  have hLower : lowerEuler (z ^ 4) ≠ 0 := by
    intro h
    apply pow_ne_zero 4 (lower_ne hw)
    rw [lower_fourth hw, h, zero_pow (by decide : (4 : ℕ) ≠ 0), mul_zero]
  have hGap : 0 < 1 - ‖ζ‖ ^ 2 := by
    have hs := pow_lt_pow_left₀ hζ (norm_nonneg ζ) (by decide : (2 : ℕ) ≠ 0)
    simpa only [one_pow] using sub_pos.mpr hs
  have hDen : C * ‖z‖ * ‖1 - z ^ 4‖ * ‖lowerEuler (z ^ 4)‖ ^ 4 * (1 - ‖ζ‖ ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hC.ne' (norm_ne_zero_iff.mpr hz))
      (norm_ne_zero_iff.mpr hBase)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hLower)))
      (pow_ne_zero _ hGap.ne')
  have hMetric := SignedAlphaMarkedDiskMetric.chart_metric_factor G F e hζ side k hq hm
  rw [normSq_eq_norm_sq, hNorm] at hMetric
  apply (eq_div_iff hDen).mpr
  calc
    _ = G.rho side k ⟨diskMap G F e ζ, hq⟩ *
        (4 * C * ‖z‖ * (‖1 - z ^ 4‖ * ‖lowerEuler (z ^ 4)‖ ^ 4)) *
        ((1 - ‖ζ‖ ^ 2) / 2) ^ 2 := by ring
    _ = 1 := hMetric

end Bolza.KYBall.KYNativeZMetric

#print axioms Bolza.KYBall.KYNativeZMetric.graph_density
