/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeMarkedInverseCenter
import Bolza.KYBall.KYMarkedCenterPhase

/-! Normalize a genuine local inverse of the marked ramified chart
by its slope and the positive real ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZCenterNormalization

open Set Filter Topology GluedCurve
open scoped UpperHalfPlane ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark)
open NativeMarkedDiskCoframe (diskMap)
open NativeMarkedInverseCenter (diskMap_center)
open NativeMarkedInverseContinuation (diskMap_complex)
open KYInverseSchwarzRows (squareInverse)
open KYSquareInverseGerm (ramifiedInverse square_eq_of_ramified_schwarzian)
open KYMarkedCenterPhase (slope_sq_eq_normSq)

local notation "zeroChart" => CurveAtlas.chart false CurveAtlas.Kind.zero

/-- One fixed ramified chart provides the centered inverse germ with its
own positive normalization. -/
theorem exists_scale_of_ramified_inverse (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf₁ : deriv f 0 ≠ 0)
    (hfOdd : (fun u => f (-u)) =ᶠ[𝓝 (0 : ℂ)] fun u => -f u)
    (hRay : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∃ x : ℝ, 0 < x ∧ f (t : ℂ) ^ 2 = (x : ℂ))
    (hSchwarz : ∃ᶠ u in 𝓝[≠] (0 : ℂ),
      KYRatioSchwarzian.schwarzian f u = KYRatioSchwarzian.schwarzian ramifiedInverse u)
    (hInv : (fun ζ => f (zeroChart (diskMap G F e ζ))) =ᶠ[𝓝 (0 : ℂ)] id) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ ζ in 𝓝 (0 : ℂ), squareInverse C (zeroChart (diskMap G F e ζ) ^ 2) = ζ ^ 2 := by
  have hIn : (0 : ℂ) ∈ (zeroChart).target := by
    rw [CurveAtlas.chart_target]
    exact BranchChart.zero_in_domain
  have hAt : diskMap G F e 0 ∈ (zeroChart).source := by
    rw [diskMap_center G F e hc he]
    exact (zeroChart).map_target hIn
  let readout : ℂ → ℂ := zeroChart ∘ diskMap G F e
  have hZero : readout 0 = 0 := by
    change zeroChart (diskMap G F e 0) = 0
    rw [diskMap_center G F e hc he, (zeroChart).right_inv hIn]
  have hf₀ : f 0 = 0 := by
    have h := hInv.eq_of_nhds
    change f (readout 0) = 0 at h
    rwa [hZero] at h
  have hSlope := slope_sq_eq_normSq hf.differentiableAt.hasDerivAt hf₀ hRay
  let C : ℝ := (Complex.normSq (deriv f 0))⁻¹
  have hC : 0 < C := inv_pos.mpr ((Complex.normSq_pos).mpr hf₁)
  have hScale : deriv f 0 ^ 2 = (C : ℂ)⁻¹ := by
    rw [hSlope, show (C : ℂ) = ((Complex.normSq (deriv f 0) : ℝ) : ℂ)⁻¹ from
      Complex.ofReal_inv _, inv_inv]
  have hReadCont : ContinuousAt readout 0 :=
    ((zeroChart).continuousAt hAt).comp
      (diskMap_complex G F e (by norm_num : ‖(0 : ℂ)‖ < 1) he).continuousAt
  have hRead : Tendsto readout (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [hZero] using hReadCont.tendsto
  have hEq := (square_eq_of_ramified_schwarzian hf hf₁ hfOdd hSchwarz hScale).comp_tendsto hRead
  refine ⟨C, hC, ?_⟩
  filter_upwards [hInv, hEq] with ζ hζ hSq
  change f (readout ζ) = ζ at hζ
  change f (readout ζ) ^ 2 = squareInverse C (readout ζ ^ 2) at hSq
  exact hSq.symm.trans (congrArg (fun u : ℂ => u ^ 2) hζ)

end Bolza.KYBall.KYNativeZCenterNormalization

#print axioms Bolza.KYBall.KYNativeZCenterNormalization.exists_scale_of_ramified_inverse
