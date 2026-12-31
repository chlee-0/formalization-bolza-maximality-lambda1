/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZCenterOdd
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Oddness passes from the actual marked readout to its regular analytic inverse. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZInverseOdd

open Filter Set Topology GluedCurve
open scoped UpperHalfPlane ContDiff Manifold
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark)
open NativeMarkedDiskCoframe (diskMap)
open NativeMarkedInverseCenter (diskMap_center)
open NativeMarkedInverseContinuation (diskMap_complex)
open R2CCyclicCoverIdentification (betaC)
open R2EOctagonBelyiSide.Action (pTriangle)
open OctagonMarkedDeveloping (beta_projection)
open ThinPartCayleySchwarz (fromDisk)

local notation "zeroChart" => CurveAtlas.chart false CurveAtlas.Kind.zero

theorem centered_inverse_data (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf₁ : deriv f 0 ≠ 0)
    (hInv : (fun ζ => f (zeroChart (diskMap G F e ζ))) =ᶠ[𝓝 (0 : ℂ)] id) :
    f 0 = 0 ∧ (fun u => zeroChart (diskMap G F e (f u))) =ᶠ[𝓝 (0 : ℂ)] id := by
  let g : ℂ → ℂ := zeroChart ∘ diskMap G F e
  have hIn : (0 : ℂ) ∈ (zeroChart).target := by
    rw [CurveAtlas.chart_target]
    exact BranchChart.zero_in_domain
  have hg₀ : g 0 = 0 := by
    change zeroChart (diskMap G F e 0) = 0
    rw [diskMap_center G F e hc he, (zeroChart).right_inv hIn]
  have hf₀ : f 0 = 0 := by
    have h : f (g 0) = 0 := hInv.eq_of_nhds
    rwa [hg₀] at h
  have hSource : diskMap G F e 0 ∈ (zeroChart).source := by
    rw [diskMap_center G F e hc he]
    exact (zeroChart).map_target hIn
  have hg : Tendsto g (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hCont : ContinuousAt g 0 := ((zeroChart).continuousAt hSource).comp
      (diskMap_complex G F e (show ‖(0 : ℂ)‖ < 1 by norm_num) he).continuousAt
    simpa only [hg₀] using hCont.tendsto
  have hfT : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [hf₀] using hf.continuousAt.tendsto
  let v := hf.hasStrictDerivAt.localInverse _ _ _ hf₁
  have hL : ∀ᶠ u in 𝓝 (0 : ℂ), v (f u) = u := hf.hasStrictDerivAt.eventually_left_inverse hf₁
  have hv : g =ᶠ[𝓝 (0 : ℂ)] v := by
    filter_upwards [hg.eventually hL, hInv] with u hvg hfg
    change v (f (g u)) = g u at hvg
    change f (g u) = u at hfg
    rw [hfg] at hvg
    exact hvg.symm
  exact ⟨hf₀, (hv.comp_tendsto hfT).trans hL⟩

theorem odd_of_marked_inverse (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf₁ : deriv f 0 ≠ 0)
    (hInv : (fun ζ => f (zeroChart (diskMap G F e ζ))) =ᶠ[𝓝 (0 : ℂ)] id) :
    (fun u => f (-u)) =ᶠ[𝓝 (0 : ℂ)] fun u => -f u := by
  let g : ℂ → ℂ := zeroChart ∘ diskMap G F e
  obtain ⟨hf₀, hR⟩ := centered_inverse_data G F e hc he hf hf₁ hInv
  have hfT : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [hf₀] using hf.continuousAt.tendsto
  have hNeg : Tendsto (fun u : ℂ => -u) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt.tendsto :
      Tendsto (fun u : ℂ => -u) (𝓝 (0 : ℂ)) (𝓝 (-(0 : ℂ))))
  have hOdd : (fun ζ => g (-ζ)) =ᶠ[𝓝 (0 : ℂ)] fun ζ => -g ζ :=
    KYNativeZCenterOdd.marked_center_odd G F e hc he
  filter_upwards [hR, hOdd.comp_tendsto hfT, hInv.comp_tendsto (hNeg.comp hfT)] with u hgf hgo hfo
  change g (f u) = u at hgf
  change g (-f u) = -g (f u) at hgo
  change f (g (-f u)) = -f u at hfo
  rwa [hgo, hgf] at hfo

/-- The actual marked local inverse lifts the eighth-power ramified
parameter to the normalized coarse triangle quotient. -/
theorem coarse_value_of_marked_inverse (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf₁ : deriv f 0 ≠ 0)
    (hInv : (fun ζ => f (zeroChart (diskMap G F e ζ))) =ᶠ[𝓝 (0 : ℂ)] id) :
    (fun u => N.map (pTriangle (e (fromDisk UpperHalfPlane.I (f u))))) =ᶠ[𝓝 (0 : ℂ)]
      fun u => ((u ^ 8 : ℂ) : OnePoint ℂ) := by
  obtain ⟨hf₀, hR⟩ := centered_inverse_data G F e hc he hf hf₁ hInv
  have hIn : (0 : ℂ) ∈ (zeroChart).target := by
    rw [CurveAtlas.chart_target]
    exact BranchChart.zero_in_domain
  have hAt : diskMap G F e 0 ∈ (zeroChart).source := by
    rw [diskMap_center G F e hc he]
    exact (zeroChart).map_target hIn
  have hF : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [hf₀] using hf.continuousAt.tendsto
  have hDisc := (diskMap_complex G F e (show ‖(0 : ℂ)‖ < 1 by norm_num) he).continuousAt
  filter_upwards [hR, hF.eventually (hDisc.eventually ((zeroChart).open_source.mem_nhds hAt))]
    with u hu hSrc
  let p := diskMap G F e (f u)
  change zeroChart p = u at hu
  have hParam : u ∈ CurveAtlas.parameters .zero := by
    have h := (zeroChart).map_source hSrc
    rwa [hu, CurveAtlas.chart_target] at h
  have hBranch := BranchProjection.zero_branch_parameter u hParam
  have hp : (zeroChart).symm u = p := by rw [← hu, (zeroChart).left_inv hSrc]
  rw [hp] at hBranch
  have hBeta : betaC p = ((u ^ 8 : ℂ) : OnePoint ℂ) := by
    unfold betaC
    rw [Function.comp_apply, hBranch, OnePoint.map_some, ← pow_mul]
  change N.map (pTriangle (e (fromDisk UpperHalfPlane.I (f u)))) = _
  rw [← beta_projection G F]
  exact hBeta

end Bolza.KYBall.KYNativeZInverseOdd

#print axioms Bolza.KYBall.KYNativeZInverseOdd.odd_of_marked_inverse

#print axioms Bolza.KYBall.KYNativeZInverseOdd.coarse_value_of_marked_inverse
