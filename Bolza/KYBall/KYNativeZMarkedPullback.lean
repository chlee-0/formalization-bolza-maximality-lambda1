/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZOrdinaryGerms
import Bolza.KYBall.KYCoarseSchwarzianPullback

/-! Attach the coarse potential to the exact native marked inverse. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMarkedPullback

open Filter Set Topology
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark)
open KYNativeZMarkedScale (markedInverse)
open KYRatioSchwarzian (schwarzian)
open KYCoarsePotential (ordinary potential)
open KYCoarsePoleValues (model)

theorem eventually_formula_of_coarse (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    (hc : CenterMark F) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (hCoarse : ∀ w ∈ ordinary, potential N w = model w) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      schwarzian (markedInverse G F e hc he) u = 24 * u ^ 6 / (1 - u ^ 8) ^ 2 := by
  filter_upwards [KYNativeZOrdinaryGerms.eventually_regular G F e hc he]
    with u hu
  obtain ⟨h₀, h₁, ha, hd, hDisk, hProj⟩ := hu
  have hP₀ : u ^ 8 ≠ (0 : ℂ) := pow_ne_zero _ h₀
  have hP₁ : u ^ 8 ≠ (1 : ℂ) := (sub_ne_zero.mp h₁).symm
  have ho : u ^ 8 ∈ ordinary := by
    simp [ordinary, branchValues, hP₀, hP₁, OnePoint.coe_ne_infty]
  exact KYCoarseSchwarzianPullback.disk_of_coarse_formula G F UpperHalfPlane.I h₀ h₁ ha hd hDisk
    hProj (hCoarse _ ho)

end Bolza.KYBall.KYNativeZMarkedPullback

#print axioms Bolza.KYBall.KYNativeZMarkedPullback.eventually_formula_of_coarse
