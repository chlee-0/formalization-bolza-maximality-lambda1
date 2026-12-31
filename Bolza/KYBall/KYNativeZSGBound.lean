/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZSGLabels
import Bolza.KYBall.KYNativeZSGNormalization
import Bolza.KYBall.KYNativeZValueRowsNative

/-! The native weighted H¹ trial energy bound from the SG sum. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSGBound

open Filter GluedCurve MeasureTheory
open scoped Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry S_B)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonMarkedInterior (point)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYInverseSchwarzRows (squareInverse)
open Bolza.Ac0060KyNineIntegrands.Native (rawScale)
open ThinPartVertexGaussTensor (tensorIntegral)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "crd" => SphereGeneratorAction.coordinates
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- Weighted energy of the unit-mass native H¹ trial, given the checked
quadrature sums on the same marked comparison. -/
theorem energy_bound_of_sums (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c : ℝ} (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (u : Fin 3 → Reference.H1 G A)
    (hu : ∀ i, ∀ᵐ p ∂μ[G], Reference.value G A (u i) p = trial G F hc₀ hm₀ (i + 1) p)
    {a K : ℝ} (hCap : ∀ᵐ p ∂μ[G], Inputs.S G p ≤ K)
    (hUnit : ∀ i : Fin 3, (∫ p, (a * trial G F hc₀ hm₀ (i + 1) p) ^ 2 ∂μ[G]) = 1)
    (hS : S_B) (hScale : KYNativeZNineSums.Scale c) (hSums : KYNativeZNineClose.SevenSums c) :
    NativeTrialEnergyTransfer.trialEnergy G A (fun i => a • u i) < 1.7789 := by
  have hc := KYNativeZNineSums.three_le hScale
  have hGerm := KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart
  let mass := tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1
  have hMass := KYNativeZMassEndpoint.component_mass_tolerance_certified G F e H hH hc₀ hm₀ he 0
  rw [KYNativeZMassNative.component_integral G F e H hH hc he hζ₀ hStart
    (KYNativeZMassContinuity.continuousOn_mass hc) 0] at hMass
  have hPos : 0 < mass := by
    change |mass - 2.796507| ≤ 0.0000500272 at hMass
    linarith only [(abs_le.mp hMass).1]
  have hMassEq : (Real.sqrt mass) ^ 2 = mass := Real.sq_sqrt hPos.le
  have hn : 0 < rawScale G c :=
    inv_pos.mpr (mul_pos (by linarith only [hc]) (inv_pos.mpr (T3NativeWPUnits.scale_pos G)))
  have hField := KYNativeZN2CheckedSum.rawScale_tolerance G hS F e hScale hGerm
  have hBound := (KYNativeZNineClose.row_inequalities hSums
    (KYNativeZNineRowInputs.inputs_of_scale hScale) (Real.sqrt_pos.2 hPos) hn
    (by rw [hMassEq]; exact hMass) hField).2.1
  exact KYNativeZSGNormalization.normalized_energy_bound G A u (Real.sqrt_pos.2 hPos) hn
    (KYNativeZValueRowsNative.scale_eq G F hc₀ hm₀ e hCoord H hH he hc hζ₀ hStart hUnit hMassEq)
    (KYNativeZSGLabels.trialEnergy_eq_native G A F hc₀ hm₀ e hCoord H hH hc he hζ₀ hStart u hu hCap)
    hBound

end Bolza.KYBall.KYNativeZSGBound

#print axioms Bolza.KYBall.KYNativeZSGBound.energy_bound_of_sums
