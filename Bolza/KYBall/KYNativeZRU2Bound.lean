/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZRU2NativeIntegral
import Bolza.KYBall.KYNativeZRU2Algebra
import Bolza.KYBall.KYNativeZValueRowsNative

/-! The native H¹ corrector energy bound from the RU2 sum. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZRU2Bound

open Filter GluedCurve MeasureTheory
open scoped ContDiff Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonMarkedInterior (point)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYInverseSchwarzRows (squareInverse)
open NativeFrameRemainingBounds (trialCorrector)
open ThinPartVertexGaussTensor (tensorIntegral)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "crd" => SphereGeneratorAction.coordinates
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- Each normalized corrector has the RU2 upper bound on the same marked comparison. -/
theorem energy_bound_of_sums (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c : ℝ} (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    {a : ℝ}
    (hUnit : ∀ i : Fin 3, (∫ p, (a * trial G F hc₀ hm₀ (i + 1) p) ^ 2 ∂μ[G]) = 1)
    (hScale : KYNativeZNineSums.Scale c) (hSums : KYNativeZNineClose.SevenSums c) (i : Fin 3) :
    let t := fun j : Fin 3 => trial G F hc₀ hm₀ (j + 1)
    ∀ (ha : ∀ j, ContMDiff P IR 1 (fun p => a * t j p)),
      let v : Reference.H1 G A := trialCorrector (fun j p => a * t j p) ha i
      Reference.energy G A v v < 2.7789 := by
  intro t ha
  have hc := KYNativeZNineSums.three_le hScale
  let mass := tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1
  have hMass := KYNativeZMassEndpoint.component_mass_tolerance_certified G F e H hH hc₀ hm₀ he 0
  rw [KYNativeZMassNative.component_integral G F e H hH hc he hζ₀ hStart
    (KYNativeZMassContinuity.continuousOn_mass hc) 0] at hMass
  have hPos : 0 < mass := by
    change |mass - 2.796507| ≤ 0.0000500272 at hMass
    linarith only [(abs_le.mp hMass).1]
  have hMassEq : (Real.sqrt mass) ^ 2 = mass := Real.sq_sqrt hPos.le
  have hRows := KYNativeZNineClose.seven_integrals hSums
    (KYNativeZNineRowInputs.inputs_of_scale hScale)
  have hBound := (KYNativeZRowArithmetic.square_rows (m := Real.sqrt mass)
    (by rw [hMassEq]; exact hMass) hRows.2.2.2.2.1 hRows.2.2.2.2.2.1).2.2
  exact KYNativeZRU2Algebra.normalized_energy_bound G A t
    (fun j => NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (j + 1)) ha i
    (KYNativeZValueRowsNative.scale_eq G F hc₀ hm₀ e hCoord H hH he hc hζ₀ hStart hUnit hMassEq)
    (KYNativeZRU2NativeIntegral.corrector_energy_eq_ru2 G A F hc₀ hm₀ e hCoord H hH hc he hζ₀ hStart i)
    hBound

end Bolza.KYBall.KYNativeZRU2Bound

#print axioms Bolza.KYBall.KYNativeZRU2Bound.energy_bound_of_sums
