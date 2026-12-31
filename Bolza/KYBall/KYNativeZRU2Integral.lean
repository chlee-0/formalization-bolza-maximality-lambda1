/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNativeRU2
import Bolza.KYBall.KYNativeZCorrectorEnergy
import Bolza.KYBall.KYNativeZDerivativeRealContinuity
import Bolza.KYBall.KYNativeZTotalQuadrature

/-! The RU2 quadrature integral on the native H¹ trial correctors. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZRU2Integral

open GluedCurve MeasureTheory Set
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
open KYNativeZNativeRU2 (corrector ru2Density ru2_pullback)
open KYNativeZTrialGradientEnergy (gradientSquare)
open NativeFrameRemainingBounds (trialCorrector)
open ThinPartVertexGaussTensor (tensorIntegral)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "Plane" => ThinPartFermi.Plane
local notation "Label" => ThinPartCoordinateChambers.Label
local notation "crd" => SphereGeneratorAction.coordinates
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)


/-- The native RU2 integral gives the mean of the three unnormalized
corrector energies, given the sheet and chamber symmetries of the density. -/
theorem mean_corrector_energy_eq (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c : ℝ} (hc : 3 ≤ c) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (hDeck : ∀ p ∈ ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain,
      ru2Density G F hc₀ hm₀ (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm p)) =
        ru2Density G F hc₀ hm₀ ((sheet).symm p))
    (hLabels : ∀ a : Label, ∃ D : Space ≃ₜ Space,
      (∀ p, crd (D p) = ThinPartCoordinateChambers.motion a (crd p)) ∧
      MeasurePreserving (D : Space → Space) μ[G] μ[G] ∧
      ∀ p, crd p ∈ ThinPartCoordinateChambers.regular →
        ru2Density G F hc₀ hm₀ (D p) = ru2Density G F hc₀ hm₀ p) :
    let t := fun i : Fin 3 => trial G F hc₀ hm₀ (i + 1)
    let ht := fun i => NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1)
    (∑ i : Fin 3, Reference.energy G A (trialCorrector t ht i) (trialCorrector t ht i)) / 3 =
      tensorIntegral (fun p : Plane => (KYNativeZDerivativeChart.ru2 c p.1 p.2).re) 0 1 0 1 := by
  let t := fun i : Fin 3 => trial G F hc₀ hm₀ (i + 1)
  let ht : ∀ i, ContMDiff P IR 1 (t i) :=
    fun i => NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1)
  let u (i : Fin 3) : Reference.H1 G A := trialCorrector t ht i
  let f (i : Fin 3) := gradientSquare G (corrector G F hc₀ hm₀ i)
  have hEach (i : Fin 3) :
      Integrable (f i) μ[G] ∧ Reference.energy G A (u i) (u i) = ∫ p, f i p ∂μ[G] :=
    KYNativeZCorrectorEnergy.corrector_energy_eq G A t ht i
  have hDensity : ru2Density G F hc₀ hm₀ = fun p => (∑ i : Fin 3, f i p) / 3 := rfl
  have hIntegrable : Integrable (ru2Density G F hc₀ hm₀) μ[G] := by
    rw [hDensity]
    exact (integrable_finsetSum Finset.univ (fun i _ => (hEach i).1)).div_const 3
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc
  have hIntegral := KYNativeZTotalQuadrature.total_integral G F e hcPos
    (KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart)
    (ru2Density G F hc₀ hm₀) hIntegrable hDeck hLabels
    (fun p : Plane => (KYNativeZDerivativeChart.ru2 c p.1 p.2).re)
    (fun p hp => (ru2_pullback G F hc₀ hm₀ e hCoord H hH hc hp.1 hp.2 he hζ₀ hStart).symm)
    (KYNativeZDerivativeRealContinuity.real_rows_continuous hc).ru2
  change (∑ i : Fin 3, Reference.energy G A (u i) (u i)) / 3 = _
  rw [← hIntegral, hDensity, integral_div, integral_finsetSum _ (fun i _ => (hEach i).1)]
  exact congrArg (fun x : ℝ => x / 3) (Finset.sum_congr rfl (fun i _ => (hEach i).2))

end Bolza.KYBall.KYNativeZRU2Integral

#print axioms Bolza.KYBall.KYNativeZRU2Integral.mean_corrector_energy_eq
