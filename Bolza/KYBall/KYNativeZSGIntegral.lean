/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNativeSG
import Bolza.KYBall.KYNativeZTrialGradientEnergy
import Bolza.KYBall.KYNativeZDerivativeRealContinuity
import Bolza.KYBall.KYNativeZTotalQuadrature

/-! The SG quadrature integral on the native H¹ trial columns. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSGIntegral

open GluedCurve MeasureTheory Set
open scoped Topology UpperHalfPlane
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
open Bolza.Ac0060KyNineIntegrands.Native (rawScale)
open KYNativeZNativeSG (sgDensity sg_pullback)
open ThinPartVertexGaussTensor (tensorIntegral)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "Plane" => ThinPartFermi.Plane
local notation "Label" => ThinPartCoordinateChambers.Label
local notation "crd" => SphereGeneratorAction.coordinates
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

/-- The unnormalized H¹ weighted energy equals the SG integral,
given the native sheet and chamber symmetries of its density. -/
theorem trialEnergy_eq (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c : ℝ} (hc : 3 ≤ c) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (u : Fin 3 → Reference.H1 G A)
    (hu : ∀ i, ∀ᵐ p ∂μ[G], Reference.value G A (u i) p = trial G F hc₀ hm₀ (i + 1) p)
    {K : ℝ} (hCap : ∀ᵐ p ∂μ[G], Inputs.S G p ≤ K)
    (hDeck : ∀ p ∈ ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain,
      sgDensity G F hc₀ hm₀ c (NativeChamberSheetBudgets.hyperellipticDiffeo ((sheet).symm p)) =
        sgDensity G F hc₀ hm₀ c ((sheet).symm p))
    (hLabels : ∀ a : Label, ∃ D : Space ≃ₜ Space,
      (∀ p, crd (D p) = ThinPartCoordinateChambers.motion a (crd p)) ∧
      MeasurePreserving (D : Space → Space) μ[G] μ[G] ∧
      ∀ p, crd p ∈ ThinPartCoordinateChambers.regular →
        sgDensity G F hc₀ hm₀ c (D p) = sgDensity G F hc₀ hm₀ c p) :
    rawScale G c ^ 2 * NativeTrialEnergyTransfer.trialEnergy G A u =
      (2 / 3) * tensorIntegral (fun p : Plane => (KYNativeZDerivativeChart.sg c p.1 p.2).re) 0 1 0 1 := by
  let f := fun i : Fin 3 => trial G F hc₀ hm₀ (i + 1)
  obtain ⟨hIntegrable, hEnergy⟩ := KYNativeZTrialGradientEnergy.energy_eq_integral G A f u
    (fun i => NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1)) hu hCap
  have hScale : sgDensity G F hc₀ hm₀ c = fun p => rawScale G c ^ 2 *
      (Inputs.S G p * ∑ i, KYNativeZTrialGradientEnergy.gradientSquare G (f i) p) := by
    funext p
    unfold sgDensity
    rw [mul_assoc]
    rfl
  have hSG : Integrable (sgDensity G F hc₀ hm₀ c) μ[G] := by
    rw [hScale]
    exact hIntegrable.const_mul _
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc
  have hIntegral := KYNativeZTotalQuadrature.total_integral G F e hcPos
    (KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart)
    (sgDensity G F hc₀ hm₀ c) hSG hDeck hLabels
    (fun p : Plane => (KYNativeZDerivativeChart.sg c p.1 p.2).re)
    (fun p hp => (sg_pullback G F hc₀ hm₀ e hCoord H hH hc hp.1 hp.2 he hζ₀ hStart).symm)
    (KYNativeZDerivativeRealContinuity.real_rows_continuous hc).sg
  rw [hScale, integral_const_mul] at hIntegral
  rw [hEnergy, ← hIntegral]
  ring

end Bolza.KYBall.KYNativeZSGIntegral

#print axioms Bolza.KYBall.KYNativeZSGIntegral.trialEnergy_eq
