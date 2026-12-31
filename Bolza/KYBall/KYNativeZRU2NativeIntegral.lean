/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZRU2Symmetry
import Bolza.KYBall.KYNativeZRU2Integral

/-! The The RU2 quadrature integral of each native H¹ trial corrector. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZRU2NativeIntegral

open GluedCurve MeasureTheory Set GeneratorTransport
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
open KYNativeZNativeRU2 (corrector)
open KYNativeZTrialGradientEnergy (gradientSquare)
open KYNativeZSGSymmetry (gradientSquare_comp)
open NativeFrameRemainingBounds (trialCorrector)
open ThinPartVertexGaussTensor (tensorIntegral)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "Plane" => ThinPartFermi.Plane
local notation "crd" => SphereGeneratorAction.coordinates
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)


/-- The cyclic generator makes the mean RU2 energy equal to each individual energy. -/
theorem corrector_energy_eq_ru2 (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c : ℝ} (hc : 3 ≤ c) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (i : Fin 3) :
    let t := fun i : Fin 3 => trial G F hc₀ hm₀ (i + 1)
    let ht := fun i => NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1)
    Reference.energy G A (trialCorrector t ht i) (trialCorrector t ht i) =
      tensorIntegral (fun p : Plane => (KYNativeZDerivativeChart.ru2 c p.1 p.2).re) 0 1 0 1 := by
  let t := fun i : Fin 3 => trial G F hc₀ hm₀ (i + 1)
  let ht : ∀ i, ContMDiff P IR 1 (t i) :=
    fun i => NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1)
  let u (i : Fin 3) : Reference.H1 G A := trialCorrector t ht i
  let f := corrector G F hc₀ hm₀
  have hf (i : Fin 3) : ContMDiff P IR 1 (f i) :=
    ((ht (i + 1)).pow 2).sub ((ht (i + 2)).pow 2)
  have hEach (i : Fin 3) :
      Integrable (gradientSquare G (f i)) μ[G] ∧
      Reference.energy G A (u i) (u i) = ∫ p, gradientSquare G (f i) p ∂μ[G] :=
    KYNativeZCorrectorEnergy.corrector_energy_eq G A t ht i
  have hGen (n : Fin 3) (p : Space) :
      trial G F hc₀ hm₀ n (Generator.cycle.homeomorph p) ^ 2 =
        trial G F hc₀ hm₀ (n + 2) p ^ 2 := by
    rw [NativeMarkedTrialSector.trial_generator, mul_pow, NativeTraceCovariance.trialSign_sq, one_mul]
    rfl
  have hMove (i : Fin 3) : f i ∘ Generator.cycle.homeomorph = f (i + 2) := by
    funext p
    change trial G F hc₀ hm₀ (i + 1 + 1) (Generator.cycle.homeomorph p) ^ 2 -
      trial G F hc₀ hm₀ (i + 2 + 1) (Generator.cycle.homeomorph p) ^ 2 = _
    rw [hGen, hGen]
    fin_cases i <;> rfl
  let D := T3NativeGeneratorAction.realGenerator G .cycle
  have hCycle := FrameTransferClose.integral_of_cycle (fun j => (hEach j).1)
    Generator.cycle.homeomorph.toMeasurableEquiv (T3NativeTrialLaws.generator_measurePreserving G .cycle)
    (fun j => ae_of_all _ fun p => by
      have hPair := gradientSquare_comp G Generator.cycle.homeomorph
        (D.contMDiff.of_le le_top) (D.symm.contMDiff.of_le le_top)
        (T3NativeWPGenerators.metric G .cycle) (f j) (hf j) p
      rw [hMove j] at hPair
      exact hPair.symm) i
  have hMean := KYNativeZRU2Integral.mean_corrector_energy_eq G A F hc₀ hm₀ e hCoord H hH hc he hζ₀ hStart
    (fun p _ => KYNativeZRU2Symmetry.density_deck G F hc₀ hm₀ ((sheet).symm p))
    (fun a => by
      obtain ⟨D, hD, hμ, hInv⟩ := KYNativeZRU2Symmetry.density_labels G F hc₀ hm₀ a
      exact ⟨D, hD, hμ, fun p _ => hInv p⟩)
  change Reference.energy G A (u i) (u i) = _
  change (∑ j : Fin 3, Reference.energy G A (u j) (u j)) / 3 = _ at hMean
  rw [(hEach i).2, hCycle, integral_div, integral_finsetSum _ (fun j _ => (hEach j).1), ← hMean]
  exact congrArg (fun x : ℝ => x / 3) (Finset.sum_congr rfl (fun j _ => (hEach j).2.symm))

end Bolza.KYBall.KYNativeZRU2NativeIntegral

#print axioms Bolza.KYBall.KYNativeZRU2NativeIntegral.corrector_energy_eq_ru2
