/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNativeQ1
import Bolza.KYBall.KYNativeZQ1Symmetry
import Bolza.KYBall.KYNativeZDerivativeRealContinuity

/-! From the marked Q1 square to each ordered native mixed entry. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZQ1Integral

open GluedCurve MeasureTheory Filter Set
open scoped BigOperators ContDiff Manifold UpperHalfPlane Topology
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open NativeMarkedInverseContinuation (chamber coordinate)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYInverseSchwarzRows (squareInverse)
open BoundCertificate.NativeVariation (q1 coefficient)
open NativeFrameRemainingBounds (trialCorrector)
open GeneratorTransport (Generator)
open KYNativeZQ1Transport (summand)
open KYNativeZNativeQ1 (rawQ1Density)
open KYNativeZNativeRU2 (corrector)
open Bolza.Ac0060KyNineIntegrands.Native (rawScale)
open ThinPartVertexGaussTensor (tensorIntegral)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates
local notation "deck" => NativeChamberSheetBudgets.hyperellipticDiffeo

/-- The marked square integral equals the raw field scale times each ordered
weak first variation on the trial column and its own corrector. -/
theorem ordered_entry (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c : ℝ} (hc : 3 ≤ c) (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (hCap : ∀ᵐ p ∂μ[G], Inputs.S G p ≤ 2 * (0.378 : ℝ) ^ 2)
    (u : Fin 3 → Reference.H1 G A)
    (hu : ∀ j, ∀ᵐ p ∂μ[G], Reference.value G A (u j) p = trial G F hc₀ hm₀ (j + 1) p)
    (i : Fin 3) :
    let t := fun j : Fin 3 => trial G F hc₀ hm₀ (j + 1)
    let ht := fun j : Fin 3 => NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (j + 1)
    rawScale G c * q1 (Inputs.mu G i) (u i) (trialCorrector t ht i) =
      tensorIntegral (fun p : ThinPartFermi.Plane => (KYNativeZDerivativeChart.q1 c p.1 p.2).re) 0 1 0 1 := by
  let t := fun j : Fin 3 => trial G F hc₀ hm₀ (j + 1)
  let ht := fun j : Fin 3 => NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (j + 1)
  let w := trialCorrector (G := G) (A := A) t ht
  let f := summand (Inputs.mu G) u w
  let g := fun j => KYNativeZMixedVariation.density G (Inputs.mu G j) (t j) (corrector G F hc₀ hm₀ j)
  let W := fun p => rawScale G c * ((∑ j, f j p) / 3)
  let C := rawQ1Density G F hc₀ hm₀ c
  have hEq (j : Fin 3) : f j =ᵐ[μ[G]] g j := by
    have hU := LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover
      G.rho μ[G] _ _ (NativeTrialTestSupport.gradient_of_c1_value G A (u j) (t j) (ht j) (hu j))
    have hV := LocalMaximalityCurveH1Coefficient.raw_congr_ae MeasurableFrame.canonicalCover
      G.rho μ[G] _ _ (NativeTrialTestSupport.gradient_of_c1_value G A (w j) (corrector G F hc₀ hm₀ j)
        (((ht (j + 1)).pow 2).sub ((ht (j + 2)).pow 2))
        (KYNativeZCorrectorEnergy.corrector_value G A t ht j))
    filter_upwards [hU, hV] with p hp hq
    change -8 * (Inputs.mu G j p * coefficient (u j) p * coefficient (w j) p).re = g j p
    change coefficient (G := G) (A := A) (u j) p = _ at hp
    change coefficient (G := G) (A := A) (w j) p = _ at hq
    rw [hp, hq] <;> rfl
  have hClass (j : Fin 3) : Integrable (g j) μ[G] ∧ q1 (Inputs.mu G j) (u j) (w j) = ∫ p, g j p ∂μ[G] :=
    KYNativeZMixedVariation.trial_corrector_eq G A (Inputs.mu G j)
      (IntegralRegularity.mu_measurable G j).aestronglyMeasurable
      (BoundCertificate.Beltrami.axis_cap G j hCap) t ht j (u j) (hu j)
  have hInt (j : Fin 3) : Integrable (f j) μ[G] := (hClass j).1.congr (hEq j).symm
  have hAe : W =ᵐ[μ[G]] C := by
    filter_upwards [ae_all_iff.mpr hEq] with p hp
    change rawScale G c * ((∑ j, f j p) / 3) = (rawScale G c / 3) * ∑ j, g j p
    rw [Finset.sum_congr rfl (fun j _ => hp j)]
    ring
  have hW : Integrable W μ[G] :=
    ((integrable_finsetSum _ (fun j _ => hInt j)).div_const 3).const_mul _
  have transfer {φ : Space → Space} (hφ : MeasurePreserving φ μ[G] μ[G])
      (σ : Equiv.Perm (Fin 3)) (hs : ∀ j, (fun p => f j (φ p)) =ᵐ[μ[G]] f (σ j)) :
      (fun p => C (φ p)) =ᵐ[μ[G]] C := by
    have hh : (fun p => W (φ p)) =ᵐ[μ[G]] W := by
      filter_upwards [ae_all_iff.mpr hs] with p hp
      change rawScale G c * ((∑ j, f j (φ p)) / 3) = rawScale G c * ((∑ j, f j p) / 3)
      rw [(Finset.sum_congr rfl (fun j _ => hp j)).trans (Equiv.sum_comp σ (fun j => f j p))]
    exact ((hφ.quasiMeasurePreserving.ae_eq_comp hAe).symm.trans hh).trans hAe
  have hGen (gen : Generator) := transfer (T3NativeTrialLaws.generator_measurePreserving G gen)
    (NativeTraceCovariance.axes gen) (KYNativeZQ1Symmetry.along_generator G F hc₀ hm₀ u hu gen)
  have hDeck : (fun p => C (deck p)) =ᵐ[μ[G]] C := by
    have hμ : MeasurePreserving (Generator.reciprocal.homeomorph : Space → Space) μ[G] μ[G] :=
      T3NativeTrialLaws.generator_measurePreserving G .reciprocal
    change (fun p => C (Generator.reciprocal.homeomorph (Generator.reciprocal.homeomorph p))) =ᵐ[μ[G]] C
    exact (hμ.quasiMeasurePreserving.ae_eq_comp (hGen .reciprocal)).trans (hGen .reciprocal)
  have hLabels := KYNativeZAlphaNative.labels_of_generators G hGen
    (transfer (T3NativeReflectionAction.reflection_measurePreserving G) (Equiv.refl _)
      (KYNativeZQ1Symmetry.along_reflection G F hc₀ hm₀ u hu))
    (transfer (T3NativeQuarter.quarter_measurePreserving G) (Equiv.swap 0 1)
      (KYNativeZQ1Symmetry.along_quarter G F hc₀ hm₀ u hu))
  have hCycle := FrameTransferClose.integral_of_cycle hInt Generator.cycle.homeomorph.toMeasurableEquiv
    (T3NativeTrialLaws.generator_measurePreserving G .cycle) (fun j => by
      have hh : NativeTraceCovariance.axes .cycle j = j + 2 := by fin_cases j <;> rfl
      change (fun p => f j (Generator.cycle.homeomorph p)) =ᵐ[μ[G]] f (j + 2)
      rw [← hh]
      exact KYNativeZQ1Symmetry.along_generator G F hc₀ hm₀ u hu .cycle j) i
  have hTotal := KYNativeZTotalAE.total_integral_ae G F e hc
    (KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart) C (hW.congr hAe) hDeck hLabels
    (fun p : ThinPartFermi.Plane => (KYNativeZDerivativeChart.q1 c p.1 p.2).re)
    (fun p hp => (KYNativeZNativeQ1.q1_pullback G F hc₀ hm₀ e hCoord H hH hc hp.1 hp.2 he hζ₀ hStart).symm)
    (KYNativeZDerivativeRealContinuity.real_rows_continuous hc).q1
  change rawScale G c * q1 (Inputs.mu G i) (u i) (w i) = _
  rw [(hClass i).2, ← integral_congr_ae (hEq i), hCycle, ← integral_const_mul]
  exact (integral_congr_ae hAe).trans hTotal

end Bolza.KYBall.KYNativeZQ1Integral

#print axioms Bolza.KYBall.KYNativeZQ1Integral.ordered_entry
