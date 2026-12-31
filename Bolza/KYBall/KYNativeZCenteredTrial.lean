/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZF2Native
import Bolza.KYBall.KYNativeZTrialNormalization
import Bolza.KYBall.FrameTransferClose

/-! Read the centered fourth moment of the normalized marked trial on
the native volume. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZCenteredTrial

open GluedCurve MeasureTheory Set Filter Topology
open scoped BigOperators UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeMarkedTrialC1 (trial)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open ThinPartFermi (Plane)
open ThinPartVertexGaussTensor (tensorIntegral)
open KYNativeZF2Native (rawF2)
open KYNativeZNineValueAnalytic (f2C)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

set_option maxHeartbeats 1000000 in
theorem centered_square_integral (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    (e : ℍ ≃ᵢ ℍ) (heCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c a m : ℝ} (hc₃ : 3 ≤ c) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : KYInverseSchwarzRows.squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (hArea : Reference.ReferenceArea G)
    (hUnit : ∀ i : Fin 3, (∫ p, (a * trial G F hc hm (i + 1) p) ^ 2 ∂μ[G]) = 1)
    (hmass : m ^ 2 = tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1) :
    (∫ p, ((∑ i : Fin 3, (a * trial G F hc hm (i + 1) p) ^ 2) - 3 / (4 * Real.pi)) ^ 2 ∂μ[G]) =
      tensorIntegral (fun p : Plane => (f2C c p.1 p.2).re) 0 1 0 1 / m ^ 4 - 9 / (4 * Real.pi) := by
  let f (p : Space) := ∑ i : Fin 3, (a * trial G F hc hm (i + 1) p) ^ 2
  have hC (i : Fin 3) : Continuous (fun p => (a * trial G F hc hm (i + 1) p) ^ 2) :=
    (continuous_const.mul (NativeMarkedTrialAdmission.contMDiff_trial G F hc hm (i + 1)).continuous).pow 2
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => hC i)
  have hMean : (∫ p, f p ∂μ[G]) = 3 := by
    unfold f
    rw [integral_finsetSum _ (fun i _ => MassIdentity.native_integrable G _ (hC i))]
    simp only [hUnit, Fin.sum_univ_three]
    norm_num
  have hCenter := FrameTransferClose.centered_square
    (MassIdentity.native_integrable G f hf)
    (MassIdentity.native_integrable G _ (hf.pow 2))
    (MassIdentity.native_integrable G _ continuous_const) hArea hMean
  have hNorm := KYNativeZTrialNormalization.scale_mul_raw_mass G F hc hm e heCoord he H hH
    hc₃ hζ₀ hStart hUnit
  rw [← hmass] at hNorm
  have hScale : a ^ 4 * m ^ 4 = 1 := by
    calc
      _ = (a ^ 2 * m ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hNorm, one_pow]
  have hm₄ : m ^ 4 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hScale
    exact zero_ne_one hScale
  have hRaw := KYNativeZTrialNormalization.frame_sum_sq_ae G F hc hm e heCoord H hH
  have hf2 : (fun p => f p ^ 2) =ᵐ[μ[G]] (fun p => a ^ 4 * rawF2 H p) := by
    filter_upwards [hRaw] with p hp
    simp only [f, mul_pow, ← Finset.mul_sum, hp, rawF2]
    ring
  change (∫ p, (f p - 3 / (4 * Real.pi)) ^ 2 ∂μ[G]) = _
  rw [hCenter, integral_congr_ae hf2, integral_const_mul,
    KYNativeZF2Native.integral_eq G F e H hH hc₃ he hζ₀ hStart]
  congr 1
  apply (eq_div_iff hm₄).mpr
  rw [mul_right_comm, hScale, one_mul]

end Bolza.KYBall.KYNativeZCenteredTrial

#print axioms Bolza.KYBall.KYNativeZCenteredTrial.centered_square_integral
