/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassNative
import Bolza.KYBall.NativeMarkedTrialFrameResidual
import Bolza.KYBall.NativeMarkedTrialC1
import Bolza.KYBall.NativeMarkedTrialAdmission
import Bolza.KYBall.KYNativeZMassContinuity
import Bolza.KYBall.MassIdentity

/-! Relate the folded trial in the frame order to the raw mass integrals
on the same marked chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZTrialNormalization

open GluedCurve MeasureTheory Filter Set Topology
open scoped UpperHalfPlane BigOperators
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonMarkedInterior (point)
open OctagonTriangleInteriors (reflectedRegion)
open NativeMarkedClosedChamber (CenterMark MidpointMark closedSeed)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeMarkedTrialC1 (trial)
open NativeMarkedTrialFrameResidual (literalColumn closedFold_ae_eq_open)
open OctagonTriangleReadout (openSeed)
open OctagonTrialColumns (column)
open OctagonTrialFold (extend normalize_exists)
open ThinPartCoordinateChambers (V Label motion radiusSq radiusSq_motion)
open ThinPartVertexGaussTensor (tensorIntegral)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open private folded_square_integrable from Bolza.KYBall.KYNativeZMassNative

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0
local notation "crd" => SphereGeneratorAction.coordinates
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

private theorem radiusSq_inverse (g : Label) (x : V) :
    radiusSq ((motion g).symm x) = radiusSq x := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (radiusSq_motion g ((motion g).symm x)).symm

theorem frame_sum_sq_ae (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    (e : ℍ ≃ᵢ ℍ) (heCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z)) :
    (fun p => ∑ i : Fin 3, trial G F hc hm (i + 1) p ^ 2) =ᵐ[μ[G]]
      fun p : Space => radiusSq (extend (openSeed H column) (crd p)) := by
  filter_upwards [closedFold_ae_eq_open G F hc hm e heCoord H hH] with p hp
  change (∑ i : Fin 3, extend (closedSeed G F hc hm) (crd p) (i + 1) ^ 2) = _
  rw [hp]
  let x := crd p
  let g := (normalize_exists x).choose
  let j : Equiv.Perm (Fin 3) := literalColumn.symm
  let seed := openSeed H (fun q i => column q (literalColumn i))
  have hPerm : (∑ i : Fin 3, extend seed x (i + 1) ^ 2) = radiusSq (extend seed x) :=
    Equiv.sum_comp j (fun i => extend seed x i ^ 2)
  change (∑ i : Fin 3, extend seed x (i + 1) ^ 2) = radiusSq (extend (openSeed H column) x)
  rw [hPerm]
  change radiusSq ((motion g).symm (seed (motion g x))) =
    radiusSq ((motion g).symm (openSeed H column (motion g x)))
  rw [radiusSq_inverse, radiusSq_inverse]
  have hSeed (y : V) : seed y = fun i => openSeed H column y (literalColumn i) := by
    unfold seed openSeed
    split <;> simp <;> rfl
  rw [hSeed]
  exact Equiv.sum_comp literalColumn (fun i => openSeed H column (motion g x) i ^ 2)

set_option maxHeartbeats 850000 in
theorem scale_mul_raw_mass (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc : CenterMark F) (hm : MidpointMark F)
    (e : ℍ ≃ᵢ ℍ) (heCoord : ∀ z, crd (point G F (e z)) = crd (point G F z))
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c a : ℝ} (hc₃ : 3 ≤ c) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : KYInverseSchwarzRows.squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2)
    (hUnit : ∀ i : Fin 3, (∫ p, (a * trial G F hc hm (i + 1) p) ^ 2 ∂μ[G]) = 1) :
    a ^ 2 * tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1 = 1 := by
  let m := tensorIntegral (KYNativeZMassSum.massIntegrand c) 0 1 0 1
  have hi (i : Fin 3) : Integrable (fun p => (a * trial G F hc hm (i + 1) p) ^ 2) μ[G] :=
    MassIdentity.native_integrable G _
      ((continuous_const.mul (NativeMarkedTrialAdmission.contMDiff_trial G F hc hm (i + 1)).continuous).pow 2)
  have hFold := frame_sum_sq_ae G F hc hm e heCoord H hH
  have hSum : (∫ p, ∑ i : Fin 3, (a * trial G F hc hm (i + 1) p) ^ 2 ∂μ[G]) = 3 := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [hUnit, Fin.sum_univ_three]
    norm_num
  have hScaled : (fun p => ∑ i : Fin 3, (a * trial G F hc hm (i + 1) p) ^ 2) =ᵐ[μ[G]]
      fun p => a ^ 2 * radiusSq (extend (openSeed H column) (crd p)) := by
    filter_upwards [hFold] with p hp
    simp only [mul_pow, ← Finset.mul_sum, hp]
  rw [integral_congr_ae hScaled, integral_const_mul] at hSum
  have hRaw (i : Fin 3) :
      (∫ p, extend (openSeed H column) (crd p) i ^ 2 ∂μ[G]) = m :=
    KYNativeZMassNative.component_integral G F e H hH hc₃ he hζ₀ hStart
      (KYNativeZMassContinuity.continuousOn_mass hc₃) i
  unfold radiusSq at hSum
  rw [integral_finsetSum _ (fun i _ => folded_square_integrable G H i)] at hSum
  simp only [hRaw, Fin.sum_univ_three] at hSum
  change a ^ 2 * m = 1
  linarith only [hSum]

end Bolza.KYBall.KYNativeZTrialNormalization

#print axioms Bolza.KYBall.KYNativeZTrialNormalization.frame_sum_sq_ae
#print axioms Bolza.KYBall.KYNativeZTrialNormalization.scale_mul_raw_mass
