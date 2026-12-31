/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassSeed
import Bolza.KYBall.KYNativeZDerivativeTrace
import Bolza.KYBall.SignedAlphaMarkedDiskMetric

/-! Read the three marked trial coframe derivatives at the forward square points. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMarkedDerivativeReadout

open Filter Set Topology GluedCurve CurveAtlas
open scoped ContDiff UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonMarkedInterior (point)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeMarkedDiskCoframe (diskMap fullTrial fullTrial_readout diskPoint_diskToKlein)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KleinDiskCoframe (fullCoframe diskToKlein diskPoint fullCoframe_of_klein)
open KYNativeZChart (disk)
open KYInverseSchwarzRows (squareInverse)
open KYNativeZDerivativeRows (realX realY realZ)
open KYNativeZRecordPoint (recordPoint recordPoint_mem recordPoint_readout)
open LocalMaximalityCurveCoefficient (localCoefficient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

/-- The forward square reads the derivatives of the literal X, Y and Z
columns in the same marked chart as the trial values. -/
theorem trial_coframes (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc₀ : CenterMark F) (hm₀ : MidpointMark F)
    (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, SphereGeneratorAction.coordinates (point G F (e z)) =
      SphereGeneratorAction.coordinates (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c q t : ℝ} (hc : 0 < c) (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2) :
    let z := disk c q t
    let scalar := fun i : Fin 3 => trial G F hc₀ hm₀ (i + 1) ∘ diskMap G F e
    fullCoframe (scalar 0) z = realX z ∧ fullCoframe (scalar 1) z = realY z ∧
      fullCoframe (scalar 2) z = realZ z := by
  obtain ⟨_, hp, hz, _, _⟩ := KYNativeZMassSeed.disk_graph_readout G F e H hH hc hq ht he hζ₀ hStart
  have hInv := (diskPoint_diskToKlein hz).2
  have hColumn (i : Fin 3) :
      fullCoframe (trial G F hc₀ hm₀ (i + 1) ∘ diskMap G F e) (disk c q t) =
        fullCoframe (fun u => OctagonTrialColumns.column (diskToKlein u) i) (disk c q t) := by
    have hd := KleinOctagonMirrorBijection.triangle_d_pos hp
    have hDiff := (OctagonTrialColumns.column_contDiffAt hd i).differentiableAt (by norm_num)
    have hLiteral := fullCoframe_of_klein hd hDiff.hasFDerivAt
    change fullCoframe (fun u => OctagonTrialColumns.column (diskToKlein u) i)
      (diskPoint (diskToKlein (disk c q t))) = fullTrial (diskToKlein (disk c q t)) i at hLiteral
    rw [hInv] at hLiteral
    have hNative := fullTrial_readout G F hc₀ hm₀ e hCoord hp i
    rw [hInv] at hNative
    exact hNative.trans hLiteral.symm
  obtain ⟨hX, hY, hZ⟩ := KYNativeZDerivativeRows.real_columns hz
  exact ⟨(hColumn 0).trans hX.symm, (hColumn 1).trans hY.symm, (hColumn 2).trans hZ.symm⟩

/-- On the forward square, the three graph half-gradients have the common
phase of the marked graph-coordinate derivative. -/
theorem trial_graph_halfGradients (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc₀ : CenterMark F) (hm₀ : MidpointMark F)
    (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, SphereGeneratorAction.coordinates (point G F (e z)) =
      SphereGeneratorAction.coordinates (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c q t : ℝ} (hc : 0 < c) (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2) :
    let z := disk c q t
    let y := diskMap G F e z
    let a := NativeConeWPRecordPoint.center (recordPoint q t) (recordPoint_mem hq ht)
    let k : Kind := .graph a.1 a.2
    ∃ m : ℂ, HasDerivAt ((chart false k : Space → ℂ) ∘ diskMap G F e) m z ∧
      ∃ hGraph : y ∈ (chart false k).source, ∀ i : Fin 3,
        localCoefficient G.rho false k y hGraph
          (LocalMaximalityModelMetric.tangentEquiv y
            (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
              (trial G F hc₀ hm₀ (i + 1)) y)) =
          (![realX z, realY z, realZ z] i / 2) * KleinDiskCoframeTransport.phase m := by
  obtain ⟨m, _, hz, hCover, hDeriv⟩ :=
    KYNativeZMassSeed.disk_graph_readout G F e H hH hc hq ht he hζ₀ hStart
  let a := NativeConeWPRecordPoint.center (recordPoint q t) (recordPoint_mem hq ht)
  let k : Kind := .graph a.1 a.2
  have hPoint : diskMap G F e (disk c q t) = inclusion false a.1 := by
    rw [hCover, ← recordPoint_readout hq ht]
    change (sheet).symm (ThinPartGnomonicJacobian.point (recordPoint q t)) = _
    rw [ThinPartPromotedSheets.charts_inverse, ThinPartGnomonicJacobian.point,
      ContinuousLinearEquiv.symm_apply_apply] <;> rfl
  have hGraph : diskMap G F e (disk c q t) ∈ (chart false k).source := by
    rw [hPoint]
    exact NativeConeWPRecordPoint.center_mem (recordPoint q t) (recordPoint_mem hq ht)
  obtain ⟨hX, hY, hZ⟩ := trial_coframes G F hc₀ hm₀ e hCoord H hH hc hq ht he hζ₀ hStart
  refine ⟨m, hDeriv, hGraph, fun i => ?_⟩
  rw [SignedAlphaMarkedDiskMetric.c1_halfGradient G F e hz false k hGraph hDeriv _
    (NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1))]
  fin_cases i
  · exact congrArg (fun v : ℂ => v / 2 * KleinDiskCoframeTransport.phase m) hX
  · exact congrArg (fun v : ℂ => v / 2 * KleinDiskCoframeTransport.phase m) hY
  · exact congrArg (fun v : ℂ => v / 2 * KleinDiskCoframeTransport.phase m) hZ

end Bolza.KYBall.KYNativeZMarkedDerivativeReadout

#print axioms Bolza.KYBall.KYNativeZMarkedDerivativeReadout.trial_coframes
#print axioms Bolza.KYBall.KYNativeZMarkedDerivativeReadout.trial_graph_halfGradients
