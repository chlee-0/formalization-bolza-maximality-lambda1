/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands.Native
import Bolza.KYBall.KYNativeZMarkedDerivativeReadout
import Bolza.KYBall.KYNativeZNineSums
import Bolza.KYBall.SignedAlphaMarkedDiskMetric

/-! Pointwise attachment of the weighted gradient row to the native trial. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNativeSG

open Bundle Complex CurveAtlas Filter GluedCurve Set Topology
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonMarkedInterior (point)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeMarkedDiskCoframe (diskMap)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYNativeZChart (disk branch)
open KYNativeZRecordPoint (recordPoint recordPoint_mem recordPoint_readout)
open KYInverseSchwarzRows (squareInverse)
open Bolza.Ac0060KyNineIntegrands (n2)
open Bolza.Ac0060KyNineIntegrands.Native (n2_pullback rawScale)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "sheet" =>
  ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

/-- The squared native gradient, in the half-gradient convention of the
weighted energy row. -/
def scalarGradientSquare (G : Geometry) (f : Space → ℝ) (y : Space) : ℝ :=
  4 * ‖LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
    (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f) y‖ ^ 2

theorem scalarGradientSquare_disk (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (e : ℍ ≃ᵢ ℍ)
    {z m : ℂ} (hz : ‖z‖ < 1) (side : Bool) (k : Kind)
    (hSrc : diskMap G F e z ∈ (chart side k).source)
    (hDeriv : HasDerivAt ((chart side k : Space → ℂ) ∘ diskMap G F e) m z)
    (f : Space → ℝ) (hf : ContMDiff P IR 1 f) :
    scalarGradientSquare G f (diskMap G F e z) =
      normSq (KleinDiskCoframe.fullCoframe (f ∘ diskMap G F e) z) := by
  letI : RiemannianBundle (fun p : Space => TangentSpace IC p) := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let y := diskMap G F e z
  let V := ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f
  have hNorm := LocalMaximalityCurveH1Coefficient.raw_norm MeasurableFrame.canonicalCover
    G.rho G.compatible G.assembled V y
  have hInner := (real_inner_self_eq_norm_sq (F := TangentSpace P y) (V y)).symm
  exact hNorm.trans (hInner.trans ((LocalMaximalityModelMetric.inner_eq (gC := G.metric)
    y (V y) (V y)).trans (SignedAlphaMarkedDiskMetric.c1_gradient_normSq G F e hz side k hSrc hDeriv f hf)))

/-- The native weighted gradient density in the raw WP normalization. -/
def sgDensity (G : Geometry) {N : Normalization} (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (c : ℝ) (y : Space) : ℝ :=
  rawScale G c ^ 2 * Inputs.S G y *
    ∑ i : Fin 3, scalarGradientSquare G (trial G F hc₀ hm₀ (i + 1)) y

/-- Pull back the actual weighted classical gradient density at a point
of the open forward square. -/
theorem sg_pullback (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc₀ : CenterMark F) (hm₀ : MidpointMark F)
    (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, SphereGeneratorAction.coordinates (point G F (e z)) =
      SphereGeneratorAction.coordinates (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c q t : ℝ} (hc : 3 ≤ c) (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2) :
    (KYNativeZDerivativeChart.sg c q t).re =
      96 * KYNativeZIntegral.pullback c (sgDensity G F hc₀ hm₀ c) (q, t) := by
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc
  obtain ⟨m, _, hz, hCover, hDeriv⟩ :=
    KYNativeZMassSeed.disk_graph_readout G F e H hH hcPos hq ht he hζ₀ hStart
  let p := recordPoint q t
  let hp := recordPoint_mem hq ht
  let a := NativeConeWPRecordPoint.center p hp
  let k : Kind := .graph a.1 a.2
  let y := diskMap G F e (disk c q t)
  have hPoint : y = inclusion false a.1 := by
    change diskMap G F e (disk c q t) = _
    rw [hCover, ← recordPoint_readout hq ht]
    change (sheet).symm (ThinPartGnomonicJacobian.point p) = _
    rw [ThinPartPromotedSheets.charts_inverse, ThinPartGnomonicJacobian.point,
      ContinuousLinearEquiv.symm_apply_apply] <;> rfl
  have hSrc : y ∈ (chart false k).source := by
    rw [hPoint]
    exact NativeConeWPRecordPoint.center_mem p hp
  have hSq (i : Fin 3) : scalarGradientSquare G (trial G F hc₀ hm₀ (i + 1)) y =
      normSq (KleinDiskCoframe.fullCoframe (trial G F hc₀ hm₀ (i + 1) ∘ diskMap G F e)
        (disk c q t)) :=
    scalarGradientSquare_disk G F e hz false k hSrc hDeriv _
      (NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1))
  obtain ⟨hX, hY, hZ⟩ :=
    KYNativeZMarkedDerivativeReadout.trial_coframes G F hc₀ hm₀ e hCoord H hH hcPos hq ht he hζ₀ hStart
  dsimp only at hX hY hZ
  have hSum : (∑ i : Fin 3, scalarGradientSquare G (trial G F hc₀ hm₀ (i + 1)) y) =
      normSq (KYNativeZDerivativeRows.realX (disk c q t)) +
        normSq (KYNativeZDerivativeRows.realY (disk c q t)) +
        normSq (KYNativeZDerivativeRows.realZ (disk c q t)) := by
    rw [Fin.sum_univ_three, hSq 0, hSq 1, hSq 2, hX, hY, hZ]
  have hn := n2_pullback G F e hcPos (KYNativeZInverseSquare.on_square G F e c he H hH hζ₀ hStart) hq ht
  rw [KYNativeZIntegral.pullback, ← hCover] at hn ⊢
  have hq' := Ioo_subset_Icc_self hq
  have ht' := Ioo_subset_Icc_self ht
  calc
    _ = 3 * n2 c q t *
        (∑ i : Fin 3, scalarGradientSquare G (trial G F hc₀ hm₀ (i + 1)) y) := by
      rw [KYNativeZDerivativeChartTrace.sg_real hc hq' ht', Complex.ofReal_re,
        KYNativeZNineSums.n2_eq hc hq' ht', hSum]
      unfold KYNativeZDerivativeChartTrace.sgReal
      ring
    _ = _ := by rw [hn]; unfold sgDensity; ring

end Bolza.KYBall.KYNativeZNativeSG

#print axioms Bolza.KYBall.KYNativeZNativeSG.scalarGradientSquare_disk
#print axioms Bolza.KYBall.KYNativeZNativeSG.sg_pullback
