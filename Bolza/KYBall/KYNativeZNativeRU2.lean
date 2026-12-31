/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNativeSG
import Bolza.KYBall.KYNativeZCorrectorCoframe

/-! Pointwise attachment of the RU2 column pairings to the native correctors. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNativeRU2

open Complex CurveAtlas Filter GluedCurve Set Topology
open scoped ContDiff Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport.Base (BiholomorphicComparison)
open OctagonTriangleInteriors (reflectedRegion)
open OctagonMarkedInterior (point)
open NativeMarkedClosedChamber (CenterMark MidpointMark)
open NativeMarkedTrialC1 (trial)
open NativeMarkedInverseContinuation (chamber coordinate)
open NativeMarkedDiskCoframe (diskMap fromDisk_eq_reflectedLift)
open NativeChamberFirstSheet (firstInclusion firstInclusion_openEmbedding)
open KYNativeZChart (disk)
open KYNativeZRecordPoint (recordPoint recordPoint_mem recordPoint_readout)
open KYInverseSchwarzRows (squareInverse)
open KYNativeZDerivativeRows (realX2 realY2 realZ2)
open KYNativeZNativeSG (scalarGradientSquare scalarGradientSquare_disk)
open private literal_value from Bolza.KYBall.NativeMarkedDiskCoframe
open private translate turn diskTrial from Bolza.KYBall.KYNativeZMassSum

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

/-- The classical correctors built from the unnormalized marked trial. -/
def corrector (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (i : Fin 3) (p : Space) : ℝ :=
  trial G F hc₀ hm₀ (i + 1 + 1) p ^ 2 - trial G F hc₀ hm₀ (i + 2 + 1) p ^ 2

/-- RU2 averages the three classical corrector energies. -/
def ru2Density (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (p : Space) : ℝ :=
  (∑ i : Fin 3, scalarGradientSquare G (corrector G F hc₀ hm₀ i) p) / 3

/-- The three native correctors have the literal full-coframe derivatives on the forward square. -/
theorem corrector_coframes (G : Geometry) {N : Normalization}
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
    let z := disk c q t
    let d := diskMap G F e
    KleinDiskCoframe.fullCoframe (corrector G F hc₀ hm₀ 0 ∘ d) z = realY2 z - realZ2 z ∧
    KleinDiskCoframe.fullCoframe (corrector G F hc₀ hm₀ 1 ∘ d) z = realZ2 z - realX2 z ∧
    KleinDiskCoframe.fullCoframe (corrector G F hc₀ hm₀ 2 ∘ d) z = realX2 z - realY2 z := by
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc
  obtain ⟨_, hTri, hz, _, _⟩ :=
    KYNativeZMassSeed.disk_graph_readout G F e H hH hcPos hq ht he hζ₀ hStart
  let z := disk c q t
  let d := diskMap G F e
  let f := fun i : Fin 3 => trial G F hc₀ hm₀ (i + 1) ∘ d
  have hf (i : Fin 3) : DifferentiableAt ℝ (f i) z := by
    have hd : ContMDiffAt IC P ω d z :=
      ThinPartRealModel.identity_to_real.contMDiffAt.comp z
        (SignedAlphaMarkedDiskMetric.diskMap_analytic G F e hz)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1)).contMDiffAt.comp z
        (hd.of_le (by simp))).mdifferentiableAt (by norm_num))
  have hCol (i : Fin 3) : f i z = OctagonTrialColumns.column (KleinDiskCoframe.diskToKlein z) i := by
    change trial G F hc₀ hm₀ (i + 1) (point G F (e (ThinPartCayleySchwarz.fromDisk UpperHalfPlane.I z))) = _
    rw [fromDisk_eq_reflectedLift hz]
    exact literal_value G F hc₀ hm₀ e hCoord hTri i
  obtain ⟨hv₀, hv₁, hv₂⟩ := KYNativeZDerivativeRows.trial_columns hz
  obtain ⟨hd₀, hd₁, hd₂⟩ :=
    KYNativeZMarkedDerivativeReadout.trial_coframes G F hc₀ hm₀ e hCoord H hH hcPos hq ht he hζ₀ hStart
  change KleinDiskCoframe.fullCoframe (f 0) z = _ at hd₀
  change KleinDiskCoframe.fullCoframe (f 1) z = _ at hd₁
  change KleinDiskCoframe.fullCoframe (f 2) z = _ at hd₂
  have read (i : Fin 3) :
      KleinDiskCoframe.fullCoframe (corrector G F hc₀ hm₀ i ∘ d) z =
        2 * (f (i + 1) z : ℂ) * KleinDiskCoframe.fullCoframe (f (i + 1)) z -
          2 * (f (i + 2) z : ℂ) * KleinDiskCoframe.fullCoframe (f (i + 2)) z :=
    KYNativeZCorrectorCoframe.fullCoframe_sq_sub_sq (hf (i + 1)) (hf (i + 2))
  have hu₀ : KleinDiskCoframe.fullCoframe (corrector G F hc₀ hm₀ 0 ∘ d) z =
      realY2 z - realZ2 z := by
    rw [read 0]
    change 2 * (f 1 z : ℂ) * KleinDiskCoframe.fullCoframe (f 1) z -
      2 * (f 2 z : ℂ) * KleinDiskCoframe.fullCoframe (f 2) z = _
    rw [hd₁, hd₂, hCol 1, hCol 2, ← hv₁, ← hv₂] <;> rfl
  have hu₁ : KleinDiskCoframe.fullCoframe (corrector G F hc₀ hm₀ 1 ∘ d) z =
      realZ2 z - realX2 z := by
    rw [read 1]
    change 2 * (f 2 z : ℂ) * KleinDiskCoframe.fullCoframe (f 2) z -
      2 * (f 0 z : ℂ) * KleinDiskCoframe.fullCoframe (f 0) z = _
    rw [hd₂, hd₀, hCol 2, hCol 0, ← hv₂, ← hv₀] <;> rfl
  have hu₂ : KleinDiskCoframe.fullCoframe (corrector G F hc₀ hm₀ 2 ∘ d) z =
      realX2 z - realY2 z := by
    rw [read 2]
    change 2 * (f 0 z : ℂ) * KleinDiskCoframe.fullCoframe (f 0) z -
      2 * (f 1 z : ℂ) * KleinDiskCoframe.fullCoframe (f 1) z = _
    rw [hd₀, hd₁, hCol 0, hCol 1, ← hv₀, ← hv₁] <;> rfl
  exact ⟨hu₀, hu₁, hu₂⟩

/-- The RU2 chart integrand is the pullback of the native corrector
gradient density on the open forward square. -/
theorem ru2_pullback (G : Geometry) {N : Normalization}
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
    (KYNativeZDerivativeChart.ru2 c q t).re =
      96 * KYNativeZIntegral.pullback c (ru2Density G F hc₀ hm₀) (q, t) := by
  have hcPos : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc
  obtain ⟨m, _, hz, hCover, hDeriv⟩ :=
    KYNativeZMassSeed.disk_graph_readout G F e H hH hcPos hq ht he hζ₀ hStart
  let z := disk c q t
  let d := diskMap G F e
  obtain ⟨hu₀, hu₁, hu₂⟩ := corrector_coframes G F hc₀ hm₀ e hCoord H hH hc hq ht he hζ₀ hStart
  let p := recordPoint q t
  let hp := recordPoint_mem hq ht
  let a := NativeConeWPRecordPoint.center p hp
  let k : Kind := .graph a.1 a.2
  have hPoint : d z = inclusion false a.1 := by
    change diskMap G F e (disk c q t) = _
    rw [hCover, ← recordPoint_readout hq ht]
    change (sheet).symm (ThinPartGnomonicJacobian.point p) = _
    rw [ThinPartPromotedSheets.charts_inverse, ThinPartGnomonicJacobian.point,
      ContinuousLinearEquiv.symm_apply_apply] <;> rfl
  have hSrc : d z ∈ (chart false k).source := by
    rw [hPoint]
    exact NativeConeWPRecordPoint.center_mem p hp
  have hSq (i : Fin 3) :
      scalarGradientSquare G (corrector G F hc₀ hm₀ i) (d z) =
        normSq (KleinDiskCoframe.fullCoframe (corrector G F hc₀ hm₀ i ∘ d) z) := by
    apply scalarGradientSquare_disk G F e hz false k hSrc hDeriv
    exact ((NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1 + 1)).pow 2).sub
      ((NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 2 + 1)).pow 2)
  rw [KYNativeZDerivativeChartTrace.ru2_real hc (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self ht),
    Complex.ofReal_re, KYNativeZIntegral.pullback, ← hCover]
  unfold KYNativeZDerivativeChartTrace.ru2Real ru2Density
  change _ = 96 * (KYNativeZArea.density c q t * ((∑ i : Fin 3,
    scalarGradientSquare G (corrector G F hc₀ hm₀ i) (d z)) / 3))
  rw [Fin.sum_univ_three, hSq 0, hSq 1, hSq 2, hu₀, hu₁, hu₂] <;> ring

end Bolza.KYBall.KYNativeZNativeRU2

#print axioms Bolza.KYBall.KYNativeZNativeRU2.ru2_pullback
#print axioms Bolza.KYBall.KYNativeZNativeRU2.corrector_coframes
