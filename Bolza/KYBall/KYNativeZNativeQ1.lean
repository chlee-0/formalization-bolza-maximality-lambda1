/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZGraphGerm
import Bolza.KYBall.KYNativeZQ1Graph
import Bolza.KYBall.KYNativeZMixedVariation
import Bolza.KYBall.KYNativeZNativeRU2
import Bolza.KYBall.KYNativeZDerivativeField

/-! The Q1 chart row is the real mixed first variation on the marked native surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KYNativeZNativeQ1

open Complex CurveAtlas Filter GluedCurve Set
open scoped ContDiff Manifold Topology UpperHalfPlane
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
open KYNativeZChart (disk branch length)
open KYNativeZRecordPoint (recordPoint recordPoint_mem)
open KYInverseSchwarzRows (squareInverse)
open KYFrobeniusClosedField (closedEta)
open KYNativeZDerivativeRows (realX realY realZ realX2 realY2 realZ2)
open KYNativeZNativeRU2 (corrector corrector_coframes)
open Bolza.Ac0060KyNineIntegrands.Native (rawScale)
open private branch_partner from Bolza.KYBall.KYNativeZEllipseDensity

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "sheet" => ThinPartPromotedSheets.charts firstInclusion firstInclusion_openEmbedding 0

/-- The unnormalized real mixed variation, averaged over the three axes. -/
def rawQ1Density (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N))
    (hc₀ : CenterMark F) (hm₀ : MidpointMark F) (c : ℝ) (p : Space) : ℝ :=
  (rawScale G c / 3) * ∑ i : Fin 3,
    KYNativeZMixedVariation.density G (Inputs.mu G i) (trial G F hc₀ hm₀ (i + 1))
      (corrector G F hc₀ hm₀ i) p

/-- The signed Q1 row pulls back on the same forward square and native measure as RU2. -/
theorem q1_pullback (G : Geometry) {N : Normalization}
    (F : BiholomorphicComparison (octagonQuotient N)) (hc₀ : CenterMark F)
    (hm₀ : MidpointMark F) (e : ℍ ≃ᵢ ℍ)
    (hCoord : ∀ z, SphereGeneratorAction.coordinates (point G F (e z)) =
      SphereGeneratorAction.coordinates (point G F z))
    (H : reflectedRegion ≃ₜ (sheet).source)
    (hH : ∀ z : reflectedRegion, (H z : Space) = point G F (e z))
    {c q t : ℝ} (hc : 3 ≤ c) (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (he : e = 1 ∨ e = R2EOctagonBelyiSide.Action.rotation ^ 4)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ chamber)
    (hStart : squareInverse c ∘ coordinate G F e =ᶠ[𝓝 ζ₀] fun w : ℂ => w ^ 2) :
    (KYNativeZDerivativeChart.q1 c q t).re =
      96 * KYNativeZIntegral.pullback c (rawQ1Density G F hc₀ hm₀ c) (q, t) := by
  have hc₀' : 0 < c := (by norm_num : (0 : ℝ) < 3).trans_le hc
  have hq' := Ioo_subset_Icc_self hq
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨m, hDisk, hCover, hp, hAt, hDeriv, hGerm⟩ :=
    KYNativeZGraphGerm.disk_graph_germ G F e H hH hc₀' hq ht he hζ₀ hStart
  let z := disk c q t
  let d := diskMap G F e
  let a := NativeConeWPRecordPoint.center (recordPoint q t) (recordPoint_mem hq ht)
  let f (i : Fin 3) := trial G F hc₀ hm₀ (i + 1)
  let g := corrector G F hc₀ hm₀
  let A (i : Fin 3) := KleinDiskCoframe.fullCoframe (f i ∘ d) z
  let B (i : Fin 3) := KleinDiskCoframe.fullCoframe (g i ∘ d) z
  let eta (i : Fin 3) := closedEta z (branch q t) i
  let D (i : Fin 3) := KYNativeZMixedVariation.density G (Inputs.mu G i) (f i) (g i) (d z)
  have hb : branch q t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [KYNativeZShortDensity.branch_norm]
    exact (div_pos (mul_pos (sq_pos_of_pos hq.1) (Real.sqrt_pos.mpr (by positivity)))
      (by unfold KYNativeZChart.length; positivity : 0 < 1 + KYNativeZChart.length q t)).ne'
  have hW := KYNativeZShortDensity.branch_fourth_re_lt_one hq' ht'
  have hTerm (i : Fin 3) : rawScale G c * D i = -2 * (eta i * A i * B i).re := by
    have hf : ContMDiff P IR 1 (f i) :=
      NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1)
    have hg : ContMDiff P IR 1 (g i) :=
      ((NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 1 + 1)).pow 2).sub
        ((NativeMarkedTrialAdmission.contMDiff_trial G F hc₀ hm₀ (i + 2 + 1)).pow 2)
    have hProd := KYNativeZQ1Graph.disk_product G F e a.1 a.2 hc₀' hDisk hb hW hp hAt
      hDeriv hGerm i (f i) (g i) hf hg
    let delta := LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
    let val := Inputs.mu G i (d z) * delta (NativeTrialTestSupport.classicalGradient G (f i)) (d z) *
      delta (NativeTrialTestSupport.classicalGradient G (g i)) (d z)
    change (rawScale G c : ℂ) * val = eta i * (A i / 2) * (B i / 2) at hProd
    change rawScale G c * (-8 * val.re) = _
    calc
      _ = -8 * ((rawScale G c : ℂ) * val).re := by
        rw [mul_comm (rawScale G c : ℂ) val, Complex.re_mul_ofReal]
        ring
      _ = _ := by
        rw [hProd, show eta i * (A i / 2) * (B i / 2) =
          (eta i * A i * B i) * ((1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]
        ring
  obtain ⟨hA₀, hA₁, hA₂⟩ :=
    KYNativeZMarkedDerivativeReadout.trial_coframes G F hc₀ hm₀ e hCoord H hH hc₀' hq ht he hζ₀ hStart
  obtain ⟨hB₀, hB₁, hB₂⟩ := corrector_coframes G F hc₀ hm₀ e hCoord H hH hc hq ht he hζ₀ hStart
  obtain ⟨hE₀, hE₁, hE₂⟩ := KYNativeZDerivativeField.real_components hc₀'.le hq' ht'
  rw [branch_partner, KYNativeZDerivativeChart.fieldFactor_conj hc₀'.le hq' ht'] at hE₀ hE₁ hE₂
  change A 0 = _ at hA₀
  change A 1 = _ at hA₁
  change A 2 = _ at hA₂
  change B 0 = _ at hB₀
  change B 1 = _ at hB₁
  change B 2 = _ at hB₂
  have hScale : (rawScale G c / 3) * ∑ i : Fin 3, D i =
      (1 / 3) * ∑ i : Fin 3, rawScale G c * D i := by rw [← Finset.mul_sum]; ring
  rw [KYNativeZDerivativeChartTrace.q1_real hc hq' ht', Complex.ofReal_re,
    KYNativeZIntegral.pullback, ← hCover]
  change _ = 96 * (KYNativeZArea.density c q t * ((rawScale G c / 3) * ∑ i : Fin 3, D i))
  rw [hScale, Fin.sum_univ_three, hTerm 0, hTerm 1, hTerm 2, hA₀, hA₁, hA₂, hB₀, hB₁, hB₂]
  unfold KYNativeZDerivativeChartTrace.q1Real
  rw [hE₀, hE₁, hE₂]
  simp only [Complex.add_re]
  ring

end Bolza.KYBall.KYNativeZNativeQ1

#print axioms Bolza.KYBall.KYNativeZNativeQ1.q1_pullback
