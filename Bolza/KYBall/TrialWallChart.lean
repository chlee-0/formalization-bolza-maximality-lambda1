/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.ThinPartSheetBudgets

/-! Native volume transport on a measurable piece of a trial chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.TrialWallChart

open Bundle GluedCurve MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)

local notation "P" => 𝓘(ℝ, Plane)
local notation "μ[" G "]" => BolzaSpectralInput.nativeVolume G

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- Pull a native almost-everywhere statement back to ordinary planar volume
on a chart target with strictly positive Gram density. -/
theorem ae_chart_inverse (G : Geometry) (c : OpenPartialHomeomorph Space Plane)
    (hc : c ∈ IsManifold.maximalAtlas P ω Space)
    (hpos : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      ∀ p ∈ c.target, 0 < ThinPartSourceChartGram.density c.symm p)
    {Q : Space → Prop} (hQ : ∀ᵐ y ∂μ[G], Q y) :
    ∀ᵐ p ∂volume.restrict c.target, Q (c.symm p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  have hT := c.open_target.measurableSet
  have hInv := ThinPartSourceAtlasVolume.inverse_aemeasurable G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo hg c c.target hT Subset.rfl
  have hWeighted : ∀ᵐ p ∂(ThinPartSourceAtlasVolume.coordinateVolume c).restrict c.target,
      Q (c.symm p) := by
    apply ae_of_ae_map hInv
    change ∀ᵐ y ∂ThinPartSourceAtlasVolume.chartMeasure c, Q y
    rw [ThinPartSourceAtlasVolume.chartMeasure_eq_restrict G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo hg c hc]
    exact ae_restrict_of_ae hQ
  rw [ThinPartSourceAtlasVolume.coordinateVolume, restrict_withDensity hT] at hWeighted
  have hMeas : AEMeasurable (fun p => ENNReal.ofReal (ThinPartSourceChartGram.density c.symm p))
      (volume.restrict c.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (ThinPartSourceChartGram.density_continuousOn G.group G.disjoint G.projection
        G.quotient G.projection_eq G.localDiffeo hg c hc)).aemeasurable hT
  filter_upwards [ae_restrict_mem hT, (ae_withDensity_iff' hMeas).mp hWeighted] with p hp h
  exact h (ENNReal.ofReal_pos.mpr (hpos p hp)).ne'

/-- Transfer a measurable readout using the native Gram density of the same chart. -/
theorem gram_setIntegral (G : Geometry)
    (c : OpenPartialHomeomorph Space Plane)
    (hc : c ∈ IsManifold.maximalAtlas P ω Space)
    (E : Plane → ℝ) (S : Set Space) (T : Set Plane)
    (hS : MeasurableSet S) (hs : S ⊆ c.source)
    (hT : MeasurableSet T) (ht : T = c.target ∩ c.symm ⁻¹' S)
    (F : Space → ℝ) (hF : AEStronglyMeasurable F μ[G])
    (hRead : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      ∀ᵐ p ∂volume.restrict T, ThinPartSourceChartGram.density c.symm p * F (c.symm p) = E p) :
    (∫ y in S, F y ∂μ[G]) = ∫ p in T, E p := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  have htgt : T ⊆ c.target := by rw [ht]; exact inter_subset_left
  have hMap : μ[G].restrict S = Measure.map c.symm
      ((ThinPartSourceAtlasVolume.coordinateVolume c).restrict T) := by
    have hr := ThinPartSourceAtlasVolume.chartMeasure_restrict G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo hg c S hS
    rw [ThinPartSourceAtlasVolume.chartMeasure_eq_restrict G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo hg c hc,
      Measure.restrict_restrict hS, inter_eq_left.mpr hs, ← ht] at hr
    exact hr
  have hMeas : AEStronglyMeasurable F (μ[G].restrict S) :=
    hF.mono_measure Measure.restrict_le_self
  rw [hMap] at hMeas
  rw [show (∫ y in S, F y ∂μ[G]) = ∫ y, F y ∂μ[G].restrict S from rfl, hMap,
    integral_map (ThinPartSourceAtlasVolume.inverse_aemeasurable G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo hg c T hT htgt) hMeas]
  change (∫ p in T, F (c.symm p) ∂ThinPartSourceAtlasVolume.coordinateVolume c) = _
  rw [ThinPartSourceAtlasVolume.coordinateVolume]
  have hw : AEMeasurable (fun p => ENNReal.ofReal (ThinPartSourceChartGram.density c.symm p))
      (volume.restrict T) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((ThinPartSourceChartGram.density_continuousOn G.group G.disjoint G.projection
        G.quotient G.projection_eq G.localDiffeo hg c hc).mono htgt)).aemeasurable hT
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hw
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (fun p => F (c.symm p)) hT]
  apply integral_congr_ae
  filter_upwards [hRead] with p hp
  have hn : 0 ≤ ThinPartSourceChartGram.density c.symm p := Real.sqrt_nonneg _
  rw [ENNReal.toReal_ofReal hn, smul_eq_mul]
  exact hp

/-- Transfer an almost everywhere conformal readout on a measurable patch.
The volume coefficient comes from the native Gram metric of the same chart. -/
theorem conformal_setIntegral (G : Geometry)
    (c : OpenPartialHomeomorph Space Plane)
    (hc : c ∈ IsManifold.maximalAtlas P ω Space)
    (q E : Plane → ℝ) (S : Set Space) (T : Set Plane)
    (hS : MeasurableSet S) (hs : S ⊆ c.source)
    (hT : MeasurableSet T) (ht : T = c.target ∩ c.symm ⁻¹' S)
    (hq : ∀ p ∈ T, 0 ≤ q p)
    (hmetric : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      ∀ p ∈ T, ∀ u v : Plane,
        inner ℝ (mfderiv P P c.symm p u) (mfderiv P P c.symm p v) =
          q p * (u.1 * v.1 + u.2 * v.2))
    (F : Space → ℝ) (hF : AEStronglyMeasurable F μ[G])
    (hRead : ∀ᵐ p ∂volume.restrict T, q p * F (c.symm p) = E p) :
    (∫ y in S, F y ∂μ[G]) = ∫ p in T, E p := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  apply gram_setIntegral G c hc E S T hS hs hT ht F hF
  filter_upwards [ae_restrict_mem hT, hRead] with p hp hRead
  rw [ThinPartSheetBudgets.conformal_density c.symm p (q p) (hq p hp) (hmetric p hp)]
  exact hRead

end Bolza.KYBall.TrialWallChart

#print axioms Bolza.KYBall.TrialWallChart.gram_setIntegral
#print axioms Bolza.KYBall.TrialWallChart.conformal_setIntegral
#print axioms Bolza.KYBall.TrialWallChart.ae_chart_inverse
