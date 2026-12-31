/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceChartGram

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceAtlasVolume
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [RiemannianBundle (fun y : M => TangentSpace P y)] [MeasurableSpace M] [BorelSpace M]

/-- Coordinate volume computed from the actual installed metric in any actual smooth chart. -/
def coordinateVolume (c : OpenPartialHomeomorph M Plane) : Measure Plane :=
  volume.withDensity (fun p => ENNReal.ofReal (ThinPartSourceChartGram.density c.symm p))

/-- Supported actual original atlas Gram measure. Values of the inverse off its target are immaterial. -/
def chartMeasure (c : OpenPartialHomeomorph M Plane) : Measure M :=
  Measure.map c.symm ((coordinateVolume c).restrict c.target)

/-- A volume construction using only the installed metric and maximal original smooth atlas.
No hyperbolic covering, quotient, supplied area or compatibility predicate occurs in this definition. -/
def atlasVolume : Measure M :=
  ⨆ c : {c : OpenPartialHomeomorph M Plane // c ∈ IsManifold.maximalAtlas P ω M}, chartMeasure c.val

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z, e (ambientProjection Γ z) = pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) P pr z v) (mfderiv 𝓘(ℝ,ℂ) P pr z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
include h ep sm hg

/-- Continuity on the genuine chart target is sufficient for the supported inverse pushforward. -/
theorem inverse_aemeasurable (c : OpenPartialHomeomorph M Plane) (s : Set Plane)
    (hs : MeasurableSet s) (hsub : s ⊆ c.target) :
    AEMeasurable c.symm ((coordinateVolume c).restrict s) :=
  (c.continuousOn_symm.mono hsub).aemeasurable hs

/-- Actual density integrals on every measurable subset of the original chart target. -/
theorem coordinate_lintegral (c : OpenPartialHomeomorph M Plane)
    (hc : c ∈ IsManifold.maximalAtlas P ω M) (s : Set Plane)
    (hs : MeasurableSet s) (hsub : s ⊆ c.target) (F : Plane → ℝ≥0∞) :
    (∫⁻ p in s,F p ∂coordinateVolume c) =
      ∫⁻ p in s,ENNReal.ofReal (ThinPartSourceChartGram.density c.symm p)*F p := by
  rw [coordinateVolume,restrict_withDensity hs]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    ((ENNReal.continuous_ofReal.comp_continuousOn
      ((ThinPartSourceChartGram.density_continuousOn Γ h pr e ep sm hg c hc).mono hsub)).aemeasurable hs)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) F

/-- Actual restrictions use only target-supported inverse measurability, not a fictitious global chart inverse. -/
theorem chartMeasure_restrict (c : OpenPartialHomeomorph M Plane) (s : Set M) (hs : MeasurableSet s) :
    (chartMeasure c).restrict s = Measure.map c.symm
      ((coordinateVolume c).restrict (c.target ∩ c.symm ⁻¹' s)) := by
  rw [chartMeasure,Measure.restrict_map_of_aemeasurable
    (inverse_aemeasurable Γ h pr e ep sm hg c c.target c.open_target.measurableSet (subset_refl _)) hs,
    Measure.restrict_restrict' c.open_target.measurableSet,inter_comm]

/-- Restricting a derived source chart measure retains its literal original inverse and domain. -/
theorem sourceMeasure_restrict (z : ℍ) (s : Set M) (hs : MeasurableSet s) :
    (ThinPartSourceVolume.chartMeasure Γ h e z).restrict s =
      Measure.map (ThinPartSourceVolume.chart Γ h e z).symm
        ((ThinPartSourceVolume.coordinateVolume Γ h e z).restrict
          ((ThinPartSourceVolume.chart Γ h e z).target ∩ (ThinPartSourceVolume.chart Γ h e z).symm ⁻¹' s)) := by
  rw [ThinPartSourceVolume.chartMeasure,Measure.restrict_map
    (ThinPartSourceVolume.inverseChart_analytic Γ h pr e ep sm z).continuous.measurable hs,
    Measure.restrict_restrict ((ThinPartSourceVolume.inverseChart_analytic Γ h pr e ep sm z).continuous.measurable hs),inter_comm]

/-- The derived Jacobian gives actual measure equality on every arbitrary original smooth-chart overlap. -/
theorem chartMeasure_overlap (c : OpenPartialHomeomorph M Plane)
    (hc : c ∈ IsManifold.maximalAtlas P ω M) (z : ℍ) :
    (chartMeasure c).restrict (ThinPartSourceVolume.chart Γ h e z).source =
      (ThinPartSourceVolume.chartMeasure Γ h e z).restrict c.source := by
  let T := ThinPartSourceChartGram.transition Γ h e c z
  rw [chartMeasure_restrict Γ h pr e ep sm hg c _ (ThinPartSourceVolume.chart Γ h e z).open_source.measurableSet,
    sourceMeasure_restrict Γ h pr e ep sm hg z _ c.open_source.measurableSet]
  change Measure.map c.symm ((coordinateVolume c).restrict T.source) =
    Measure.map (ThinPartSourceVolume.chart Γ h e z).symm ((ThinPartSourceVolume.coordinateVolume Γ h e z).restrict T.target)
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map' hF.aemeasurable
    (inverse_aemeasurable Γ h pr e ep sm hg c T.source T.open_source.measurableSet (fun _ hp => hp.1)),
    lintegral_map hF (ThinPartSourceVolume.inverseChart_analytic Γ h pr e ep sm z).continuous.measurable,
    coordinate_lintegral Γ h pr e ep sm hg c hc T.source T.open_source.measurableSet (fun _ hp => hp.1),
    ThinPartSourceVolume.coordinateVolume_eq Γ h pr e ep sm hg z,
    ThinPartSourceChartGram.transition_lintegral Γ h pr e ep sm hg c hc z]
  apply setLIntegral_congr_fun T.open_source.measurableSet
  intro p hp
  dsimp only
  have hq : c.symm p ∈ (ThinPartSourceVolume.chart Γ h e z).source := hp.2
  exact congrArg (fun y : M => ENNReal.ofReal (ThinPartSourceChartGram.density c.symm p)*F y)
    ((ThinPartSourceVolume.chart Γ h e z).left_inv hq).symm

/-- Every actual original smooth chart has exactly the restriction of the global source Gram measure. -/
theorem chartMeasure_eq_restrict (c : OpenPartialHomeomorph M Plane)
    (hc : c ∈ IsManifold.maximalAtlas P ω M) :
    chartMeasure c = (ThinPartSourceVolume.metricVolume Γ h e).restrict c.source := by
  obtain ⟨S,hS,hcov⟩ := ThinPartSourceVolume.exists_countable_charts Γ h pr e ep sm hg
  have H : (chartMeasure c).restrict (⋃ z ∈ S,(ThinPartSourceVolume.chart Γ h e z).source) =
      ((ThinPartSourceVolume.metricVolume Γ h e).restrict c.source).restrict
        (⋃ z ∈ S,(ThinPartSourceVolume.chart Γ h e z).source) :=
    (Measure.restrict_biUnion_congr hS).mpr (fun z _ => by
      rw [chartMeasure_overlap Γ h pr e ep sm hg c hc z,
        Measure.restrict_comm (ThinPartSourceVolume.chart Γ h e z).open_source.measurableSet,
        ThinPartSourceVolume.metricVolume_chart Γ h pr e ep sm hg z])
  simpa only [hcov,Measure.restrict_univ] using H

/-- Actual source chart maps belong to the maximal original atlas by their already derived analytic laws. -/
theorem source_chart_maximal (z : ℍ) :
    ThinPartSourceVolume.chart Γ h e z ∈ IsManifold.maximalAtlas P ω M := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨fun q hq => (ThinPartSourceVolume.chart_analytic Γ h pr e ep sm z q hq).contMDiffWithinAt,
    (ThinPartSourceVolume.inverseChart_analytic Γ h pr e ep sm z).contMDiffOn⟩

/-- An actual source chart's independent atlas Gram construction is definitionally its old chart measure. -/
theorem source_chartMeasure (z : ℍ) :
    chartMeasure (ThinPartSourceVolume.chart Γ h e z) = ThinPartSourceVolume.chartMeasure Γ h e z := rfl

/-- Full original atlas Gram volume equals the proved source measure, with all local laws derived. -/
theorem atlasVolume_eq : atlasVolume (M := M) = ThinPartSourceVolume.metricVolume Γ h e := by
  apply le_antisymm
  · apply iSup_le
    intro c
    rw [chartMeasure_eq_restrict Γ h pr e ep sm hg c.val c.property]
    exact Measure.restrict_le_self
  · apply iSup_le
    intro z
    have H := le_iSup (fun c : {c : OpenPartialHomeomorph M Plane // c ∈ IsManifold.maximalAtlas P ω M} => chartMeasure c.val)
      ⟨ThinPartSourceVolume.chart Γ h e z,source_chart_maximal Γ h pr e ep sm hg z⟩
    rwa [source_chartMeasure Γ h pr e ep sm hg z] at H
end Bolza.ThinPartSourceAtlasVolume
