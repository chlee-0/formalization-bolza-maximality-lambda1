/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.NativeFundamentalDomain
import Bolza.Q1BDeckActionInstances.Proper

/-! Pushforward of one native Dirichlet cell to the actual quotient. -/

noncomputable section

namespace Bolza.BersCellMeasure

open Function MeasureTheory Set ThinPartEmbeddedCollar ThinPartAmbientCharts
open GluedCurve ThinPartFermi
open scoped ENNReal UpperHalfPlane Manifold ContDiff

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)

private theorem orbit_branch (z w : ℍ) (hw : ambientProjection Γ w ∈ (branch Γ h z).source) :
    ∃! g : Γ, (g : ℍ ≃ᵢ ℍ) w ∈ (branch Γ h z).target := by
  let b := branch Γ h z
  have hp : ambientProjection Γ (b (ambientProjection Γ w)) = ambientProjection Γ w :=
    branch_section Γ h z _ hw
  obtain ⟨g, hg⟩ := (ambientProjection_eq_iff Γ _ _).mp hp.symm
  have hgt : (g : ℍ ≃ᵢ ℍ) w ∈ b.target := by
    rw [hg]
    exact b.map_source hw
  refine ⟨g, hgt, ?_⟩
  intro k hk
  have he : (k : ℍ ≃ᵢ ℍ) w = (g : ℍ ≃ᵢ ℍ) w := by
    apply b.symm.injOn hk hgt
    change (branch Γ h z).symm _ = (branch Γ h z).symm _
    rw [branch_symm]
    exact (projection_invariant Γ k w).trans (projection_invariant Γ g w).symm
  have hfix : (((g⁻¹ * k : Γ) : ℍ ≃ᵢ ℍ)) w = w := by
    change (g : ℍ ≃ᵢ ℍ).symm ((k : ℍ ≃ᵢ ℍ) w) = w
    rw [he, (g : ℍ ≃ᵢ ℍ).symm_apply_apply]
  have hone := localDisjoint_free Γ h (g⁻¹ * k) w hfix
  simpa only [mul_inv_cancel_left, mul_one] using congrArg (g * ·) hone

private theorem sum_branch [Countable Γ] (z : ℍ) (E : Set (Ambient Γ)) (w : ℍ) :
    (∑' g : Γ, ((branch Γ h z).target ∩ ambientProjection Γ ⁻¹' E).indicator
      (1 : ℍ → ℝ≥0∞) ((g : ℍ ≃ᵢ ℍ) w)) =
      (ambientProjection Γ ⁻¹' (E ∩ (branch Γ h z).source)).indicator
        (1 : ℍ → ℝ≥0∞) w := by
  classical
  let b := branch Γ h z
  by_cases hw : ambientProjection Γ w ∈ E ∩ b.source
  · obtain ⟨g, hg, huniq⟩ := orbit_branch Γ h z w hw.2
    have hg' : (g : ℍ ≃ᵢ ℍ) w ∈ b.target ∩ ambientProjection Γ ⁻¹' E :=
      ⟨hg, by simpa only [mem_preimage, projection_invariant] using hw.1⟩
    have hw' : w ∈ ambientProjection Γ ⁻¹' (E ∩ (branch Γ h z).source) := hw
    have hother (k : Γ) (hk : k ≠ g) :
        (b.target ∩ ambientProjection Γ ⁻¹' E).indicator
          (1 : ℍ → ℝ≥0∞) ((k : ℍ ≃ᵢ ℍ) w) = 0 :=
      by
        apply indicator_of_notMem
        intro he
        have htarget : (k : ℍ ≃ᵢ ℍ) w ∈ b.target := he.1
        exact hk (huniq k htarget)
    rw [tsum_eq_single g hother, indicator_of_mem hg', indicator_of_mem hw']
    simp only [Pi.one_apply]
  · have hw' : w ∉ ambientProjection Γ ⁻¹' (E ∩ (branch Γ h z).source) := hw
    rw [indicator_of_notMem hw']
    have hzero (g : Γ) : (b.target ∩ ambientProjection Γ ⁻¹' E).indicator
        (1 : ℍ → ℝ≥0∞) ((g : ℍ ≃ᵢ ℍ) w) = 0 := by
      apply indicator_of_notMem
      intro hg
      apply hw
      refine ⟨?_, ?_⟩
      · simpa only [mem_preimage, projection_invariant] using hg.2
      · have hs := b.map_target hg.1
        change (branch Γ h z).symm ((g : ℍ ≃ᵢ ℍ) w) ∈ b.source at hs
        rwa [branch_symm, projection_invariant] at hs
    change (∑' g : Γ, (b.target ∩ ambientProjection Γ ⁻¹' E).indicator
      (1 : ℍ → ℝ≥0∞) ((g : ℍ ≃ᵢ ℍ) w)) = 0
    simp only [hzero, tsum_zero]

private theorem branch_application (G : WPNativeBolzaEvaluation.Geometry) (o z : ℍ)
    (E : Set (Ambient G.group)) (hE : MeasurableSet E) :
    (Measure.map (ambientProjection G.group) (volume.restrict
      (ThinPartNativeDirichlet.cell G.group o))).restrict (branch G.group G.disjoint z).source E =
      ((ThinPartAmbientVolume.metricVolume G.group G.disjoint).restrict
        (branch G.group G.disjoint z).source) E := by
  letI := action G.group
  letI := SpectralTrace.NativeFundamentalDomain.bolza_countable G
  letI := Q1BDeckActionInstances.Proper.continuousConstSMul G
  letI := SpectralTrace.NativeDeckVolume.invariant G.group G.disjoint G.analytic
  let b := branch G.group G.disjoint z
  let p := ambientProjection G.group
  let ν : Measure ℍ := volume.restrict (ThinPartNativeDirichlet.cell G.group o)
  let U := b.target ∩ p ⁻¹' E
  have hp : Measurable p := (ambientProjection_continuous G.group).measurable
  have hV : MeasurableSet (p ⁻¹' (E ∩ b.source)) := (hE.inter b.open_source.measurableSet).preimage hp
  have hU : MeasurableSet U := b.open_target.measurableSet.inter (hE.preimage hp)
  have hbranch := ThinPartAmbientVolume.projection_branch_measurePreserving G.group G.disjoint G.analytic z
  change ((Measure.map p ν).restrict b.source) E = _
  rw [Measure.restrict_apply hE, Measure.map_apply hp (hE.inter b.open_source.measurableSet),
    ← hbranch.map_eq, Measure.map_apply hp hE, Measure.restrict_apply (hE.preimage hp), inter_comm (p ⁻¹' E)]
  rw [← lintegral_indicator_one hV, ← lintegral_indicator_one hU]
  have hfund := (SpectralTrace.NativeFundamentalDomain.bolza G o).2.1
  rw [hfund.lintegral_eq_tsum'' (U.indicator (1 : ℍ → ℝ≥0∞))]
  have hind : Measurable (U.indicator (1 : ℍ → ℝ≥0∞)) :=
    measurable_const.indicator hU
  have hm (g : G.group) : Measurable (fun w : ℍ => U.indicator (1 : ℍ → ℝ≥0∞) (g • w)) :=
    hind.comp (measurable_id.const_smul g)
  change (∫⁻ w, (p ⁻¹' (E ∩ b.source)).indicator (1 : ℍ → ℝ≥0∞) w ∂ν) =
    ∑' g : G.group, ∫⁻ w, U.indicator (1 : ℍ → ℝ≥0∞) (g • w) ∂ν
  rw [← lintegral_tsum (μ := ν) (fun g => (hm g).aemeasurable)]
  exact lintegral_congr fun w => (sum_branch G.group G.disjoint z E w).symm

/-- Closed Dirichlet cell area pushes to the native ambient quotient measure. -/
theorem ambient_cell_measure (G : WPNativeBolzaEvaluation.Geometry) (o : ℍ) :
    Measure.map (ambientProjection G.group) (volume.restrict
      (ThinPartNativeDirichlet.cell G.group o)) =
      ThinPartAmbientVolume.metricVolume G.group G.disjoint := by
  apply ThinPartAmbientVolume.metricVolume_unique G.group G.disjoint G.analytic
  intro z
  rw [localChart_source, ← ThinPartAmbientVolume.metricVolume_chart G.group G.disjoint G.analytic,
    localChart_source]
  exact Measure.ext fun E hE => branch_application G o z E hE

/-- The same cell pushes to the metric's original-source Gram volume. -/
theorem source_cell_measure (G : WPNativeBolzaEvaluation.Geometry) (o : ℍ) :
    Measure.map G.projection (volume.restrict (ThinPartNativeDirichlet.cell G.group o)) =
      LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint G.quotient := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold 𝓘(ℝ, Plane) ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hp : (G.quotient : Ambient G.group → Space) ∘ ambientProjection G.group =
      G.projection := funext G.projection_eq
  rw [← hp, ← Measure.map_map G.quotient.continuous.measurable
    (ambientProjection_continuous G.group).measurable, ambient_cell_measure G o]
  exact ThinPartSourceVolume.map_metricVolume G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback)

end Bolza.BersCellMeasure

#print axioms Bolza.BersCellMeasure.ambient_cell_measure
#print axioms Bolza.BersCellMeasure.source_cell_measure
