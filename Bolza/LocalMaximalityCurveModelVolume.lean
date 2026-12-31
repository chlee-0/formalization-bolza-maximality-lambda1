/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityModelVolume
public import Bolza.LocalMaximalityCurveVolume
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveModelVolume
open Topology Set MeasureTheory Bundle
open scoped Manifold ContDiff ENNReal
open GluedCurve
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)

/-- The two actual affine images give a countable open cover. -/
theorem second_countable : SecondCountableTopology Space := by
  let U : Bool → Set Space := fun i => Set.range (inclusion i)
  letI : ∀ i : Bool, SecondCountableTopology (U i) := fun i =>
    (inclusion_openEmbedding i).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun i => (inclusion_openEmbedding i).isOpen_range)
  ext p
  simp only [U,Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
  exact inclusion_cover p

/-- This auxiliary distance retains the original glued topology; it is not the Riemannian metric. -/
abbrev baseMetric : MetricSpace Space := by
  letI := second_countable
  exact TopologicalSpace.metrizableSpaceMetric Space

theorem baseMetric_topology : baseMetric.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace Space) := by
  with_reducible_and_instances rfl

variable (gC : RiemannianBundle (fun p : Space => TangentSpace C p))

def realChartMeasure (c : OpenPartialHomeomorph Space ThinPartFermi.Plane) : Measure Space := by
  letI := baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  exact ThinPartSourceAtlasVolume.chartMeasure c

def realAtlasVolume : Measure Space := by
  letI := baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  exact ThinPartSourceAtlasVolume.atlasVolume

theorem gram_transport (c : OpenPartialHomeomorph Space ℂ)
    (hc : c ∈ IsManifold.maximalAtlas C ω Space) (z : ℂ) (hz : z ∈ c.target) :
    letI := baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    ThinPartSourceChartGram.gram (ThinPartRealModel.chart c).symm (ThinPartRealModel.coordinates z) =
      LocalMaximalityCurveVolume.gram gC c.symm z := by
  letI := baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  ext a b
  change inner ℝ (mfderiv P P (c.symm ∘ ThinPartRealModel.coordinates.symm) (ThinPartRealModel.coordinates z) (ThinPartFermiMetricVolume.coordinateVector a))
    (mfderiv P P (c.symm ∘ ThinPartRealModel.coordinates.symm) (ThinPartRealModel.coordinates z) (ThinPartFermiMetricVolume.coordinateVector b)) = _
  simpa only [LocalMaximalityModelAtlas.coordinate_basis,LocalMaximalityCurveVolume.gram] using
    LocalMaximalityModelAtlas.parameter_inner (gC := gC) c.symm z
      ((contMDiffAt_symm_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp))
      (ThinPartFermiMetricVolume.coordinateVector a) (ThinPartFermiMetricVolume.coordinateVector b)

theorem density_transport (c : OpenPartialHomeomorph Space ℂ)
    (hc : c ∈ IsManifold.maximalAtlas C ω Space) (z : ℂ) (hz : z ∈ c.target) :
    letI := baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    ThinPartSourceChartGram.density (ThinPartRealModel.chart c).symm (ThinPartRealModel.coordinates z) =
      LocalMaximalityCurveVolume.density gC c.symm z := by
  letI := baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  exact congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => Real.sqrt G.det) (gram_transport gC c hc z hz)

theorem coordinate_measure_transport (c : OpenPartialHomeomorph Space ℂ)
    (hc : c ∈ IsManifold.maximalAtlas C ω Space) :
    letI := baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    Measure.map ThinPartRealModel.coordinates ((LocalMaximalityCurveVolume.coordinateVolume gC c).restrict c.target) =
      (ThinPartSourceAtlasVolume.coordinateVolume (ThinPartRealModel.chart c)).restrict
        (ThinPartRealModel.chart c).target := by
  letI := baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  have he : (Complex.measurableEquivRealProd : ℂ → ThinPartFermi.Plane) =
      ThinPartRealModel.coordinates := by funext z; rfl
  have H := LocalMaximalityModelVolume.map_equiv_supported Complex.measurableEquivRealProd
    (volume : Measure ℂ) c.target c.open_target.measurableSet
    (fun z => ENNReal.ofReal (LocalMaximalityCurveVolume.density gC c.symm z))
    (fun u => ENNReal.ofReal (ThinPartSourceChartGram.density (ThinPartRealModel.chart c).symm u))
    (fun z hz => by rw [he,density_transport gC c hc z hz])
  rw [Complex.volume_preserving_equiv_real_prod.map_eq] at H
  simpa only [ThinPartRealModel.chart_target,LocalMaximalityCurveVolume.coordinateVolume,
    ThinPartSourceAtlasVolume.coordinateVolume,he] using H

theorem chartMeasure_transport (c : OpenPartialHomeomorph Space ℂ)
    (hc : c ∈ IsManifold.maximalAtlas C ω Space) :
    realChartMeasure gC (ThinPartRealModel.chart c) = LocalMaximalityCurveVolume.chartMeasure gC c := by
  letI := baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  change Measure.map (ThinPartRealModel.chart c).symm
    ((ThinPartSourceAtlasVolume.coordinateVolume (ThinPartRealModel.chart c)).restrict
      (ThinPartRealModel.chart c).target) = _
  have Hpsi : AEMeasurable (ThinPartRealModel.chart c).symm
      (Measure.map ThinPartRealModel.coordinates ((LocalMaximalityCurveVolume.coordinateVolume gC c).restrict c.target)) := by
    rw [coordinate_measure_transport gC c hc]
    exact (ThinPartRealModel.chart c).continuousOn_symm.aemeasurable
      (ThinPartRealModel.chart c).open_target.measurableSet
  rw [← coordinate_measure_transport gC c hc,
    AEMeasurable.map_map_of_aemeasurable Hpsi ThinPartRealModel.coordinates.continuous.measurable.aemeasurable]
  change Measure.map ((ThinPartRealModel.chart c).symm ∘ ThinPartRealModel.coordinates) _ =
    Measure.map c.symm _
  congr 1

/-- The original real-Plane atlas measure agrees with the independently defined complex atlas measure. -/
theorem atlasVolume_transport : realAtlasVolume gC = LocalMaximalityCurveVolume.atlasVolume gC := by
  letI := baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  change (⨆ c : {c : OpenPartialHomeomorph Space ThinPartFermi.Plane // c ∈ IsManifold.maximalAtlas P ω Space},
    realChartMeasure gC c.val) = _
  unfold LocalMaximalityCurveVolume.atlasVolume
  apply le_antisymm
  · apply iSup_le
    intro c
    have hc := LocalMaximalityModelAtlas.complexChart_maximal c.val c.property
    have H := chartMeasure_transport gC (LocalMaximalityModelAtlas.complexChart c.val) hc
    rw [LocalMaximalityModelAtlas.chart_complexChart] at H
    rw [H]
    exact le_iSup (fun d : {d : OpenPartialHomeomorph Space ℂ // d ∈ IsManifold.maximalAtlas C ω Space} =>
      LocalMaximalityCurveVolume.chartMeasure gC d.val) ⟨_,hc⟩
  · apply iSup_le
    intro c
    rw [← chartMeasure_transport gC c.val c.property]
    exact le_iSup (fun d : {d : OpenPartialHomeomorph Space ThinPartFermi.Plane // d ∈ IsManifold.maximalAtlas P ω Space} =>
      realChartMeasure gC d.val) ⟨ThinPartRealModel.chart c.val,LocalMaximalityModelAtlas.chart_maximal c.val c.property⟩
section Scale
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace C p)]

/-- The accepted relative-density law now uses the literal original real-Plane atlas volume. -/
theorem realAtlasVolume_scale
    (mu : ∀ i k, FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
    (cover : MeasurableFrame.Cover) (rho : ∀ i k, FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho)
    (hbase : ∀ p (v w : TangentSpace C p), g0.g.inner p v w = FrameChange.assembledMetric cover rho p v w)
    (phi : Space → ℝ) (hsmall : ∀ p, ‖BeltramiEnergy.selected cover mu p‖ < 1)
    (hmeas : Measurable (LocalMaximalityCurveVolume.areaRatio mu cover phi)) :
    realAtlasVolume (LocalMaximalityCurveMetric.bundle mu hc cover phi hsmall) =
      (realAtlasVolume g0).withDensity (fun p => ENNReal.ofReal (LocalMaximalityCurveVolume.areaRatio mu cover phi p)) := by
  rw [atlasVolume_transport,atlasVolume_transport]
  exact LocalMaximalityCurveVolume.atlasVolume_scale mu hc cover rho hr hbase phi hsmall hmeas
end Scale
end Bolza.LocalMaximalityCurveModelVolume
