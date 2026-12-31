/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientMeasure
import Bolza.SpectralTrace.EigenGradientField
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientFieldLp

open Bundle Filter GluedCurve MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenRegularityNative EigenTransportChart EigenTransportArea
open EigenGradientChart EigenGradientChartAnalytic EigenGradientMeasure EigenGradientField
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A

theorem planarGradient_measurableOn (z : ℍ) :
    letI := gR
    ∀ u : H, Measurable (fun p : sheet G z => planarGradient G A z u p) := by
  letI := gR
  intro u
  letI : MeasurableSpace (TangentBundle P Space) := borel _
  letI : BorelSpace (TangentBundle P Space) := ⟨rfl⟩
  let s : Set (TangentBundle P Space) := {v | v.1 ∈ (chart G z).source}
  have ht : ContinuousOn (fun v : TangentBundle P Space =>
      mfderiv P P (chart G z) v.1 v.2) s := by
    intro v hv
    have hd : ContinuousAt (tangentMap P P (chart G z)) v :=
      (contMDiffAt_of_mem_maximalAtlas (chart_maximal G z) hv).continuousAt_tangentMap (by simp)
    exact (continuous_snd.continuousAt.comp
      ((tangentBundleModelSpaceHomeomorph P).continuous.continuousAt.comp hd)).continuousWithinAt
  have hg : Measurable (fun q => (⟨q, grad u q⟩ : TangentBundle P Space)) :=
    (ThinPartSourceH1.gradient_spec G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A u).1
  have hl : Measurable (fun p : sheet G z => liftPoint G p) :=
    (liftPoint_continuousOn G z).restrict.measurable
  have hm := ht.restrict.measurable.comp ((hg.comp hl).subtype_mk
    (h := fun p => by
      change liftPoint G p ∈ (chart G z).source
      rw [chart_source]
      exact liftPoint_mem G z p.property))
  exact (density_measurable.comp measurable_subtypeVal).smul (realCoordinates.symm.continuous.measurable.comp hm)

theorem planarGradient_memLp (z : ℍ) :
    letI := gR
    ∀ u : H, MemLp (planarGradient G A z u) 2 (volume.restrict (sheet G z)) := by
  letI := gR
  intro u
  let f : Space → ℝ := fun q => (@norm (TangentSpace P q) _ (grad u q)) ^ 2
  have hf : Integrable f (nativeVolume G) :=
    (ThinPartSourceH1.gradient_spec G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A u).2.1
  have hi := hf.restrict (s := source G z)
  rw [← liftPoint_map G z] at hi
  have hl := (liftPoint_continuousOn G z).aemeasurable (sheet_open G z).measurableSet
    (μ := planeArea)
  have hp := integrable_density (sheet_open G z).measurableSet (sheet_subset_upper G z)
    ((integrable_map_measure hi.aestronglyMeasurable hl).mp hi)
  have hm := aemeasurable_restrict_of_measurable_subtype (μ := (volume : Measure Plane))
    (sheet_open G z).measurableSet (planarGradient_measurableOn G A z u)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine hp.congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (sheet_open G z).measurableSet]
    with p h
  exact (planarGradient_norm G A z u p h).symm

end Bolza.SpectralTrace.EigenGradientFieldLp
