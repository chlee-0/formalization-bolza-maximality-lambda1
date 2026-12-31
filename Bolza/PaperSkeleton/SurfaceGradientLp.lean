/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceGradient
import Bolza.SpectralTrace.EigenGradientMeasure
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section

namespace Bolza.PaperSkeleton.Model.SurfaceGradientLp

open Bundle MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff Manifold UpperHalfPlane
open SurfacePatch SurfaceTest SurfaceGradientChart SurfaceGradient
open YangYau.ComplexAtlasCharts (realChart)
open YangYau.ComplexAtlasRealCompatibility (realChart_maximal)
open SpectralTrace.EigenRegularityCoordinates SpectralTrace.EigenTransportCoordinates
open SpectralTrace.EigenTransportArea SpectralTrace.EigenTransportRestriction
open SpectralTrace.EigenGradientChart (realCoordinates density)
open SpectralTrace.EigenGradientMeasure (density_measurable integrable_density)
open ThinPartAmbientCharts (branch)

variable (G : Surface) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A

private theorem chartPoint_continuousOn (z : ℍ) : ContinuousOn (chartPoint G z) (sheet G z) := by
  apply (realChart G z).continuousOn_symm.comp realCoordinates.continuous.continuousOn
  intro p hp
  rw [chart_target]
  exact ⟨p, hp, rfl⟩

/-- The inverse chart carries restricted hyperbolic area to the native patch measure. -/
theorem chartPoint_map (z : ℍ) :
    Measure.map (chartPoint G z) (planeArea.restrict (sheet G z)) =
      (Model.volume G).restrict (source G z) := by
  have h := (chartPoint_continuousOn G z).aemeasurable (sheet_open G z).measurableSet
    (μ := planeArea)
  have hp := (planePoint_restrict (branch G.group G.disjoint z).target).map_eq
  change Measure.map planePoint ((MeasureTheory.volume : Measure ℍ).restrict
      (branch G.group G.disjoint z).target) = planeArea.restrict (sheet G z) at hp
  rw [← hp] at h ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h
    planePoint_openEmbedding.measurableEmbedding.measurable.aemeasurable]
  have he : chartPoint G z ∘ planePoint =ᵐ[(MeasureTheory.volume : Measure ℍ).restrict
      (branch G.group G.disjoint z).target] G.projection := by
    filter_upwards [ae_restrict_mem (μ := (MeasureTheory.volume : Measure ℍ))
      (branch G.group G.disjoint z).open_target.measurableSet] with w hw
    change chartPoint G z (planePoint w) = G.projection w
    change (realChart G z).symm (realCoordinates (planePoint w)) = G.projection w
    rw [chart_symm_on_sheet G z (show planePoint w ∈ sheet G z from ⟨w, hw, rfl⟩),
      planePoint_leftInverse]
  exact (Measure.map_congr he).trans (projection_measurePreserving G z).map_eq

theorem planarGradient_measurableOn (z : ℍ) (u : H) :
    Measurable (fun p : sheet G z => planarGradient G A z u p) := by
  letI : MeasurableSpace (TangentBundle P G.carrier) := borel _
  letI : BorelSpace (TangentBundle P G.carrier) := ⟨rfl⟩
  let s : Set (TangentBundle P G.carrier) := {v | v.1 ∈ (realChart G z).source}
  have ht : ContinuousOn (fun v : TangentBundle P G.carrier =>
      mfderiv P P (realChart G z) v.1 v.2) s := by
    intro v hv
    have hd : ContinuousAt (tangentMap P P (realChart G z)) v :=
      (contMDiffAt_of_mem_maximalAtlas (realChart_maximal G z) hv).continuousAt_tangentMap (by simp)
    exact (continuous_snd.continuousAt.comp
      ((tangentBundleModelSpaceHomeomorph P).continuous.continuousAt.comp hd)).continuousWithinAt
  have hg : Measurable (fun q => (⟨q, grad u q⟩ : TangentBundle P G.carrier)) :=
    (ThinPartSourceH1.gradient_spec G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo G.pullback A u).1
  have hq := (chartPoint_continuousOn G z).restrict.measurable
  have hm := ht.restrict.measurable.comp ((hg.comp hq).subtype_mk
    (h := fun p => by
      change chartPoint G z p ∈ (realChart G z).source
      apply (realChart G z).map_target
      rw [chart_target]
      exact ⟨(p : Plane), p.property, rfl⟩))
  exact (density_measurable.comp measurable_subtypeVal).smul
    (realCoordinates.symm.continuous.measurable.comp hm)

/-- The transformed weak gradient has finite square norm on the Euclidean sheet. -/
theorem planarGradient_memLp (z : ℍ) (u : H) :
    MemLp (planarGradient G A z u) 2 ((MeasureTheory.volume : Measure Plane).restrict (sheet G z)) := by
  let f : G.carrier → ℝ := fun q => (@norm (TangentSpace P q) _ (grad u q)) ^ 2
  have hf : Integrable f (Model.volume G) := by
    rw [Model.volume, ThinPartSourceAtlasVolume.atlasVolume_eq G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo G.pullback]
    exact (ThinPartSourceH1.gradient_spec G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo G.pullback A u).2.1
  have hi := hf.restrict (s := source G z)
  rw [← chartPoint_map G z] at hi
  have hl := (chartPoint_continuousOn G z).aemeasurable (sheet_open G z).measurableSet
    (μ := planeArea)
  have hp := integrable_density (sheet_open G z).measurableSet (sheet_subset_upper G z)
    ((integrable_map_measure hi.aestronglyMeasurable hl).mp hi)
  have hm := aemeasurable_restrict_of_measurable_subtype (μ := (MeasureTheory.volume : Measure Plane))
    (sheet_open G z).measurableSet (planarGradient_measurableOn G A z u)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine hp.congr ?_
  filter_upwards [ae_restrict_mem (μ := (MeasureTheory.volume : Measure Plane))
    (sheet_open G z).measurableSet] with p hp
  exact (planarGradient_norm G A z u p hp).symm

end Bolza.PaperSkeleton.Model.SurfaceGradientLp

#print axioms Bolza.PaperSkeleton.Model.SurfaceGradientLp.chartPoint_map
#print axioms Bolza.PaperSkeleton.Model.SurfaceGradientLp.planarGradient_measurableOn
#print axioms Bolza.PaperSkeleton.Model.SurfaceGradientLp.planarGradient_memLp
