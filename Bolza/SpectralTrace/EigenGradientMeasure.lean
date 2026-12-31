/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientChart
import Bolza.SpectralTrace.EigenTransportIntegral

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientMeasure

open GluedCurve MeasureTheory Set
open scoped ENNReal UpperHalfPlane
open EigenRegularityCoordinates EigenRegularityNative EigenTransportCoordinates
open EigenTransportArea EigenTransportChart EigenTransportIntegral EigenTransportRestriction
open EigenGradientChart
open ThinPartAmbientCharts (branch)
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

theorem liftPoint_continuousOn (G : Geometry) (z : ℍ) :
    ContinuousOn (liftPoint G) (sheet G z) := by
  apply G.localDiffeo.contMDiff.continuous.comp_continuousOn
  apply UpperHalfPlane.ofComplex.continuousOn.comp
    coordinates.symm.continuous.continuousOn
  intro p hp
  have h : 0 < (coordinates.symm p).im := sheet_subset_upper G z hp
  exact UpperHalfPlane.ofComplex.map_target (mem_univ (⟨coordinates.symm p, h⟩ : ℍ))

theorem liftPoint_mem (G : Geometry) (z : ℍ) {p : Plane} (hp : p ∈ sheet G z) :
    liftPoint G p ∈ source G z := by
  obtain ⟨w, hw, rfl⟩ := hp
  simpa only [liftPoint, planePoint_leftInverse] using EigenTransportTest.source_projection_mem G z w hw

theorem liftPoint_map (G : Geometry) (z : ℍ) :
    Measure.map (liftPoint G) (planeArea.restrict (sheet G z)) =
      (nativeVolume G).restrict (source G z) := by
  have h := (liftPoint_continuousOn G z).aemeasurable (sheet_open G z).measurableSet
    (μ := planeArea)
  have hp := (planePoint_restrict (branch G.group G.disjoint z).target).map_eq
  change Measure.map planePoint (volume.restrict (branch G.group G.disjoint z).target) =
    planeArea.restrict (sheet G z) at hp
  rw [← hp] at h ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h (planePoint_openEmbedding.measurableEmbedding.measurable.aemeasurable)]
  have he : liftPoint G ∘ planePoint = G.projection := by
    funext w
    exact congrArg G.projection (planePoint_leftInverse w)
  rw [he]
  exact (projection_measurePreserving G z).map_eq

theorem density_nonneg (p : Plane) : 0 ≤ density p := div_nonneg zero_le_one (sq_nonneg _)

theorem density_pos {p : Plane} (hp : p ∈ upper) : 0 < density p :=
  div_pos zero_lt_one (pow_pos hp 2)

theorem density_measurable : Measurable density :=
  measurable_const.div (height_smooth.continuous.measurable.pow_const 2)

theorem area_restrict_eq {s : Set Plane} (hm : MeasurableSet s) (hs : s ⊆ upper) :
    planeArea.restrict s = (volume.restrict s).withDensity (fun p => ENNReal.ofReal (density p)) := by
  rw [planeArea, restrict_withDensity hm, Measure.restrict_restrict hm, inter_eq_left.mpr hs] <;> rfl

theorem integrable_density {s : Set Plane} (hm : MeasurableSet s) (hs : s ⊆ upper)
    {f : Plane → ℝ} (hf : Integrable f (planeArea.restrict s)) :
    Integrable (fun p => density p * f p) (volume.restrict s) := by
  rw [area_restrict_eq hm hs] at hf
  simpa only [ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' density_measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hf

end Bolza.SpectralTrace.EigenGradientMeasure
