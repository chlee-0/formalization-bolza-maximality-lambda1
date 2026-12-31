/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenTransportRestriction
import Bolza.SpectralTrace.EigenTransportChart

noncomputable section

namespace Bolza.SpectralTrace.EigenTransportIntegral

open Bundle GluedCurve MeasureTheory Set
open scoped ENNReal Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenTransportCoordinates EigenTransportArea EigenTransportChart EigenRegularityNative
open EigenTransportRestriction
open ThinPartAmbientCharts (branch)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : WPNativeBolzaEvaluation.Geometry)

/-- Restricted original measure comes from restricted library volume on the specified branch. -/
theorem projection_measurePreserving (z : ℍ) :
    MeasurePreserving G.projection (volume.restrict (branch G.group G.disjoint z).target)
      ((nativeVolume G).restrict (source G z)) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hq := ThinPartSourceVolume.measurePreserving G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback)
  have h := (hq.restrict_image_emb G.quotient.toMeasurableEquiv.measurableEmbedding
      (branch G.group G.disjoint z).source).comp
    (ThinPartAmbientVolume.projection_branch_measurePreserving G.group G.disjoint
      (ThinPartIsometryAnalytic.groups_analytic G.group) z)
  have he : G.quotient ∘ ThinPartEmbeddedCollar.ambientProjection G.group = G.projection :=
    funext G.projection_eq
  rw [he] at h
  exact h

/-- The restricted original integral written in the literal upper coordinates. -/
theorem source_integral (z : ℍ) (f : Space → ℝ)
    (hf : AEStronglyMeasurable f ((nativeVolume G).restrict (source G z))) :
    (∫ q in source G z, f q ∂nativeVolume G) =
      ∫ p in sheet G z, (1 / height p ^ 2) *
        coordinateLift (fun w => f (G.projection w)) p := by
  have hp := projection_measurePreserving G z
  have hq : MeasurePreserving planePoint
      (volume.restrict (branch G.group G.disjoint z).target)
      (planeArea.restrict (sheet G z)) := planePoint_restrict _
  have h1 : (∫ q in source G z, f q ∂nativeVolume G) =
      ∫ w in (branch G.group G.disjoint z).target, f (G.projection w) := by
    rw [← hp.map_eq] at hf ⊢
    exact integral_map hp.aemeasurable hf
  have h2 := hq.integral_comp planePoint_openEmbedding.measurableEmbedding
    (coordinateLift (fun w => f (G.projection w)))
  have h3 : ∀ w, coordinateLift (fun a => f (G.projection a)) (planePoint w) =
      f (G.projection w) :=
    fun w => congrArg (fun a => f (G.projection a)) (planePoint_leftInverse w)
  simp only [h3] at h2
  rw [h1, h2]
  exact area_setIntegral (sheet_open G z).measurableSet (sheet_subset_upper G z) _

end Bolza.SpectralTrace.EigenTransportIntegral
