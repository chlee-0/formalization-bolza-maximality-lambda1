/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.SystoleGeodesic.SurfaceMetric

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.OrbitSurface.NativeTransport

open scoped UpperHalfPlane
open MeasureTheory
open PaperSkeleton.Model
open PaperSkeleton.SystoleGeodesic.SurfaceMetric
open ThinPartIsometryAnalytic (groups_analytic)
open ThinPartAmbientLengthMetric (emetric projection_edist)

theorem projection_intrinsic_edist (X : Surface) (z w : ℍ) :
    @edist X.carrier (intrinsicPseudoMetric X).toEDist (X.projection z) (X.projection w) =
      ⨅ g : X.group, edist z ((g : ℍ ≃ᵢ ℍ) w) := by
  letI := emetric X.group X.disjoint (groups_analytic X.group)
  letI := intrinsicPseudoMetric X
  have hq : Isometry X.quotient := quotient_isometry X
  rw [← X.projection_eq z, ← X.projection_eq w]
  exact (hq.edist_eq _ _).trans
    (projection_edist X.group X.disjoint (groups_analytic X.group) z w)

/-- The volume in `Model.Surface` is the pushforward of the native Gram
volume by its specified quotient homeomorphism. -/
theorem quotient_volume (X : Surface) :
    MeasurePreserving X.quotient (ThinPartAmbientVolume.metricVolume X.group X.disjoint)
      (PaperSkeleton.Model.volume X) := by
  unfold PaperSkeleton.Model.volume
  rw [ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback]
  exact ThinPartSourceVolume.measurePreserving X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback

end Bolza.ThetaFamily.OrbitSurface.NativeTransport
