/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThetaFamily.OrbitSurface.NativeTransport
import Bolza.SpectralTrace.NativeFundamentalDomain
import Bolza.ThinPartCellPartition

/-! The area measure in the KY theta WP proposition is the pushforward from
the actual upstairs fundamental domain. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionVolume

open MeasureTheory Set
open PaperSkeleton.Model (Surface)
open ThinPartAmbientCharts (action projection_invariant)
open ThinPartEmbeddedCollar (Ambient ambientProjection)
open ThinPartNativeDirichlet (cell)
open ThinPartIsometryAnalytic (groups_analytic)
open ThetaFamily.OrbitSurface.NativeTransport (quotient_volume)
open scoped UpperHalfPlane

/-- Any fundamental domain for the supplied native cover projects to
the same surface volume as its Dirichlet cell. -/
theorem projection_measurePreserving (X : Surface) {A : Set ℍ}
    (hA : letI := action X.group; IsFundamentalDomain X.group A (volume : Measure ℍ)) :
    MeasurePreserving X.projection (volume.restrict A) (PaperSkeleton.Model.volume X) := by
  letI := action X.group
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  letI : Countable X.group := SpectralTrace.NativeFundamentalDomain.countable X.group X.disjoint
  letI : MeasurableConstSMul X.group ℍ :=
    ⟨fun g => (SpectralTrace.NativeDeckVolume.measurePreserving X.group X.disjoint
      (groups_analytic X.group) g).measurable⟩
  letI : SMulInvariantMeasure X.group ℍ volume :=
    SpectralTrace.NativeDeckVolume.invariant X.group X.disjoint (groups_analytic X.group)
  let D := cell X.group UpperHalfPlane.I
  have hD : IsFundamentalDomain X.group D (volume : Measure ℍ) :=
    SpectralTrace.NativeFundamentalDomain.isFundamentalDomain X.group X.disjoint
      (groups_analytic X.group) _
  have hπD : MeasurePreserving X.projection (volume.restrict D) (PaperSkeleton.Model.volume X) := by
    rw [show X.projection = X.quotient ∘ ambientProjection X.group from
      funext fun z => (X.projection_eq z).symm]
    exact (quotient_volume X).comp
      (ThinPartCellPartition.cell_projection_measurePreserving X.group X.disjoint _)
  refine ⟨hπD.measurable, ?_⟩
  apply Measure.ext
  intro E hE
  rw [← hπD.map_eq, Measure.map_apply hπD.measurable hE, Measure.map_apply hπD.measurable hE,
    Measure.restrict_apply (hπD.measurable hE), Measure.restrict_apply (hπD.measurable hE)]
  apply hA.measure_set_eq hD (hπD.measurable hE)
  intro g
  ext z
  change X.projection (g • z) ∈ E ↔ X.projection z ∈ E
  rw [← X.projection_eq (g • z), ← X.projection_eq z]
  change X.quotient (ambientProjection X.group ((g : ℍ ≃ᵢ ℍ) z)) ∈ E ↔
    X.quotient (ambientProjection X.group z) ∈ E
  rw [projection_invariant]

/-- For a sewn area-preserving twist, this is the change of variables
from the source fundamental domain to the intermediate surface. -/
theorem twist_measurePreserving (X Y : Surface) {A : Set ℍ}
    (hA : letI := action X.group; IsFundamentalDomain X.group A (volume : Measure ℍ))
    {S : X.carrier → Y.carrier} {T : ℍ ≃ₜ ℍ}
    (hS : MeasurePreserving S (PaperSkeleton.Model.volume X) (PaperSkeleton.Model.volume Y))
    (hT : ∀ z, Y.projection (T z) = S (X.projection z)) :
    MeasurePreserving (Y.projection ∘ T) (volume.restrict A) (PaperSkeleton.Model.volume Y) := by
  rw [show Y.projection ∘ T = S ∘ X.projection from funext hT]
  exact hS.comp (projection_measurePreserving X hA)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionVolume
