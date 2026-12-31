/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceInterior
import Bolza.PaperSkeleton.SurfaceOperator

namespace Bolza.PaperSkeleton.Model
open MeasureTheory
open scoped Manifold ContDiff
open Bolza.SpectralTrace.EigenRegularityCoordinates Bolza.SpectralTrace.EigenRegularityInterior

/-- Local weak data for the lifted L² representative give the classical equation
on the original surface with the same eigenvalue and volume. -/
theorem classical_of_local_weak_data (X : Surface) (t : ℝ)
    (x : Lp ℝ 2 (ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient))
    (h : LocalWeakData t (coordinateLift (x ∘ X.projection))) :
    letI := regularMetric X
    let A := ThinPartAmbientL2.canonicalCover X.group X.disjoint
    x ∈ ThinPartSourceOperator.eigenspace X.group X.disjoint X.projection X.quotient
      X.projection_eq X.localDiffeo X.pullback A t →
    ∃ g : X.carrier → ℝ, ContMDiff 𝓘(ℝ, ThinPartFermi.Plane) 𝓘(ℝ, ℝ) ∞ g ∧
      g =ᵐ[volume X] x ∧
      ∀ y, ThinPartSourceSmooth.laplacian X.group X.disjoint X.quotient g y = t * g y := by
  letI := regularMetric X
  dsimp only
  intro hx
  obtain ⟨g, hs, he⟩ := smooth_of_coordinate_data X (Lp.stronglyMeasurable x).measurable h
  exact ⟨g, hs, he, laplacian_of_smooth_eigenvector X t x g hs he hx⟩

end Bolza.PaperSkeleton.Model

#print axioms Bolza.PaperSkeleton.Model.classical_of_local_weak_data
