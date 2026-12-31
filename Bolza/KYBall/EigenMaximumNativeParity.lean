/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.AntipodalFrame
import Bolza.KYBall.EigenMaximumParity

noncomputable section

namespace Bolza.KYBall.EigenMaximumNativeParity

open Bundle GluedCurve MeasureTheory
open scoped ContDiff Manifold

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- The lift of the sphere antipodal map preserves the actual Bolza measure. -/
theorem antipodal_preserving (G : WPNativeBolzaEvaluation.Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) :
    MeasurePreserving (Antipodal.antipodal : Space → Space)
      (LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint G.quotient)
      (LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint G.quotient) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨_, ch, _, _, _, hmap, _⟩ := AntipodalFrame.antipodal_frame G A
  have h := ch.preserving
  rw [show (ch.map : Space → Space) = Antipodal.antipodal from funext hmap] at h
  exact h

/-- KY odd parity refers to the antipodal lift whose square is the hyperelliptic involution. -/
theorem positive_mass_eq_half (G : WPNativeBolzaEvaluation.Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) {v : Space → ℝ}
    (hv : MemLp v 2 (LocalMaximalityCurveDensityTransport.sourceVolume
      G.metric G.group G.disjoint G.quotient))
    (hodd : (fun p => v (Antipodal.antipodal p)) =ᵐ[
      LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint G.quotient]
      (fun p => -v p))
    (hunit : (∫ p, v p ^ 2 ∂(LocalMaximalityCurveDensityTransport.sourceVolume
      G.metric G.group G.disjoint G.quotient)) = 1) :
    (∫ p, (max (v p) 0)^2 ∂(LocalMaximalityCurveDensityTransport.sourceVolume
      G.metric G.group G.disjoint G.quotient)) = 1 / 2 :=
  EigenMaximumParity.positive_mass_eq_half hv (antipodal_preserving G A) hodd hunit

end Bolza.KYBall.EigenMaximumNativeParity
