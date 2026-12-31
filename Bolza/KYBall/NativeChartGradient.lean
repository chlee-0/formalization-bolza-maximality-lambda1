/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.SpectralTrace.EigenGradientWeak

/-! Identification of the native chart gradient for a C¹
representative of a full-H¹ element. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeChartGradient

open Bundle GluedCurve MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open SpectralTrace.EigenRegularityCoordinates (Plane coordinateLift)
open SpectralTrace.EigenTransportChart (sheet)
open SpectralTrace.EigenGradientField (planarGradient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- On a relatively compact sheet the measured native gradient
recovers the classical differential of a C¹ representative. -/
theorem coordinateDifferential_ae (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (u : Reference.H1 G A) (z : ℍ) (Ω : Opens Plane)
    (hc : IsCompact (closure (Ω : Set Plane)))
    (hs : closure (Ω : Set Plane) ⊆ sheet G z)
    (f : Plane → ℝ) (hf : ContDiffOn ℝ 1 f Ω)
    (hrep : coordinateLift (fun w => Reference.value G A u (G.projection w)) =ᵐ[
      volume.restrict (Ω : Set Plane)] f) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    (fun p => innerSL ℝ (planarGradient G A z u p)) =ᵐ[volume.restrict (Ω : Set Plane)]
      fderiv ℝ f := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hd := SpectralTrace.EigenGradientWeak.planarGradient_weak G A z Ω hc hs u
  exact (hd.congr_ae hrep).ae_eq hf.hasWeakFDerivOn_fderiv

end Bolza.KYBall.NativeChartGradient

#print axioms Bolza.KYBall.NativeChartGradient.coordinateDifferential_ae
