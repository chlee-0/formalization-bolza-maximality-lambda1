/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenRegularityComplex
import Bolza.SpectralTrace.EigenRegularityInterior
import Bolza.SpectralTrace.EigenRegularityNative

noncomputable section

namespace Bolza.SpectralTrace.EigenRegularity

open GluedCurve Laplacian MeasureTheory Metric Set
open scoped ContDiff UpperHalfPlane
open EigenRegularityCoordinates EigenRegularityInterior EigenRegularityNative

/-- The analytic and deck-invariance assembly, with the native chart data still explicit. -/
theorem exists_smooth_lift_of_local_data (G : WPNativeBolzaEvaluation.Geometry)
    (v : Lp ℝ 2 (nativeVolume G)) {e : ℝ}
    (h : LocalWeakData e (coordinateLift (fun z => v (G.projection z)))) :
    letI := ThinPartAmbientCharts.action G.group
    ∃ f : ℍ → ℝ,
      ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet ∧
      f =ᵐ[(volume : Measure ℍ)] (fun z => v (G.projection z)) ∧
      (∀ (γ : G.group) (z : ℍ), f (γ • z) = f z) ∧
      ∀ z : ℍ, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun w => (f w : ℂ)) z =
        (e : ℂ) * (f z : ℂ) := by
  letI := ThinPartAmbientCharts.action G.group
  obtain ⟨g, hg, ha, he⟩ := smooth_of_local_data h
  have hrep := ae_onUpper ha
  have hcont := EigenfunctionMultiplierDisk.continuous_of_coordinates
    ((smooth_complex_onUpper hg).of_le (by simp))
  have hf : Continuous (onUpper g) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hcont
  exact ⟨onUpper g, smooth_onUpper hg, hrep, deck_invariant_of_ae_lift G hf hrep,
    hyperbolic_of_pointwise hg he⟩

/-- With the same chart data, the complexified representative satisfies the literal DL3
coordinate and ball hypotheses for every centre and radius. -/
theorem exists_dl3_lift_of_local_data (G : WPNativeBolzaEvaluation.Geometry)
    (v : Lp ℝ 2 (nativeVolume G)) (r : ℂ) (e : ℝ) (he : (e : ℂ) = 1 / 4 + r ^ 2)
    (h : LocalWeakData e (coordinateLift (fun z => v (G.projection z)))) :
    letI := ThinPartAmbientCharts.action G.group
    ∃ f : ℍ → ℂ,
      f =ᵐ[(volume : Measure ℍ)] (fun z => (v (G.projection z) : ℂ)) ∧
      (∀ (γ : G.group) (z : ℍ), f (γ • z) = f z) ∧
      ContDiffOn ℝ 2 (EigenfunctionMultiplierDisk.upperCoordinates f)
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ (z : ℍ) (R : ℝ) (w : ℍ), w ∈ ball z R →
        TauCeti.UpperHalfPlane.hyperbolicLaplacian f w = (1 / 4 + r ^ 2) * f w := by
  letI := ThinPartAmbientCharts.action G.group
  obtain ⟨f, hf, ha, hd, hp⟩ := exists_smooth_lift_of_local_data G v h
  exact EigenRegularityComplex.lift_of_real he hf ha hd hp

end Bolza.SpectralTrace.EigenRegularity
