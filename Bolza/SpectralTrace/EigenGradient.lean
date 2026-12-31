/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientMixed
import Bolza.SpectralTrace.EigenGradientWeak
import Bolza.SpectralTrace.EigenRegularity
import Bolza.SpectralTrace.EigenRegularitySobolev

noncomputable section

namespace Bolza.SpectralTrace.EigenGradient

open Bundle GluedCurve MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenRegularityInterior EigenRegularityNative
open EigenTransportChart EigenTransportH1Test EigenTransportMass
open EigenGradientField EigenGradientFieldLp EigenGradientMixed EigenGradientWeak
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "val" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "energy" => ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A

/-- The same chart gradient supplies both the weak derivative and the mixed Dirichlet form. -/
theorem weak_gradient_adapter :
    letI := gR
    ∀ (u : H) (z : ℍ) (Ω : Opens Plane)
      (hc : IsCompact (closure (Ω : Set Plane)))
      (hs : closure (Ω : Set Plane) ⊆ sheet G z),
      let U := coordinateLift (fun w => val u (G.projection w))
      let hΩ : (Ω : Set Plane) ⊆ sheet G z := subset_closure.trans hs
      ∃ d : Plane → Plane,
        MemLp d 2 (volume.restrict (Ω : Set Plane)) ∧
        TauCeti.HasWeakFDerivOn volume Ω U (fun p => innerSL ℝ (d p)) ∧
        ∀ φ : 𝓓(Ω, ℝ), energy u (h1Test G A z hΩ φ) =
          ∫ p in (Ω : Set Plane), ⟪∇ (φ : Plane → ℝ) p, d p⟫_ℝ := by
  letI := gR
  intro u z Ω hc hs
  have hΩ : (Ω : Set Plane) ⊆ sheet G z := subset_closure.trans hs
  exact ⟨planarGradient G A z u,
    (planarGradient_memLp G A z u).mono_measure (Measure.restrict_mono hΩ le_rfl),
    planarGradient_weak G A z Ω hc hs u, h1Test_energy G A z hΩ u⟩

/-- The native full-form eigen-equation gives the upper-half-plane local weak data. -/
theorem native_localWeakData {e : ℝ} {v : Lp ℝ 2 (nativeVolume G)}
    (hv : v ∈ eigenspaceAt G A e) :
    LocalWeakData e (coordinateLift (fun z => v (G.projection z))) := by
  letI := gR
  obtain ⟨u, hu, hw⟩ := exists_h1_weighted_equation G A hv
  intro x hx
  obtain ⟨z, Ω, hxΩ, hc, hs⟩ := exists_patch G x hx
  obtain ⟨d, hd, hD, hE⟩ := weak_gradient_adapter G A u z Ω hc hs
  have hm := lift_memLp_patch G v z Ω hc ⟨x, hxΩ⟩ hs
  rw [hu] at hD
  refine ⟨Ω, hxΩ, hc, hs.trans (sheet_subset_upper G z), ?_⟩
  apply EigenRegularitySobolev.w1p_and_weak_of_gradient hm hd hD
  intro φ
  exact (hE φ).symm.trans ((hw z Ω (subset_closure.trans hs) φ).trans (by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by ring))

/-- The native eigenspace has a smooth real deck-invariant lift. -/
theorem exists_smooth_lift {e : ℝ} {v : Lp ℝ 2 (nativeVolume G)}
    (hv : v ∈ eigenspaceAt G A e) :
    letI := ThinPartAmbientCharts.action G.group
    ∃ f : ℍ → ℝ,
      ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet ∧
      f =ᵐ[(volume : Measure ℍ)] (fun z => v (G.projection z)) ∧
      (∀ (γ : G.group) (z : ℍ), f (γ • z) = f z) ∧
      ∀ z : ℍ, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun w => (f w : ℂ)) z =
        (e : ℂ) * (f z : ℂ) :=
  EigenRegularity.exists_smooth_lift_of_local_data G v (native_localWeakData G A hv)

/-- The native eigenspace has a complex lift satisfying the precise DL3 inputs. -/
theorem exists_dl3_lift {v : Lp ℝ 2 (nativeVolume G)} (r : ℂ) (e : ℝ)
    (he : (e : ℂ) = 1 / 4 + r ^ 2) (hv : v ∈ eigenspaceAt G A e) :
    letI := ThinPartAmbientCharts.action G.group
    ∃ f : ℍ → ℂ,
      f =ᵐ[(volume : Measure ℍ)] (fun z => (v (G.projection z) : ℂ)) ∧
      (∀ (γ : G.group) (z : ℍ), f (γ • z) = f z) ∧
      ContDiffOn ℝ 2 (EigenfunctionMultiplierDisk.upperCoordinates f)
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ (z : ℍ) (R : ℝ) (w : ℍ), w ∈ ball z R →
        TauCeti.UpperHalfPlane.hyperbolicLaplacian f w = (1 / 4 + r ^ 2) * f w :=
  EigenRegularity.exists_dl3_lift_of_local_data G v r e he (native_localWeakData G A hv)

end Bolza.SpectralTrace.EigenGradient
