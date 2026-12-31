/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientChartAnalytic
import Bolza.SpectralTrace.EigenTransportH1Test
import Bolza.ThinPartConformalEnergy

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientTestGradient

open Bundle Filter Function GluedCurve MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenRegularityNative EigenTransportChart EigenTransportTest
open EigenTransportH1Test EigenGradientChart EigenGradientChartAnalytic
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance sourceCompact : CompactSpace Space := CurveAtlas.topology_model.1

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
local notation "C" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "val" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "smoothGrad" => ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient

theorem h1Test_gradient_ae (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) :
    letI := gR
    grad (h1Test G A z hs φ) =ᵐ[nativeVolume G] smoothGrad (sourceTest G z φ) := by
  letI := gR
  let g := sourceTest G z φ
  have hg : ContMDiff P IR ∞ g :=
    sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  have hg' : ContMDiff C IR ∞ g :=
    hg.comp (ThinPartRealModel.identity_to_real.of_le (by simp))
  have he : h1Test G A z hs φ = T3AxialBaseline.liftSmooth G A g hg' := by
    have h₁ : val (h1Test G A z hs φ) =ᵐ[nativeVolume G] g :=
      h1Test_value_ae G A z hs φ
    have h₂ : val (T3AxialBaseline.liftSmooth G A g hg') =ᵐ[nativeVolume G] g :=
      T3AxialBaseline.liftSmooth_ae G A g hg'
    have hv : val (h1Test G A z hs φ) = val (T3AxialBaseline.liftSmooth G A g hg') :=
      Lp.ext (h₁.trans (Filter.EventuallyEq.symm h₂))
    exact Subtype.ext hv
  rw [he]
  exact T3AxialBaseline.liftSmooth_gradient G A g hg'

theorem smoothGrad_zero (g : Space → ℝ) (hg : ContMDiff P IR ∞ g)
    {q : Space} (hq : q ∉ tsupport g) :
    letI := gR
    smoothGrad g q = 0 := by
  letI := gR
  have he : g =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hq
  apply ext_inner_right ℝ (E := TangentSpace P q)
  intro b
  have hd₀ : mfderiv P IR (fun _ : Space => (0 : ℝ)) q = 0 := mfderiv_const
  have hd : mfderiv P IR g q = 0 := by
    simpa only [hd₀, ContinuousLinearMap.comp_zero] using (he.mfderiv_eq (I := P) (I' := IR))
  have hb : mfderiv P IR g q b = 0 :=
    congrArg (fun T : TangentSpace P q →L[ℝ] TangentSpace IR (g q) => T b) hd
  calc
    _ = (NormedSpace.fromTangentSpace (g q)) (mfderiv P IR g q b) :=
      ThinPartSourceSmooth.gradient_pair G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG g hg q b
    _ = 0 := (congrArg (NormedSpace.fromTangentSpace (g q)) hb).trans (map_zero _)
    _ = _ := (inner_zero_left (𝕜 := ℝ) (E := TangentSpace P q) b).symm

theorem test_coordinate_derivative (z : ℍ) {Ω : Opens Plane}
    (hs : (Ω : Set Plane) ⊆ sheet G z) (φ : 𝓓(Ω, ℝ)) (p : Plane) (hp : p ∈ sheet G z) (v : B) :
    letI := gR
    @inner ℝ (TangentSpace P (liftPoint G p)) _ (smoothGrad (sourceTest G z φ) (liftPoint G p))
      (mfderiv P P (chart G z).symm (realCoordinates p) v) =
      fderiv ℝ (φ : Plane → ℝ) p (realCoordinates.symm v) := by
  letI := gR
  let r := realCoordinates p
  have hr : r ∈ (chart G z).target := by
    rw [chart_target]
    exact ⟨p, hp, rfl⟩
  have hg := sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  have hd := ThinPartConformalEnergy.chart_derivative G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG (chart G z) (chart_maximal G z) (sourceTest G z φ) hg r hr v
  have he : (sourceTest G z φ ∘ (chart G z).symm) =ᶠ[𝓝 r] (φ ∘ realCoordinates.symm) := by
    filter_upwards [(chart G z).open_target.mem_nhds hr] with t ht
    rw [chart_target] at ht
    obtain ⟨s, hs', rfl⟩ := ht
    change sourceTest G z φ ((chart G z).symm (realCoordinates s)) =
      φ (realCoordinates.symm (realCoordinates s))
    rw [chart_symm, realCoordinates.symm_apply_apply]
    exact sourceTest_pull G z φ hs'
  have hφ₀ : HasFDerivAt (φ : Plane → ℝ) (fderiv ℝ (φ : Plane → ℝ) p)
      (realCoordinates.symm r) := by
    simpa only [r, realCoordinates.symm_apply_apply] using
      (φ.contDiff.differentiable (by simp) p).hasFDerivAt
  have hφ : HasFDerivAt ((φ : Plane → ℝ) ∘ realCoordinates.symm)
      ((fderiv ℝ (φ : Plane → ℝ) p).comp realCoordinates.symm.toContinuousLinearMap) r :=
    hφ₀.comp r realCoordinates.symm.hasFDerivAt
  let F (q : Space) : ℝ := @inner ℝ (TangentSpace P q) _
    (smoothGrad (sourceTest G z φ) q) (mfderiv P P (chart G z).symm r v)
  change fderiv ℝ (sourceTest G z φ ∘ (chart G z).symm) r v =
    F ((chart G z).symm r) at hd
  have hj : (chart G z).symm r = liftPoint G p := chart_symm G z p
  refine (congrArg F hj).symm.trans (hd.symm.trans ?_)
  exact congrArg (fun T : B →L[ℝ] ℝ => T v) (he.fderiv_eq.trans hφ.fderiv)

end Bolza.SpectralTrace.EigenGradientTestGradient
