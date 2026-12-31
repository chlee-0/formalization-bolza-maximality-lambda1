/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BolzaSpectralInputDefs
import Bolza.LocalMaximalitySourceCanonicalConstant

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.Reference

open GluedCurve MeasureTheory Bundle WPNativeBolzaEvaluation
open scoped Manifold ContDiff UpperHalfPlane

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

private theorem regular :
    letI := gR
    IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (T3NativeWPCover.surjective G)
  exact IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

abbrev H1 : Type := by
  letI := gR
  exact ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

/-- The bilinear forms on the literal native H1 algebra. -/
abbrev Bilin : Type := LinearMap.BilinForm ℝ (H1 G A)

abbrev value (u : H1 G A) : Lp ℝ 2 (BolzaSpectralInput.nativeVolume G) := by
  letI := gR
  exact ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A u

abbrev one : H1 G A := by
  letI := gR
  letI := regular G
  exact LocalMaximalitySourceRayleigh.one G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

theorem one_ae :
    ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, value G A (one G A) p = 1 := by
  letI := gR
  letI := regular G
  exact LocalMaximalitySourceCanonicalConstant.one_value G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo HG A

abbrev mass : LinearMap.BilinForm ℝ (H1 G A) := by
  letI := gR
  letI := regular G
  exact LocalMaximalitySourceRayleigh.massForm G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

abbrev energy : LinearMap.BilinForm ℝ (H1 G A) := by
  letI := gR
  letI := regular G
  exact LocalMaximalitySourceRayleigh.energyForm G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

abbrev Smooth (f : Space → ℝ) : Prop := ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f

abbrev lift (f : Space → ℝ) (hf : Smooth f) : H1 G A :=
  T3AxialBaseline.liftSmooth G A f hf

/-- Half of the complex gradient in the same selected orthonormal frame as `nativeMu`. -/
def gradient (f : Space → ℝ) : Space → ℂ := by
  letI := gR
  exact LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho
    (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f)

/-- This normalization is a geometric obligation on the supplied base cover. -/
def ReferenceArea : Prop :=
  (∫ _ : Space, (1 : ℝ) ∂BolzaSpectralInput.nativeVolume G) = 4 * Real.pi

end Bolza.KYBall.Reference
