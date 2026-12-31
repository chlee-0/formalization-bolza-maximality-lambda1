/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Surface

noncomputable section
set_option maxRecDepth 8192

namespace Bolza.KYBall.SurfaceCurvature

open GluedCurve Bundle WPNativeBolzaEvaluation NativeRegionTwoFamily
open LocalMaximalityCurveDensityTransport
open scoped Manifold ContDiff

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable {G : Geometry} {x y : Fin 3 → ℝ} {hS : S_B}
  {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}

/-- The two-dimensional unscaled Laplacian read through the conformal
metric, using the connection-trace identity in the existing curvature transport. -/
def unscaledPhiLaplacian (m : MemberCover G x y hS hs) (p : Space) : ℝ := by
  letI := LocalMaximalityModelMetric.bundle (gC := Surface.metric m)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry (Surface.metric m) m.prh m.smh m.hgh
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle m.prh m.smh hg
    (sourceCover_surjective m.Γh m.prh m.eh m.eph)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, ThinPartFermi.Plane) 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact Real.exp (2 * m.phi p) * ThinPartSourceSmooth.laplacian m.Γh m.hh m.eh m.phi p

theorem curvature_equation (m : MemberCover G x y hS hs) (p : Space) :
    unscaledPhiLaplacian m p = (1 - Surface.w G x y p)⁻¹ - Real.exp (2 * m.phi p) := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  let hi := T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hCurvature⟩ :=
    LocalMaximalityCurveConformalCurvature.curvature_transport (Surface.localMu G x y)
      (T3QuadraticDictionary.mu_compatible G _) MeasurableFrame.canonicalCover G.rho
      G.compatible G.assembled m.phi hi.2.2.1 G.group m.Γh G.projection m.prh G.quotient m.eh
      G.projection_eq m.eph G.localDiffeo m.smh G.pullback m.hgh m.hh
  unfold unscaledPhiLaplacian
  rw [(hCurvature m.hhol).2 p]
  change Real.exp (2 * m.phi p) * (1 / (Real.exp (2 * m.phi p) * (1 - Surface.w G x y p)) - 1) =
    (1 - Surface.w G x y p)⁻¹ - Real.exp (2 * m.phi p)
  have hw : 1 - Surface.w G x y p ≠ 0 := (InverseMetric.denominator_pos _ (hi.2.2.1 p)).ne'
  field_simp [Real.exp_ne_zero, hw] <;> ring

end Bolza.KYBall.SurfaceCurvature
