/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.SurfaceCurvature
import Bolza.LocalMaximalityCurvePhi
import Bolza.LocalMaximalitySourceSmoothOperator

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.AreaNormalizationLaplacian

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open LocalMaximalityCurveDensityTransport
open scoped Manifold ContDiff

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
attribute [local irreducible] LocalMaximalityCurveMetric.bundle

variable {G : Geometry} {x y : Fin 3 → ℝ} {hS : S_B}
  {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

/-- The nonnegative-sign Laplacian of the conformal factor on the actual member metric. -/
def memberPhiLaplacian (m : MemberCover G x y hS hs) (p : Space) : ℝ := by
  letI := LocalMaximalityModelMetric.bundle (gC := Surface.metric m)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry (Surface.metric m) m.prh m.smh m.hgh
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle m.prh m.smh hg
    (sourceCover_surjective m.Γh m.prh m.eh m.eph)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun q : Space => TangentSpace P q) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact ThinPartSourceSmooth.laplacian m.Γh m.hh m.eh m.phi p

theorem unscaled_laplacian_eq (m : MemberCover G x y hS hs) (p : Space) :
    SurfaceCurvature.unscaledPhiLaplacian m p =
      Real.exp (2 * m.phi p) * memberPhiLaplacian m p :=
  rfl

private theorem phi_smooth (m : MemberCover G x y hS hs) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    ContMDiff P 𝓘(ℝ, ℝ) ∞ m.phi := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  exact LocalMaximalityCurvePhi.phi_smooth (Surface.localMu G x y)
    (T3QuadraticDictionary.mu_compatible G _) MeasurableFrame.canonicalCover G.rho
    G.compatible G.assembled m.phi (T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs).2.2.1
    G.projection m.prh G.localDiffeo m.smh G.pullback m.hgh
    (sourceCover_surjective G.group G.projection G.quotient G.projection_eq)
    (sourceCover_surjective m.Γh m.prh m.eh m.eph)

/-- Test the smooth weak Laplacian on the actual member against the H1 constant. -/
theorem integral_member_laplacian_zero (m : MemberCover G x y hS hs) :
    (∫ p, memberPhiLaplacian m p ∂Surface.volume m) = 0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI : CompactSpace Space := CurveTopology.compact_space
  letI := LocalMaximalityModelMetric.bundle (gC := Surface.metric m)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry (Surface.metric m) m.prh m.smh m.hgh
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle m.prh m.smh hg
    (sourceCover_surjective m.Γh m.prh m.eh m.eph)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun q : Space => TangentSpace P q) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let one := LocalMaximalitySourceRayleigh.one m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah
  let u := ThinPartSourceOperator.h1Lift m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah
    (ThinPartSourceSmooth.element m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah m.phi (phi_smooth m))
  have hweak := (LocalMaximalitySourceSmoothOperator.smooth_weak_integral
    m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah m.phi (phi_smooth m) one).2
  have hone := LocalMaximalitySourceCanonicalConstant.one_value
    m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah
  calc
    _ = ∫ p, memberPhiLaplacian m p * one.val p ∂Surface.volume m := by
      apply integral_congr_ae
      filter_upwards [hone] with p hp
      change one.val p = 1 at hp
      rw [hp, mul_one]
    _ = LocalMaximalitySourceRayleigh.energyForm m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah
        u one := hweak.symm
    _ = 0 := by
      rw [LocalMaximalitySourceRayleigh.energy_symmetric]
      exact LocalMaximalitySourceRayleigh.energy_one m.Γh m.hh m.prh m.eh m.eph m.smh hg m.Ah u

end Bolza.KYBall.AreaNormalizationLaplacian
