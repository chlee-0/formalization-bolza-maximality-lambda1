/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Surface
import Bolza.LocalMaximalitySourceForms

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.AreaNormalizationDensity

open GluedCurve Bundle MeasureTheory WPNativeBolzaEvaluation NativeRegionTwoFamily
open LocalMaximalityCurveDensityTransport
open scoped Manifold ContDiff

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
attribute [local irreducible] LocalMaximalityCurveMetric.bundle

variable {G : Geometry} {x y : Fin 3 → ℝ} {hS : S_B}
  {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}

theorem one_sub_w_pos (hS : S_B) (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    (p : Space) : 0 < 1 - Surface.w G x y p :=
  InverseMetric.denominator_pos _ ((T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs).2.2.1 p)

/-- This density uses the area determinant of the real Beltrami map. -/
theorem density_factor (m : MemberCover G x y hS hs) (p : Space) :
    Surface.density m p = Real.exp (2 * m.phi p) * (1 - Surface.w G x y p) :=
  rfl

theorem density_pos (m : MemberCover G x y hS hs) (p : Space) : 0 < Surface.density m p := by
  rw [density_factor]
  exact mul_pos (Real.exp_pos _) (one_sub_w_pos (G := G) hS hs p)

theorem density_measurable (m : MemberCover G x y hS hs) : Measurable (Surface.density m) := by
  letI := G.metric
  letI := T3NativeH1Coefficient.metric_continuous G
  exact areaRatio_measurable (Surface.localMu G x y) (T3QuadraticDictionary.mu_compatible G _)
    MeasurableFrame.canonicalCover G.rho G.compatible G.assembled m.phi
    (T3NativeAnalyticEnergyProofAlias.inputs hS G x y hs).2.2.1
    G.projection m.prh G.localDiffeo m.smh G.pullback m.hgh
    (sourceCover_surjective G.group G.projection G.quotient G.projection_eq)
    (sourceCover_surjective m.Γh m.prh m.eh m.eph)

/-- The reference volume of the closed native cover is finite. -/
theorem reference_finite (G : Geometry) : IsFiniteMeasure (BolzaSpectralInput.nativeVolume G) := by
  letI : CompactSpace Space := CurveTopology.compact_space
  exact LocalMaximalityModelSourceTrial.finite_volume (gC := G.metric)
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback)

private theorem member_finite (m : MemberCover G x y hS hs) : IsFiniteMeasure (Surface.volume m) := by
  letI : CompactSpace Space := CurveTopology.compact_space
  exact LocalMaximalityModelSourceTrial.finite_volume (gC := Surface.metric m)
    m.Γh m.hh m.prh m.eh m.eph m.smh
    (LocalMaximalityCurveDensityRegularity.cover_isometry (Surface.metric m) m.prh m.smh m.hgh)

theorem density_integrable (m : MemberCover G x y hS hs) :
    Integrable (Surface.density m) (BolzaSpectralInput.nativeVolume G) := by
  letI := member_finite m
  have hi := (LocalMaximalitySourceForms.integrable_density
    (BolzaSpectralInput.nativeVolume G) (Surface.volume m) (Surface.density m)
    (density_measurable m) (density_pos m) (Surface.volume_eq_withDensity m) (fun _ => 1)).mp
      (integrable_const (1 : ℝ))
  simpa only [mul_one] using hi

end Bolza.KYBall.AreaNormalizationDensity
