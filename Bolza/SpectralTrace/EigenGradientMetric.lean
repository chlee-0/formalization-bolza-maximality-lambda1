/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientChartAnalytic

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientMetric

open Bundle GluedCurve Set
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenTransportCoordinates EigenTransportChart EigenTransportTest
open EigenGradientChart EigenGradientChartAnalytic
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
local notation "C" => 𝓘(ℝ, ℂ)

theorem realCoordinates_inner (x y : Plane) :
    ⟪x, y⟫_ℝ = (realCoordinates x).1 * (realCoordinates y).1 +
      (realCoordinates x).2 * (realCoordinates y).2 := by
  rw [← coordinates.symm.inner_map_map]
  change ⟪coordinates.symm x, coordinates.symm y⟫_ℝ =
    (coordinates.symm x).re * (coordinates.symm y).re +
      (coordinates.symm x).im * (coordinates.symm y).im
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Pairing the derivatives of two equal maps also identifies the metric fibres. -/
private theorem derivative_pair_congr (G : Geometry) {f g : B → Space} (h : f = g)
    (r u v : B) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    @inner ℝ (TangentSpace P (f r)) _ (mfderiv P P f r u) (mfderiv P P f r v) =
      @inner ℝ (TangentSpace P (g r)) _ (mfderiv P P g r u) (mfderiv P P g r v) := by
  subst g
  rfl

theorem chart_metric (G : Geometry) (z : ℍ) (p : Plane) (hp : p ∈ sheet G z) (u v : B) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    @inner ℝ (TangentSpace P ((chart G z).symm (realCoordinates p))) _
      (mfderiv P P (chart G z).symm (realCoordinates p) u)
      (mfderiv P P (chart G z).symm (realCoordinates p) v) =
        density p * (u.1 * v.1 + u.2 * v.2) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let a : B → ℍ := UpperHalfPlane.ofComplex ∘ Complex.equivRealProdCLM.symm
  let r := realCoordinates p
  let w := a r
  have hpos : 0 < (Complex.equivRealProdCLM.symm r).im := by
    change 0 < (Complex.equivRealProdCLM.symm (realCoordinates p)).im
    rw [complex_of_realCoordinates]
    exact sheet_subset_upper G z hp
  have hchain (b : B) : mfderiv P P (G.projection ∘ a) r b =
      mfderiv C P G.projection w (mfderiv P C a r b) :=
    mfderiv_comp_apply_of_eq r (G.localDiffeo.mdifferentiable (by simp) w)
      ((upperProduct_analytic hpos).mdifferentiableAt (by simp)) rfl b
  have hw : w.im = height p := by
    change (↑(UpperHalfPlane.ofComplex (Complex.equivRealProdCLM.symm r)) : ℂ).im = height p
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    change (Complex.equivRealProdCLM.symm (realCoordinates p)).im = height p
    rw [complex_of_realCoordinates] <;> rfl
  refine (derivative_pair_congr G (g := G.projection ∘ a) (funext (chart_symm_apply G z)) r u v).trans ?_
  change @inner ℝ (TangentSpace P (G.projection w)) _
    (mfderiv P P (G.projection ∘ a) r u) (mfderiv P P (G.projection ∘ a) r v) = _
  rw [hchain u, hchain v]
  refine (LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback w (mfderiv P C a r u) (mfderiv P C a r v)).trans ?_
  have hu : ThinPartFermiCovering.realTangent w (mfderiv P C a r u) = u :=
    upperProduct_realTangent hpos u
  have hv : ThinPartFermiCovering.realTangent w (mfderiv P C a r v) = v :=
    upperProduct_realTangent hpos v
  rw [hu, hv, ThinPartFermi.upperMetric, hw, density]
  ring

theorem chart_metric_liftPoint (G : Geometry) (z : ℍ) (p : Plane) (hp : p ∈ sheet G z) (u v : B) :
    letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
    @inner ℝ (TangentSpace P (liftPoint G p)) _
      (mfderiv P P (chart G z).symm (realCoordinates p) u)
      (mfderiv P P (chart G z).symm (realCoordinates p) v) =
        density p * (u.1 * v.1 + u.2 * v.2) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have he := congrArg (fun q : Space => @inner ℝ (TangentSpace P q) _
    (mfderiv P P (chart G z).symm (realCoordinates p) u)
    (mfderiv P P (chart G z).symm (realCoordinates p) v)) (chart_symm G z p)
  exact he.symm.trans (chart_metric G z p hp u v)

end Bolza.SpectralTrace.EigenGradientMetric
