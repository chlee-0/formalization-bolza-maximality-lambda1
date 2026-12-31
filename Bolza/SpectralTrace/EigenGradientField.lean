/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientMetric
import Bolza.ThinPartConformalEnergy

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientField

open Bundle Filter GluedCurve MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenRegularityNative EigenTransportChart
open EigenGradientChart EigenGradientChartAnalytic EigenGradientMetric
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A

/-- Lower the native gradient index with the conformal density in sheet coordinates. -/
def planarGradient (z : ℍ) :
    letI := gR
    H → Plane → Plane := by
  letI := gR
  exact fun u p => density p • realCoordinates.symm
    (mfderiv P P (chart G z) (liftPoint G p) (grad u (liftPoint G p)))

theorem inverse_derivative_liftPoint (G : Geometry) (z : ℍ) (p : Plane)
    (hp : p ∈ sheet G z) (v : B) :
    mfderiv P P (chart G z).symm (realCoordinates p)
      (mfderiv P P (chart G z) (liftPoint G p) v) = v := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hr : realCoordinates p ∈ (chart G z).target := by
    rw [chart_target]
    exact ⟨p, hp, rfl⟩
  let F : Space → B := fun q =>
    mfderiv P P (chart G z).symm (realCoordinates p) (mfderiv P P (chart G z) q v)
  have he := congrArg F (chart_symm G z p)
  exact he.symm.trans (ThinPartConformalEnergy.inverse_chart_derivative (chart G z)
    (chart_maximal G z) (realCoordinates p) hr v)

theorem planarGradient_pair (z : ℍ) :
    letI := gR
    ∀ (u : H) (p : Plane) (_ : p ∈ sheet G z) (b : Plane),
      ⟪planarGradient G A z u p, b⟫_ℝ =
        @inner ℝ (TangentSpace P (liftPoint G p)) _ (grad u (liftPoint G p))
          (mfderiv P P (chart G z).symm (realCoordinates p) (realCoordinates b)) := by
  letI := gR
  intro u p hp b
  let q := liftPoint G p
  let V : B := grad u q
  let W : B := mfderiv P P (chart G z) q V
  let D : B →L[ℝ] B := mfderiv P P (chart G z).symm (realCoordinates p)
  have hinv : D W = V := inverse_derivative_liftPoint G z p hp V
  have hpair := congrArg (fun v : B =>
    @inner ℝ (TangentSpace P q) _ v (D (realCoordinates b))) hinv
  refine Eq.trans ?_ hpair
  refine Eq.trans ?_ (chart_metric_liftPoint G z p hp W (realCoordinates b)).symm
  change ⟪density p • realCoordinates.symm W, b⟫_ℝ = _
  rw [real_inner_smul_left, realCoordinates_inner, realCoordinates.apply_symm_apply]

theorem planarGradient_norm (z : ℍ) :
    letI := gR
    ∀ (u : H) (p : Plane) (_ : p ∈ sheet G z),
      ‖planarGradient G A z u p‖ ^ 2 =
        density p * (@norm (TangentSpace P (liftPoint G p)) _ (grad u (liftPoint G p))) ^ 2 := by
  letI := gR
  intro u p hp
  let q := liftPoint G p
  let V : TangentSpace P q := grad u q
  let W : B := mfderiv P P (chart G z) q V
  let D : B →L[ℝ] B := mfderiv P P (chart G z).symm (realCoordinates p)
  let d := planarGradient G A z u p
  have hinv : D W = V := inverse_derivative_liftPoint G z p hp V
  have hdir : D (realCoordinates d) = density p • V := by
    have hd : realCoordinates d = density p • W := by
      change realCoordinates (density p • realCoordinates.symm W) = _
      rw [map_smul, realCoordinates.apply_symm_apply]
    rw [hd]
    exact (D.map_smul (density p) W).trans (congrArg (density p • ·) hinv)
  have hpair := congrArg (fun v : B => @inner ℝ (TangentSpace P q) _ V v) hdir
  calc
    ‖d‖ ^ 2 = ⟪d, d⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = @inner ℝ (TangentSpace P q) _ V (D (realCoordinates d)) :=
      planarGradient_pair G A z u p hp d
    _ = @inner ℝ (TangentSpace P q) _ V (density p • V) := hpair
    _ = density p * (@norm (TangentSpace P q) _ V) ^ 2 :=
      (real_inner_smul_right V V _).trans (congrArg (density p * ·) (real_inner_self_eq_norm_sq V))

end Bolza.SpectralTrace.EigenGradientField
