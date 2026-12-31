/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceGradientChart
import Bolza.PaperSkeleton.YangYau.ComplexAtlasRealCompatibility
import Bolza.SpectralTrace.EigenGradientMetric
import Bolza.ThinPartSourceH1

noncomputable section

namespace Bolza.PaperSkeleton.Model.SurfaceGradient

open Bundle Set
open scoped Bundle ContDiff InnerProductSpace Manifold UpperHalfPlane
open SurfacePatch SurfaceGradientChart
open YangYau.ComplexAtlasCharts (realChart)
open YangYau.ComplexAtlasRealCompatibility (realChart_maximal)
open SpectralTrace.EigenRegularityCoordinates
open SpectralTrace.EigenGradientChart (realCoordinates density)
open SpectralTrace.EigenGradientMetric (realCoordinates_inner)

variable (G : Surface) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A
local notation "grad" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo G.pullback A

/-- The value on the source surface of the inverse chart at a planar point. -/
def chartPoint (z : ℍ) (p : Plane) : G.carrier :=
  (realChart G z).symm (realCoordinates p)

/-- Lower the native gradient index using the conformal density at the chart point. -/
def planarGradient (z : ℍ) (u : H) (p : Plane) : Plane :=
  density p • realCoordinates.symm
    (mfderiv P P (realChart G z) (chartPoint G z p) (grad u (chartPoint G z p)))

private theorem inverse_derivative (z : ℍ) (p : Plane) (hp : p ∈ sheet G z)
    (v : TangentSpace P (chartPoint G z p)) :
    mfderiv P P (realChart G z).symm (realCoordinates p)
      (mfderiv P P (realChart G z) (chartPoint G z p) v) = v := by
  have htarget : realCoordinates p ∈ (realChart G z).target := by
    rw [chart_target]
    exact ⟨p, hp, rfl⟩
  exact ThinPartConformalEnergy.inverse_chart_derivative (realChart G z)
    (realChart_maximal G z) (realCoordinates p) htarget v

theorem planarGradient_pair (z : ℍ) (u : H) (p : Plane) (hp : p ∈ sheet G z) (b : Plane) :
    ⟪planarGradient G A z u p, b⟫_ℝ =
      @inner ℝ (TangentSpace P (chartPoint G z p)) _ (grad u (chartPoint G z p))
        (mfderiv P P (realChart G z).symm (realCoordinates p) (realCoordinates b)) := by
  let q := chartPoint G z p
  let V : B := grad u q
  let W : B := mfderiv P P (realChart G z) q V
  let D : B →L[ℝ] B := mfderiv P P (realChart G z).symm (realCoordinates p)
  have hinv : D W = V := inverse_derivative G z p hp V
  have hpair := congrArg (fun v : B =>
    @inner ℝ (TangentSpace P q) _ v (D (realCoordinates b))) hinv
  refine Eq.trans ?_ hpair
  refine Eq.trans ?_ (chart_metric G z p hp W (realCoordinates b)).symm
  change ⟪density p • realCoordinates.symm W, b⟫_ℝ = _
  rw [real_inner_smul_left, realCoordinates_inner, realCoordinates.apply_symm_apply]
  simp only [density, div_eq_mul_inv, one_mul, mul_comm]

theorem planarGradient_norm (z : ℍ) (u : H) (p : Plane) (hp : p ∈ sheet G z) :
    ‖planarGradient G A z u p‖ ^ 2 =
      density p * (@norm (TangentSpace P (chartPoint G z p)) _ (grad u (chartPoint G z p))) ^ 2 := by
  let q := chartPoint G z p
  let V : TangentSpace P q := grad u q
  let W : B := mfderiv P P (realChart G z) q V
  let D : B →L[ℝ] B := mfderiv P P (realChart G z).symm (realCoordinates p)
  let d := planarGradient G A z u p
  have hinv : D W = V := inverse_derivative G z p hp V
  have hdir : D (realCoordinates d) = density p • V := by
    have hd : realCoordinates d = density p • W := by
      change realCoordinates (density p • realCoordinates.symm W) = _
      rw [map_smul, realCoordinates.apply_symm_apply]
    rw [hd]
    exact (D.map_smul (density p) W).trans (congrArg (density p • ·) hinv)
  calc
    ‖d‖ ^ 2 = ⟪d, d⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = @inner ℝ (TangentSpace P q) _ V (D (realCoordinates d)) :=
      planarGradient_pair G A z u p hp d
    _ = @inner ℝ (TangentSpace P q) _ V (density p • V) := by rw [hdir]
    _ = density p * (@norm (TangentSpace P q) _ V) ^ 2 :=
      (real_inner_smul_right V V _).trans (congrArg (density p * ·) (real_inner_self_eq_norm_sq V))

end Bolza.PaperSkeleton.Model.SurfaceGradient

#print axioms Bolza.PaperSkeleton.Model.SurfaceGradient.planarGradient_pair
#print axioms Bolza.PaperSkeleton.Model.SurfaceGradient.planarGradient_norm
