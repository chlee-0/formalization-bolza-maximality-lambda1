/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientMetric
import Bolza.SpectralTrace.EigenGradientFlux

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientFluxDivergence

open Bundle Filter Function GluedCurve Set TopologicalSpace Topology
open scoped ContDiff Distributions InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenTransportChart EigenTransportTest
open EigenGradientChart EigenGradientChartAnalytic
open EigenGradientMetric EigenGradientFlux
open ThinPartConformalLaplacian (frame)
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
local notation "IR" => 𝓘(ℝ, ℝ)

variable (G : Geometry)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "div" => ThinPartSourceTests.divergence G.group G.projection G.quotient

theorem fluxTest_frame (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) (b t : Plane) (ht : t ∈ sheet G z) (v : B) :
    letI := gR
    @inner ℝ (TangentSpace P (liftPoint G t)) _ ((fluxTest G z hs φ b).field (liftPoint G t))
      (frame (chart G z) v (liftPoint G t)) =
      φ t * ((realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2) := by
  letI := gR
  let q := liftPoint G t
  let D : B →L[ℝ] B := mfderiv P P (chart G z).symm (realCoordinates t)
  let c := fluxScalar G z φ q
  have h₁ : (fluxTest G z hs φ b).field q = c • D (realCoordinates b) :=
    congrArg (c • ·) (frame_liftPoint G z t ht (realCoordinates b))
  have h₂ : frame (chart G z) v q = D v := frame_liftPoint G z t ht v
  have he := congrArg₂ (fun (x y : B) => @inner ℝ (TangentSpace P q) _ x y) h₁ h₂
  refine he.trans ((real_inner_smul_left (F := TangentSpace P q)
    (D (realCoordinates b)) (D v) c).trans ?_)
  calc
    _ = c * (density t * ((realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2)) :=
      congrArg (c * ·) (chart_metric_liftPoint G z t ht (realCoordinates b) v)
    _ = (density t * c) * ((realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2) := by ring
    _ = _ := congrArg (· * ((realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2))
      (fluxScalar_pull G z (φ := φ) ht)

theorem fluxTest_divergence (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) (b p : Plane) (hp : p ∈ sheet G z) :
    density p * div (fluxTest G z hs φ b).field (liftPoint G p) =
      fderiv ℝ (φ : Plane → ℝ) p b := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
    (ThinPartCurvatureIntegral.source_surjective G.group G.projection G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 B (fun q : Space => TangentSpace P q) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  let X := fluxTest G z hs φ b
  let r := realCoordinates p
  have hr : r ∈ (chart G z).target := by
    rw [chart_target]
    exact ⟨p, hp, rfl⟩
  have hm (s : B) (h : s ∈ (chart G z).target) (u v : B) :
      inner ℝ (mfderiv P P (chart G z).symm s u) (mfderiv P P (chart G z).symm s v) =
        density (realCoordinates.symm s) * (u.1 * v.1 + u.2 * v.2) := by
    rw [chart_target] at h
    obtain ⟨t, ht, rfl⟩ := h
    simpa only [realCoordinates.symm_apply_apply] using chart_metric G z t ht u v
  have hd := ThinPartConformalLaplacian.divergence_coordinates (chart G z)
    (chart_maximal G z) (density ∘ realCoordinates.symm) hm X.field r hr
    (X.regular.mdifferentiable (by simp) _)
  let F (v : B) (q : Space) : ℝ :=
    @inner ℝ (TangentSpace P q) _ (X.field q) (frame (chart G z) v q)
  let c (v : B) : ℝ := (realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2
  have he (v : B) : F v ∘ (chart G z).symm =ᶠ[𝓝 r]
      (fun t : B => φ (realCoordinates.symm t) * c v) := by
    filter_upwards [(chart G z).open_target.mem_nhds hr] with t ht
    rw [chart_target] at ht
    obtain ⟨s, hs', rfl⟩ := ht
    change F v ((chart G z).symm (realCoordinates s)) =
      φ (realCoordinates.symm (realCoordinates s)) * c v
    rw [realCoordinates.symm_apply_apply]
    exact (congrArg (F v) (chart_symm G z s)).trans (fluxTest_frame G z hs φ b s hs' v)
  let L := (fderiv ℝ (φ : Plane → ℝ) p).comp realCoordinates.symm.toContinuousLinearMap
  have hφ₀ : HasFDerivAt (φ : Plane → ℝ) (fderiv ℝ (φ : Plane → ℝ) p) (realCoordinates.symm r) := by
    simpa only [r, realCoordinates.symm_apply_apply] using (φ.contDiff.differentiable (by simp) p).hasFDerivAt
  have hφ : HasFDerivAt (fun t : B => φ (realCoordinates.symm t)) L r :=
    hφ₀.comp r realCoordinates.symm.hasFDerivAt
  have hD (v : B) : fderiv ℝ (F v ∘ (chart G z).symm) r v = c v * L v := by
    have hmul : HasFDerivAt (fun t : B => φ (realCoordinates.symm t) * c v) (c v • L) r :=
      hφ.mul_const (c v)
    exact congrArg (fun M : B →L[ℝ] ℝ => M v) ((he v).fderiv_eq.trans hmul.fderiv)
  change (density ∘ realCoordinates.symm) r * ThinPartMetricDivergence.divergence X.field
      ((chart G z).symm r) =
    fderiv ℝ (F (1, 0) ∘ (chart G z).symm) r (1, 0) +
      fderiv ℝ (F (0, 1) ∘ (chart G z).symm) r (0, 1) at hd
  rw [hD (1, 0), hD (0, 1)] at hd
  have hl : c (1, 0) * L (1, 0) + c (0, 1) * L (0, 1) =
      fderiv ℝ (φ : Plane → ℝ) p b := by
    have hc₁ : c (1, 0) = (realCoordinates b).1 := by
      change (realCoordinates b).1 * 1 + (realCoordinates b).2 * 0 = _
      rw [mul_one, mul_zero, add_zero]
    have hc₂ : c (0, 1) = (realCoordinates b).2 := by
      change (realCoordinates b).1 * 0 + (realCoordinates b).2 * 1 = _
      rw [mul_zero, mul_one, zero_add]
    rw [hc₁, hc₂, ← ThinPartWeightedDivergence.linear_components L (realCoordinates b)]
    change fderiv ℝ (φ : Plane → ℝ) p (realCoordinates.symm (realCoordinates b)) = _
    exact congrArg (fderiv ℝ (φ : Plane → ℝ) p) (realCoordinates.symm_apply_apply b)
  have hdiv : div X.field = ThinPartMetricDivergence.divergence X.field :=
    ThinPartMetricDivergence.source_divergence G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG X.field X.regular
  change density p * div X.field (liftPoint G p) = _
  rw [hdiv]
  have hbase := congrArg (fun q : Space => density p * ThinPartMetricDivergence.divergence X.field q)
    (chart_symm G z p)
  exact hbase.symm.trans ((by simpa only [r, Function.comp_apply, realCoordinates.symm_apply_apply]
    using hd : density p * ThinPartMetricDivergence.divergence X.field
      ((chart G z).symm (realCoordinates p)) = _).trans hl)

end Bolza.SpectralTrace.EigenGradientFluxDivergence
