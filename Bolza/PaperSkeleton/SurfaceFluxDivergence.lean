/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceFlux

noncomputable section

namespace Bolza.PaperSkeleton.Model.SurfaceFluxDivergence

open Bundle Filter Function Set TopologicalSpace Topology
open scoped Bundle ContDiff Distributions InnerProductSpace Manifold UpperHalfPlane
open SurfacePatch SurfaceGradientChart SurfaceGradient SurfaceFlux
open YangYau.ComplexAtlasCharts (realChart)
open YangYau.ComplexAtlasRealCompatibility (realChart_maximal)
open SpectralTrace.EigenRegularityCoordinates
open SpectralTrace.EigenGradientChart (realCoordinates density)
open ThinPartConformalLaplacian (frame)

local notation "B" => ThinPartFermi.Plane
local notation "P" => 𝓘(ℝ, B)
variable (G : Surface)

local notation "div" => ThinPartSourceTests.divergence G.group G.projection G.quotient

theorem fluxTest_frame (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) (b t : Plane) (ht : t ∈ sheet G z) (v : B) :
    @inner ℝ (TangentSpace P (chartPoint G z t)) _ ((fluxTest G z hs φ b).field (chartPoint G z t))
      (frame (realChart G z) v (chartPoint G z t)) =
      φ t * ((realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2) := by
  let q := chartPoint G z t
  let D : B →L[ℝ] B := mfderiv P P (realChart G z).symm (realCoordinates t)
  let c := fluxScalar G z φ q
  have h₁ : (fluxTest G z hs φ b).field q = c • D (realCoordinates b) :=
    congrArg (c • ·) (frame_chartPoint G z t ht (realCoordinates b))
  have h₂ : frame (realChart G z) v q = D v := frame_chartPoint G z t ht v
  have he := congrArg₂ (fun (x y : B) => @inner ℝ (TangentSpace P q) _ x y) h₁ h₂
  refine he.trans ((real_inner_smul_left (F := TangentSpace P q)
    (D (realCoordinates b)) (D v) c).trans ?_)
  calc
    _ = c * (density t * ((realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2)) :=
      congrArg (c * ·) ((chart_metric G z t ht (realCoordinates b) v).trans
        (by simp only [density, div_eq_mul_inv, one_mul, mul_comm]))
    _ = (density t * c) * ((realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2) := by ring
    _ = _ := congrArg (· * ((realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2))
      (fluxScalar_pull G z (φ := φ) ht)

theorem fluxTest_divergence (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) (b p : Plane) (hp : p ∈ sheet G z) :
    density p * div (fluxTest G z hs φ b).field (chartPoint G z p) =
      fderiv ℝ (φ : Plane → ℝ) p b := by
  letI := regularMetric G
  let X := fluxTest G z hs φ b
  let r := realCoordinates p
  have hr : r ∈ (realChart G z).target := by
    rw [chart_target]
    exact ⟨p, hp, rfl⟩
  have hm (s : B) (h : s ∈ (realChart G z).target) (u v : B) :
      inner ℝ (mfderiv P P (realChart G z).symm s u) (mfderiv P P (realChart G z).symm s v) =
        density (realCoordinates.symm s) * (u.1 * v.1 + u.2 * v.2) := by
    rw [chart_target] at h
    obtain ⟨t, ht, rfl⟩ := h
    simpa only [realCoordinates.symm_apply_apply, density, div_eq_mul_inv, one_mul, mul_comm]
      using chart_metric G z t ht u v
  have hd := ThinPartConformalLaplacian.divergence_coordinates (realChart G z)
    (realChart_maximal G z) (density ∘ realCoordinates.symm) hm X.field r hr
    (X.regular.mdifferentiable (by simp) _)
  let F (v : B) (q : G.carrier) : ℝ :=
    @inner ℝ (TangentSpace P q) _ (X.field q) (frame (realChart G z) v q)
  let c (v : B) : ℝ := (realCoordinates b).1 * v.1 + (realCoordinates b).2 * v.2
  have he (v : B) : F v ∘ (realChart G z).symm =ᶠ[𝓝 r]
      (fun t : B => φ (realCoordinates.symm t) * c v) := by
    filter_upwards [(realChart G z).open_target.mem_nhds hr] with t ht
    rw [chart_target] at ht
    obtain ⟨s, hs', rfl⟩ := ht
    change F v ((realChart G z).symm (realCoordinates s)) =
      φ (realCoordinates.symm (realCoordinates s)) * c v
    rw [realCoordinates.symm_apply_apply]
    exact fluxTest_frame G z hs φ b s hs' v
  let L := (fderiv ℝ (φ : Plane → ℝ) p).comp realCoordinates.symm.toContinuousLinearMap
  have hφ₀ : HasFDerivAt (φ : Plane → ℝ) (fderiv ℝ (φ : Plane → ℝ) p) (realCoordinates.symm r) := by
    simpa only [r, realCoordinates.symm_apply_apply] using (φ.contDiff.differentiable (by simp) p).hasFDerivAt
  have hφ : HasFDerivAt (fun t : B => φ (realCoordinates.symm t)) L r :=
    hφ₀.comp r realCoordinates.symm.hasFDerivAt
  have hD (v : B) : fderiv ℝ (F v ∘ (realChart G z).symm) r v = c v * L v := by
    have hmul : HasFDerivAt (fun t : B => φ (realCoordinates.symm t) * c v) (c v • L) r :=
      hφ.mul_const (c v)
    exact congrArg (fun M : B →L[ℝ] ℝ => M v) ((he v).fderiv_eq.trans hmul.fderiv)
  change (density ∘ realCoordinates.symm) r * ThinPartMetricDivergence.divergence X.field
      ((realChart G z).symm r) =
    fderiv ℝ (F (1, 0) ∘ (realChart G z).symm) r (1, 0) +
      fderiv ℝ (F (0, 1) ∘ (realChart G z).symm) r (0, 1) at hd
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
      G.projection_eq G.localDiffeo G.pullback X.field X.regular
  change density p * div X.field (chartPoint G z p) = _
  rw [hdiv]
  exact (show density p * ThinPartMetricDivergence.divergence X.field
      (chartPoint G z p) = _ by
    simpa only [r, chartPoint, Function.comp_apply, realCoordinates.symm_apply_apply] using hd).trans hl

end Bolza.PaperSkeleton.Model.SurfaceFluxDivergence

#print axioms Bolza.PaperSkeleton.Model.SurfaceFluxDivergence.fluxTest_divergence
