/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradientChartAnalytic
import Bolza.ThinPartConformalLaplacian

noncomputable section

namespace Bolza.SpectralTrace.EigenGradientFlux

open Bundle Filter Function GluedCurve Set TopologicalSpace Topology
open scoped ContDiff Distributions InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityCoordinates EigenTransportChart EigenTransportTest
open EigenGradientChart EigenGradientChartAnalytic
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

def fluxScalar (z : ℍ) (φ : Plane → ℝ) : Space → ℝ :=
  sourceTest G z (fun p => height p ^ 2 * φ p)

theorem fluxScalar_tsupport (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) :
    tsupport (fluxScalar G z φ) ⊆ source G z :=
  sourceTest_tsupport G z φ.hasCompactSupport.mul_left
    ((tsupport_mul_subset_right).trans (φ.tsupport_subset.trans hs))

theorem fluxScalar_smooth (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) :
    ContMDiff P IR ∞ (fluxScalar G z φ) :=
  sourceTest_smooth G z ((height_smooth.pow 2).mul φ.contDiff) φ.hasCompactSupport.mul_left
    ((tsupport_mul_subset_right).trans (φ.tsupport_subset.trans hs))

theorem fluxScalar_pull (z : ℍ) {φ : Plane → ℝ} {p : Plane} (hp : p ∈ sheet G z) :
    density p * fluxScalar G z φ (liftPoint G p) = φ p := by
  have h := sourceTest_pull G z (fun p => height p ^ 2 * φ p) hp
  change fluxScalar G z φ (liftPoint G p) = _ at h
  rw [h, density]
  have hpos : 0 < height p := sheet_subset_upper G z hp
  field_simp [hpos.ne']

/-- The compact field whose area-weighted components are `φ b`. -/
def fluxTest (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) (b : Plane) : ThinPartSourceTests.TestField Space where
  field q := fluxScalar G z φ q • frame (chart G z) (realCoordinates b) q
  regular := by
    intro q
    by_cases hq : q ∈ (chart G z).source
    · have hc := contMDiffAt_of_mem_maximalAtlas (chart_maximal G z) hq
      have hconst := ThinPartFermiCurvature.constant_regular (realCoordinates b) (chart G z q)
      have hf := (hconst.of_le (show (1 : ℕ∞ω) ≤ ω by simp)).mpullback_vectorField_preimage hc
        (ThinPartConformalLaplacian.chart_invertible (chart G z) (chart_maximal G z) q hq) (by simp)
      exact ((fluxScalar_smooth G z hs φ q).of_le (by simp)).smul_section hf
    · rw [chart_source] at hq
      have hz := notMem_tsupport_iff_eventuallyEq.mp
        (fun h => hq (fluxScalar_tsupport G z hs φ h))
      have h0 : ContMDiffAt P (P).tangent 1
          (fun y => (⟨y, (0 : B)⟩ : TangentBundle P Space)) q :=
        Bundle.contMDiffAt_zeroSection ℝ (TangentSpace P : Space → Type)
      apply h0.congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      change (⟨y, fluxScalar G z φ y • frame (chart G z) (realCoordinates b) y⟩ :
        TangentBundle P Space) = ⟨y, (0 : B)⟩
      rw [show fluxScalar G z φ y = 0 from hy, zero_smul] <;> rfl
  compact := by
    letI : CompactSpace Space := CurveAtlas.topology_model.1
    exact HasCompactSupport.of_compactSpace _

theorem fluxTest_tsupport (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) (b : Plane) :
    tsupport (fluxTest G z hs φ b).field ⊆ source G z :=
  (tsupport_smul_subset_left _ _).trans (fluxScalar_tsupport G z hs φ)

theorem divergence_zero_off (X : ThinPartSourceTests.TestField Space) {q : Space}
    (hq : q ∉ tsupport X.field) : div X.field q = 0 := by
  let ha := ThinPartIsometryAnalytic.groups_analytic G.group
  letI := ThinPartAmbientCharts.chartedSpace G.group G.disjoint
  letI := ThinPartAmbientCharts.analytic_manifold G.group G.disjoint ha
  rw [ThinPartSourceTests.divergence_formula G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo]
  let Y := ThinPartSourceTests.pullbackTest G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo X
  have hy : G.quotient.symm q ∉ tsupport Y.field := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have he := notMem_tsupport_iff_eventuallyEq.mp hq
    have hq' : Tendsto G.quotient (𝓝 (G.quotient.symm q)) (𝓝 q) := by
      have ht := (G.quotient.continuous.continuousAt (x := G.quotient.symm q)).tendsto
      simpa only [G.quotient.apply_symm_apply] using ht
    filter_upwards [he.comp_tendsto hq'] with x hx
    change X.field (G.quotient x) = 0 at hx
    let D : B →L[ℝ] B := (mfderiv P P G.quotient x).inverse
    change D (X.field (G.quotient x)) = 0
    exact (congrArg D hx).trans (D.map_zero)
  by_contra h
  exact hy (ThinPartAmbientWeakTests.divergence_support G.group G.disjoint ha
    Y.field Y.regular h)

theorem frame_liftPoint (z : ℍ) (p : Plane) (hp : p ∈ sheet G z) (v : B) :
    frame (chart G z) v (liftPoint G p) =
      mfderiv P P (chart G z).symm (realCoordinates p) v := by
  have hr : realCoordinates p ∈ (chart G z).target := by
    rw [chart_target]
    exact ⟨p, hp, rfl⟩
  have he := congrArg (fun q : Space => (frame (chart G z) v q : B)) (chart_symm G z p)
  exact he.symm.trans (ThinPartConformalLaplacian.frame_inverse
    (chart G z) (chart_maximal G z) (realCoordinates p) hr v)

end Bolza.SpectralTrace.EigenGradientFlux
