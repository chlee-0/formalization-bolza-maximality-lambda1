/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenTransportIntegral
import Bolza.SpectralTrace.EigenTransportTest
import Bolza.ThinPartSourceSmooth

noncomputable section

namespace Bolza.SpectralTrace.EigenTransportH1Test

open Bundle GluedCurve MeasureTheory Set TopologicalSpace
open scoped Distributions Manifold UpperHalfPlane
open EigenTransportIntegral (source_integral)
open EigenRegularityCoordinates EigenTransportChart EigenTransportTest EigenRegularityNative

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance sourceCompact : CompactSpace Space := CurveAtlas.topology_model.1

variable (G : WPNativeBolzaEvaluation.Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "μ" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "val" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "energy" => ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A

/-- The scalar pairing of the zero-extended test is exactly height-weighted
Euclidean mass on the patch. -/
theorem sourceTest_mass (v : Lp ℝ 2 (nativeVolume G)) (z : ℍ) (Ω : Opens Plane)
    (hs : (Ω : Set Plane) ⊆ sheet G z) (φ : 𝓓(Ω, ℝ)) :
    (∫ q, v q * sourceTest G z φ q ∂nativeVolume G) =
      ∫ p in (Ω : Set Plane), (1 / height p ^ 2) *
        coordinateLift (fun w => v (G.projection w)) p * φ p := by
  have htest := sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  have hm := (Lp.aestronglyMeasurable v).mul htest.continuous.measurable.aestronglyMeasurable
  have hz : ∀ q ∉ source G z, v q * sourceTest G z φ q = 0 := by
    intro q hq
    rw [sourceTest, indicator_of_notMem hq, mul_zero]
  let F : Plane → ℝ := fun p => (1 / height p ^ 2) *
    coordinateLift (fun w => v (G.projection w)) p * φ p
  have he : EqOn (fun p => (1 / height p ^ 2) *
      coordinateLift (fun w => v (G.projection w) * sourceTest G z φ (G.projection w)) p)
      F (sheet G z) := by
    intro p hp
    have ht := sourceTest_pull G z φ hp
    change sourceTest G z φ (G.projection (UpperHalfPlane.ofComplex (coordinates.symm p))) =
      φ p at ht
    simp only [F, coordinateLift, Function.comp_apply, ht, mul_assoc]
  have hzero : ∀ p ∉ (Ω : Set Plane), F p = 0 := by
    intro p hp
    simp only [F, φ.zero_on_compl hp, Pi.zero_apply, mul_zero]
  calc
    _ = ∫ q in source G z, v q * sourceTest G z φ q ∂nativeVolume G :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ p in sheet G z, (1 / height p ^ 2) *
        coordinateLift (fun w => v (G.projection w) * sourceTest G z φ (G.projection w)) p :=
      source_integral G z _ hm.restrict
    _ = ∫ p in sheet G z, F p := setIntegral_congr_fun (sheet_open G z).measurableSet he
    _ = ∫ p, F p := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => hzero p (fun h => hp (hs h)))
    _ = ∫ p in (Ω : Set Plane), F p := (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm

/-- Install the transported scalar test in the actual full native H¹ space
using the smooth source operator and its H¹ lift. -/
def h1Test (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z) (φ : 𝓓(Ω, ℝ)) :
    letI := gR
    H := by
  letI := gR
  let hφ := sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  exact ThinPartSourceOperator.h1Lift G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A
    (ThinPartSourceSmooth.element G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (sourceTest G z φ) hφ)

theorem h1Test_value_ae (z : ℍ) {Ω : Opens Plane} (hs : (Ω : Set Plane) ⊆ sheet G z)
    (φ : 𝓓(Ω, ℝ)) :
    letI := gR
    val (h1Test G A z hs φ) =ᵐ[nativeVolume G] sourceTest G z φ := by
  letI := gR
  let hφ := sourceTest_smooth G z φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hs)
  let t := ThinPartSourceSmooth.element G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A (sourceTest G z φ) hφ
  let w := ThinPartSourceSmooth.value G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG (sourceTest G z φ) hφ
  have he : val (h1Test G A z hs φ) = w :=
    (ThinPartSourceOperator.h1Lift_value G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A t).trans
      (ThinPartSourceSmooth.element_value G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG A (sourceTest G z φ) hφ)
  have hw : val (h1Test G A z hs φ) =ᵐ[μ] w :=
    Filter.EventuallyEq.of_eq (congrArg (fun a : Lp ℝ 2 μ => (a : Space → ℝ)) he)
  exact hw.trans (ThinPartSourceSmooth.value_ae G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG (sourceTest G z φ) hφ)

/-- The native L² inner product with the transported H¹ test is the desired
weighted scalar term in the Euclidean weak equation. -/
theorem h1Test_mass (v : Lp ℝ 2 (nativeVolume G)) (z : ℍ) {Ω : Opens Plane}
    (hs : (Ω : Set Plane) ⊆ sheet G z) (φ : 𝓓(Ω, ℝ)) :
    letI := gR
    inner ℝ v (val (h1Test G A z hs φ)) =
      ∫ p in (Ω : Set Plane), (1 / height p ^ 2) *
        coordinateLift (fun w => v (G.projection w)) p * φ p := by
  letI := gR
  let x : Lp ℝ 2 μ := v
  let w : Lp ℝ 2 μ := val (h1Test G A z hs φ)
  have hw : w =ᵐ[μ] sourceTest G z φ := h1Test_value_ae G A z hs φ
  calc
    _ = ∫ y, inner ℝ (x y) (w y) ∂μ := L2.inner_def x w
    _ = ∫ y, x y * sourceTest G z φ y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hw] with y hy
      simp [hy, RCLike.inner_apply, mul_comm]
    _ = _ := sourceTest_mass G v z Ω hs φ

/-- The full eigen-equation can now be tested on the actual descended tests,
with its scalar side reduced to the compact Euclidean patch. -/
theorem exists_h1_weighted_equation {e : ℝ} {v : Lp ℝ 2 (nativeVolume G)}
    (hv : v ∈ eigenspaceAt G A e) :
    letI := gR
    ∃ u : H, val u = v ∧ ∀ (z : ℍ) (Ω : Opens Plane) (hs : (Ω : Set Plane) ⊆ sheet G z)
      (φ : 𝓓(Ω, ℝ)),
      energy u (h1Test G A z hs φ) =
        e * ∫ p in (Ω : Set Plane), (1 / height p ^ 2) *
          coordinateLift (fun w => v (G.projection w)) p * φ p := by
  letI := gR
  obtain ⟨u, hu, he⟩ := eigenspace_weak G A hv
  exact ⟨u, hu, fun z _ hs φ => (he _).trans (congrArg (e * ·) (h1Test_mass G A v z hs φ))⟩

end Bolza.SpectralTrace.EigenTransportH1Test
