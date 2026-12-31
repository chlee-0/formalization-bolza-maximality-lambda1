/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Gap.GroundStateWeak
import Bolza.KYBall.HLineMinMax
import Bolza.KYBall.TrialWallChart
import Bolza.KYBall.TrialWallLaplacian

/-! The native weak pairing and load on a straightened trial wall. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeTrialWall

open Bundle GluedCurve MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open ThinPartWeightedDivergence (directional)
open ThinPartConformalLaplacian (flatLaplacian)
open Gap.GroundStateWeak (pairing)
open TrialWallLaplacian (gradient)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "P" => 𝓘(ℝ, Plane)

/-- The residual in the native integration-by-parts test. -/
def integrand (u t : H) (F : Lp ℝ 2 μ) (y : Space) : ℝ :=
  pairing G A u t y - F y * val t y

theorem integrand_integrable (u t : H) (F : Lp ℝ 2 μ) :
    Integrable (integrand G A u t F) μ := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hpair : Integrable (pairing G A u t) μ :=
    ThinPartSourceOperator.pairing_integrable G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo (LocalMaximalityCurveDensityRegularity.cover_isometry
        G.metric G.projection G.localDiffeo G.pullback) A u t
  exact hpair.sub ((Lp.memLp F).integrable_mul (Lp.memLp (val t)))

/-- The integrated native residual is exactly the weak Laplacian test. -/
theorem integral_integrand (u t : H) (F : Lp ℝ 2 μ) :
    (∫ y, integrand G A u t F y ∂μ) =
      Reference.energy G A u t - inner ℝ F (val t) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  have hpair : Integrable (pairing G A u t) μ :=
    ThinPartSourceOperator.pairing_integrable G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo (LocalMaximalityCurveDensityRegularity.cover_isometry
        G.metric G.projection G.localDiffeo G.pullback) A u t
  have hload : Integrable (fun y => F y * val t y) μ :=
    (Lp.memLp F).integrable_mul (Lp.memLp (val t))
  calc
    _ = (∫ y, pairing G A u t y ∂μ) - ∫ y, F y * val t y ∂μ :=
      integral_sub hpair hload
    _ = _ := by
      rw [HLineMinMax.energy_eq_dirichlet, L2.inner_def]
      simp only [Real.inner_apply]
      rfl

/-- A wall in one conformal chart supplies a native residual identity on
its two patches, given the pairing, test value and branch load readouts. -/
theorem weak_across_chart_wall (u t : H) (F : Lp ℝ 2 μ)
    (chart : OpenPartialHomeomorph Space Plane)
    (hc : chart ∈ IsManifold.maximalAtlas P ω Space)
    (q f g η : Plane → ℝ) (hη : ContDiff ℝ 1 η)
    {a m b c d : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d)
    {S₁ S₂ : Set Space}
    (hS₁ : MeasurableSet S₁) (hs₁ : S₁ ⊆ chart.source)
    (hS₂ : MeasurableSet S₂) (hs₂ : S₂ ⊆ chart.source)
    (ht₁ : Icc ((a, c) : Plane) (m, d) = chart.target ∩ chart.symm ⁻¹' S₁)
    (ht₂ : Icc ((m, c) : Plane) (b, d) = chart.target ∩ chart.symm ⁻¹' S₂)
    (hq : ∀ p ∈ chart.target, 0 ≤ q p)
    (hmetric : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      ∀ p ∈ chart.target, ∀ v w : Plane,
        inner ℝ (mfderiv P P chart.symm p v) (mfderiv P P chart.symm p w) =
          q p * (v.1 * w.1 + v.2 * w.2))
    (hf : ∀ p ∈ Icc ((a, c) : Plane) (m, d), ContDiffAt ℝ 2 f p)
    (hg : ∀ p ∈ Icc ((m, c) : Plane) (b, d), ContDiffAt ℝ 2 g p)
    (hLeft : ∀ y, η (a, y) = 0) (hRight : ∀ y, η (b, y) = 0)
    (hBottom : ∀ x, η (x, c) = 0) (hTop : ∀ x, η (x, d) = 0)
    (hWall : ∀ y ∈ Icc c d, fderiv ℝ f (m, y) (1, 0) = fderiv ℝ g (m, y) (1, 0))
    (hLoad₁ : ∀ᵐ p ∂volume.restrict (Icc ((a, c) : Plane) (m, d)),
      flatLaplacian f p = q p * F (chart.symm p))
    (hLoad₂ : ∀ᵐ p ∂volume.restrict (Icc ((m, c) : Plane) (b, d)),
      flatLaplacian g p = q p * F (chart.symm p))
    (hPair₁ : ∀ᵐ p ∂volume.restrict (Icc ((a, c) : Plane) (m, d)),
      q p * pairing G A u t (chart.symm p) = directional η (gradient f) p)
    (hPair₂ : ∀ᵐ p ∂volume.restrict (Icc ((m, c) : Plane) (b, d)),
      q p * pairing G A u t (chart.symm p) = directional η (gradient g) p)
    (hTest₁ : ∀ᵐ p ∂volume.restrict (Icc ((a, c) : Plane) (m, d)),
      val t (chart.symm p) = η p)
    (hTest₂ : ∀ᵐ p ∂volume.restrict (Icc ((m, c) : Plane) (b, d)),
      val t (chart.symm p) = η p) :
    (∫ y in S₁, integrand G A u t F y ∂μ) +
      (∫ y in S₂, integrand G A u t F y ∂μ) = 0 := by
  have hsub₁ : Icc ((a, c) : Plane) (m, d) ⊆ chart.target := by
    rw [ht₁]
    exact inter_subset_left
  have hsub₂ : Icc ((m, c) : Plane) (b, d) ⊆ chart.target := by
    rw [ht₂]
    exact inter_subset_left
  have hInt := (integrand_integrable G A u t F).aestronglyMeasurable
  have htransport {S : Set Space} {T : Set Plane} (w : Plane → ℝ)
      (hS : MeasurableSet S) (hs : S ⊆ chart.source)
      (hT : MeasurableSet T) (ht : T = chart.target ∩ chart.symm ⁻¹' S)
      (hsub : T ⊆ chart.target)
      (hpair : ∀ᵐ p ∂volume.restrict T,
        q p * pairing G A u t (chart.symm p) = directional η (gradient w) p)
      (htest : ∀ᵐ p ∂volume.restrict T, val t (chart.symm p) = η p) :
      (∫ y in S, integrand G A u t F y ∂μ) =
        ∫ p in T, directional η (gradient w) p - q p * (η p * F (chart.symm p)) := by
    refine TrialWallChart.conformal_setIntegral G chart hc q _ S T hS hs hT ht
      (fun p hp => hq p (hsub hp)) (fun p hp => hmetric p (hsub hp)) _ hInt ?_
    filter_upwards [hpair, htest] with p hp hvalue
    rw [integrand, mul_sub, hp, hvalue]
    ring
  rw [htransport f hS₁ hs₁ measurableSet_Icc ht₁ hsub₁ hPair₁ hTest₁,
    htransport g hS₂ hs₂ measurableSet_Icc ht₂ hsub₂ hPair₂ hTest₂]
  exact TrialWallLaplacian.weak_across_wall ham hmb hcd f g η q
    (fun p => F (chart.symm p)) (fun p => F (chart.symm p)) hη
    hf hg hLeft hRight hBottom hTop hWall hLoad₁ hLoad₂

end Bolza.KYBall.NativeTrialWall

#print axioms Bolza.KYBall.NativeTrialWall.integral_integrand
#print axioms Bolza.KYBall.NativeTrialWall.weak_across_chart_wall
