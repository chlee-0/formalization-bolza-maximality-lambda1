/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeKleinGradient
import Bolza.KYBall.NativeKleinPatchAtlas
import Bolza.KYBall.NativeTrialWall
import Bolza.KYBall.KleinTrialWall

/-! Read the native weak integrand in the marked Klein charts, where
the selected weak gradients have classical C¹ representatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Bolza.KYBall.NativeKleinWeakPairing

open Bundle Filter GluedCurve MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open ThinPartFermi (Plane)
open NativeKleinMetric (point)
open NativeKleinPatch (chart chart_target_subset inverse_eq)
open NativeKleinPatchAtlas (chart_maximal chart_density)
open PaperSkeleton.SurfaceTheta.DoubleTrial
open KleinDensity (d)
open KleinNativeVolume (areaDensity)
open Gap.GroundStateWeak (gradient pairing)
open ThinPartWeightedDivergence (directional)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A

private abbrev classicalGradient (g : Space → ℝ) : Space → Plane :=
  ThinPartSourceTests.pushforward G.group G.disjoint G.quotient
    (ThinPartAmbientSmoothScalar.smoothGradient G.group G.disjoint (g ∘ G.quotient))

/-- On a marked chart, the native weak integrand with a C¹ test equals the
Klein flux pairing less the native-density load term. -/
theorem integrand_ae (I : ℍ ≃ᵢ ℍ) (z : ℍ)
    (u v : H) (F : Lp ℝ 2 μ) (g t : Space → ℝ)
    (hg : ContMDiff P IR 1 g) (ht : ContMDiff P IR 1 t)
    (hu : ∀ᵐ y ∂μ, gradient G A u y = classicalGradient G g y)
    (hv : ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y)
    (hval : ∀ᵐ y ∂μ, val v y = t y) :
    let c := chart G I z
    ∀ᵐ p ∂volume.restrict c.target,
      areaDensity p * NativeTrialWall.integrand G A u v F (c.symm p) =
        directional (t ∘ point G I) (KleinTrialWall.flux (g ∘ point G I)) p -
          areaDensity p * (t (point G I p) * F (c.symm p)) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let c := chart G I z
  have hT := c.open_target.measurableSet
  have hpos (p : Plane) (hp : p ∈ c.target) : 0 < ThinPartSourceChartGram.density c.symm p := by
    rw [chart_density G I z hp]
    have hd : 0 < d p := chart_target_subset G I z hp
    exact one_div_pos.mpr (mul_pos hd (Real.sqrt_pos.mpr hd))
  have h := TrialWallChart.ae_chart_inverse G c (chart_maximal G I z) hpos (hu.and (hv.and hval))
  change ∀ᵐ p ∂volume.restrict c.target, _
  filter_upwards [ae_restrict_mem hT, h] with p hp h
  rcases h with ⟨hu', hv', hval'⟩
  rw [NativeTrialWall.integrand, hval', mul_sub, inverse_eq G I z hp]
  have hpair : pairing G A u v (point G I p) =
      fderiv ℝ (t ∘ point G I) p (KleinTrialLaplacian.inverseMetricGradient (g ∘ point G I) p) := by
    unfold pairing
    rw [← inverse_eq G I z hp, hu', hv', inverse_eq G I z hp]
    exact NativeKleinGradient.c1_pairing G I (chart_target_subset G I z hp) g t hg ht
  rw [hpair]
  simp only [directional, KleinTrialWall.flux, map_smul, smul_eq_mul]
  ring

/-- Use the branch and test germs to read the integrated native residual
on a measurable piece of the marked chart. -/
theorem branch_setIntegral (I : ℍ ≃ᵢ ℍ) (z : ℍ)
    (u v : H) (F : Lp ℝ 2 μ) (g t : Space → ℝ) (f η : Plane → ℝ)
    (hg : ContMDiff P IR 1 g) (ht : ContMDiff P IR 1 t)
    (hu : ∀ᵐ y ∂μ, gradient G A u y = classicalGradient G g y)
    (hv : ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y)
    (hval : ∀ᵐ y ∂μ, val v y = t y)
    (S : Set Space) (T : Set Plane)
    (hS : MeasurableSet S) (hs : S ⊆ (chart G I z).source)
    (hT : MeasurableSet T) (htarget : T = (chart G I z).target ∩ (chart G I z).symm ⁻¹' S)
    (hf : ∀ᵐ p ∂volume.restrict T, (g ∘ point G I) =ᶠ[𝓝 p] f)
    (hη : ∀ᵐ p ∂volume.restrict T, (t ∘ point G I) =ᶠ[𝓝 p] η)
    (hload : ∀ᵐ p ∂volume.restrict T, F ((chart G I z).symm p) = KleinTrialLaplacian.laplacian f p) :
    (∫ y in S, NativeTrialWall.integrand G A u v F y ∂μ) =
      ∫ p in T, directional η (KleinTrialWall.flux f) p -
        areaDensity p * (η p * KleinTrialLaplacian.laplacian f p) := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let c := chart G I z
  have hsub : T ⊆ c.target := by rw [htarget]; exact inter_subset_left
  have ha := (Measure.restrict_mono hsub le_rfl).absolutelyContinuous.ae_le
    (integrand_ae G A I z u v F g t hg ht hu hv hval)
  apply TrialWallChart.gram_setIntegral G c (chart_maximal G I z) _ S T hS hs hT htarget
    _ (NativeTrialWall.integrand_integrable G A u v F).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hT, ha, hf, hη, hload] with p hp ha' hf' hη' hl
  have hflux : KleinTrialWall.flux (g ∘ point G I) p = KleinTrialWall.flux f p := by
    simp only [KleinTrialWall.flux, KleinTrialLaplacian.inverseMetricGradient,
      KleinTrialLaplacian.euler, TrialWallLaplacian.gradient, hf'.fderiv_eq]
  have htest : t (point G I p) = η p := hη'.self_of_nhds
  rw [chart_density G I z (hsub hp), ha', htest, hl]
  change fderiv ℝ (t ∘ point G I) p (KleinTrialWall.flux (g ∘ point G I) p) - _ =
    fderiv ℝ η p (KleinTrialWall.flux f p) - _
  rw [hη'.fderiv_eq, hflux]

end Bolza.KYBall.NativeKleinWeakPairing

#print axioms Bolza.KYBall.NativeKleinWeakPairing.integrand_ae
#print axioms Bolza.KYBall.NativeKleinWeakPairing.branch_setIntegral
