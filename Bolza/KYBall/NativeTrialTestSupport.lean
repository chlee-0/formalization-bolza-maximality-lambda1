/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeTrialWall
import Bolza.KYBall.OctagonTrialC1Admission

/-! Localize a native trial residual to the support of its scalar test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.NativeTrialTestSupport

open Bundle Filter GluedCurve MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open Gap.GroundStateWeak (gradient pairing)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "μ" => BolzaSpectralInput.nativeVolume G
local notation "H" => Reference.H1 G A
local notation "val" => Reference.value G A
local notation "D" => Reference.energy G A

/-- Classical gradient used in the C¹ admission to the selected native H¹ domain. -/
abbrev classicalGradient (t : Space → ℝ) : Space → ThinPartFermi.Plane :=
  ThinPartSourceTests.pushforward G.group G.disjoint G.quotient
    (ThinPartAmbientSmoothScalar.smoothGradient G.group G.disjoint (t ∘ G.quotient))

/-- A native H¹ test with a C¹ scalar representative has the classical
gradient of that representative. This applies to the localized tests
selected by the smooth partition of unity. -/
theorem gradient_of_c1_value (v : H) (t : Space → ℝ)
    (ht : ContMDiff P IR 1 t) (hval : ∀ᵐ y ∂μ, val v y = t y) :
    ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  letI : CompactSpace Space := CurveTopology.compact_space
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  obtain ⟨w, hw, hgrad⟩ := OctagonTrialC1Admission.c1_admission_with_gradient
    G.group G.disjoint A G.projection G.quotient G.projection_eq G.localDiffeo hg t ht
  have heq : v = w := by
    apply Subtype.ext
    change val v = val w
    apply Lp.ext
    filter_upwards [hval, hw] with y hv hy
    exact hv.trans hy.symm
  rw [heq]
  exact hgrad

private theorem classicalGradient_zero (t : Space → ℝ) (ht : ContMDiff P IR 1 t)
    {y : Space} (hy : y ∉ tsupport t) :
    classicalGradient G t y = 0 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  letI : CompactSpace Space := CurveTopology.compact_space
  let v : TangentSpace P y := classicalGradient G t y
  have he : t =ᶠ[𝓝 y] (fun _ : Space => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
  have hd₀ : mfderiv P IR (fun _ : Space => (0 : ℝ)) y = 0 := mfderiv_const
  have hd : mfderiv P IR t y = 0 := by
    simpa only [hd₀, ContinuousLinearMap.comp_zero] using (he.mfderiv_eq (I := P) (I' := IR))
  have hp := OctagonTrialC1Admission.c1_gradient_pair G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) t ht y v
  change @inner ℝ (TangentSpace P y) _ v v = _ at hp
  have hv : @inner ℝ (TangentSpace P y) _ v v = 0 := by
    simpa only [hd, IsZeroApply.zero_apply, map_zero] using hp
  have hz : v = (0 : TangentSpace P y) :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp hv
  exact hz

theorem integrand_zero_off (u v : H) (F : Lp ℝ 2 μ)
    (t : Space → ℝ) (ht : ContMDiff P IR 1 t)
    (hv : ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y)
    (hval : ∀ᵐ y ∂μ, val v y = t y) :
    ∀ᵐ y ∂μ, y ∉ tsupport t → NativeTrialWall.integrand G A u v F y = 0 := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  filter_upwards [hv, hval] with y hgrad hy hout
  unfold NativeTrialWall.integrand pairing
  rw [hgrad, classicalGradient_zero G t ht hout, inner_zero_right, hy,
    image_eq_zero_of_notMem_tsupport hout, mul_zero, sub_zero]

/-- A supported native test can be integrated on the two chart pieces
when their shared boundary has zero native volume. -/
theorem energy_sub_load_eq_add (u v : H) (F : Lp ℝ 2 μ)
    (t : Space → ℝ) (ht : ContMDiff P IR 1 t)
    (hv : ∀ᵐ y ∂μ, gradient G A v y = classicalGradient G t y)
    (hval : ∀ᵐ y ∂μ, val v y = t y)
    (S₁ S₂ : Set Space) (hS₂ : MeasurableSet S₂)
    (hnull : μ (S₁ ∩ S₂) = 0) (hs : tsupport t ⊆ S₁ ∪ S₂) :
    D u v - inner ℝ F (val v) =
      (∫ y in S₁, NativeTrialWall.integrand G A u v F y ∂μ) +
        ∫ y in S₂, NativeTrialWall.integrand G A u v F y ∂μ := by
  let f := NativeTrialWall.integrand G A u v F
  have hzero : ∀ᵐ y ∂μ, y ∉ S₁ ∪ S₂ → f y = 0 := by
    filter_upwards [integrand_zero_off G A u v F t ht hv hval] with y hy hout
    exact hy (fun h => hout (hs h))
  have hneq : ∀ᵐ y ∂μ, y ∉ S₁ ∩ S₂ := by
    apply ae_iff.mpr
    simp only [not_not]
    change μ (S₁ ∩ S₂) = 0
    exact hnull
  have he : S₁ \ S₂ =ᵐ[μ] S₁ := by
    filter_upwards [hneq] with y hy
    exact ⟨fun h => h.1, fun h => ⟨h, fun h₂ => hy ⟨h, h₂⟩⟩⟩
  have hset : S₁ ∪ S₂ = (S₁ \ S₂) ∪ S₂ := by
    ext y
    by_cases hy : y ∈ S₂ <;> simp [hy]
  have hdis : Disjoint (S₁ \ S₂) S₂ :=
    Set.disjoint_left.mpr fun _ hy hs' => hy.2 hs'
  have hi := NativeTrialWall.integrand_integrable G A u v F
  rw [← NativeTrialWall.integral_integrand, ← setIntegral_eq_integral_of_ae_compl_eq_zero hzero,
    hset, setIntegral_union hdis hS₂ hi.integrableOn hi.integrableOn, setIntegral_congr_set he]

end Bolza.KYBall.NativeTrialTestSupport

#print axioms Bolza.KYBall.NativeTrialTestSupport.integrand_zero_off
#print axioms Bolza.KYBall.NativeTrialTestSupport.energy_sub_load_eq_add

#print axioms Bolza.KYBall.NativeTrialTestSupport.gradient_of_c1_value
