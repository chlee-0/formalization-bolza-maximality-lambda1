/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceIBP
public import Bolza.LocalMaximalitySourceTestSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceDivergenceDensity
open Topology Set MeasureTheory Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

def smulTest (r : M → ℝ) (hr : ContMDiff P IR 1 r) (X : ThinPartSourceTests.TestField M) :
    ThinPartSourceTests.TestField M := by
  refine ⟨fun p => r p • X.field p,hr.smul_section X.regular,?_⟩
  change HasCompactSupport (r • X.field)
  exact X.compact.smul_left

variable (g0 gh : RiemannianBundle (fun p : M => TangentSpace P p))
  (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : LocalDisjoint Γ0) (pr0 : ℍ → M) (e0 : Ambient Γ0 ≃ₜ M)
  (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z) (sm0 : IsLocalDiffeomorph C P ω pr0)
  (hg0 : letI := g0
    ∀ (z : ℍ) (v w : TangentSpace C z),inner ℝ (mfderiv C P pr0 z v) (mfderiv C P pr0 z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (Γh : Subgroup (ℍ ≃ᵢ ℍ)) (hh : LocalDisjoint Γh) (prh : ℍ → M) (eh : Ambient Γh ≃ₜ M)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z) (smh : IsLocalDiffeomorph C P ω prh)
  (hgh : letI := gh
    ∀ (z : ℍ) (v w : TangentSpace C z),inner ℝ (mfderiv C P prh z v) (mfderiv C P prh z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
set_option quotPrecheck false in
local notation "μ0" => (letI := g0; ThinPartSourceVolume.metricVolume Γ0 h0 e0)
set_option quotPrecheck false in
local notation "μh" => (letI := gh; ThinPartSourceVolume.metricVolume Γh hh eh)

include ep0 sm0 hg0 eph smh hgh in
/-- Actual source smooth IBP and test separation derive the geometric density-divergence law. -/
theorem divergence_scale (r : M → ℝ) (hr : ContMDiff P IR 1 r) (hpos : ∀ p,0<r p)
    (hvol : μh=(μ0).withDensity (fun p => ENNReal.ofReal (r p))) (X : ThinPartSourceTests.TestField M) :
    ∀ᵐ p ∂μ0,r p * ThinPartSourceTests.divergence Γh prh eh X.field p =
      ThinPartSourceTests.divergence Γ0 pr0 e0 (smulTest r hr X).field p := by
  let Xr := smulTest r hr X
  let dF : (M → ℝ) → M → Plane → ℝ := fun f p v =>
    (NormedSpace.fromTangentSpace (f p)) (mfderiv P IR f p v)
  let d0 := fun p => ThinPartSourceTests.divergence Γ0 pr0 e0 Xr.field p
  let dh := fun p => ThinPartSourceTests.divergence Γh prh eh X.field p
  have hm : Measurable r := hr.continuous.measurable
  have int_scale (F : M → ℝ) : (∫ p,F p ∂μh) = ∫ p,r p * F p ∂μ0 := by
    rw [hvol,integral_withDensity_eq_integral_toReal_smul (μ := μ0)
      (f := fun p => ENNReal.ofReal (r p)) (ENNReal.measurable_ofReal.comp hm)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    have he : (fun p => (ENNReal.ofReal (r p)).toReal • F p) = (fun p => r p * F p) := by
      funext p
      rw [ENNReal.toReal_ofReal (hpos p).le,smul_eq_mul]
    rw [he]
  have mem_scale (F : M → ℝ) : Integrable F μh ↔ Integrable (fun p => r p * F p) μ0 := by
    rw [hvol,integrable_withDensity_iff_integrable_smul' (μ := μ0)
      (f := fun p => ENNReal.ofReal (r p)) (ENNReal.measurable_ofReal.comp hm)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    have he : (fun p => (ENNReal.ofReal (r p)).toReal • F p) = (fun p => r p * F p) := by
      funext p
      rw [ENNReal.toReal_ofReal (hpos p).le,smul_eq_mul]
    rw [he]
  have H0 (f : M → ℝ) (hf : ContMDiff P IR ∞ f) :
      Integrable (fun p => f p * d0 p) μ0 ∧
      Integrable (fun p => r p * dF f p (X.field p)) μ0 ∧
      (∫ p,f p * d0 p ∂μ0) = -(∫ p,r p * dF f p (X.field p) ∂μ0) := by
    letI := g0
    have H := LocalMaximalitySourceIBP.smooth_ibp Γ0 h0 pr0 e0 ep0 sm0 hg0 f hf Xr
    have he : (fun p => @inner ℝ (TangentSpace P p) _ (ThinPartSourceSmooth.gradient Γ0 h0 e0 f p)
        (Xr.field p)) = (fun p => r p * dF f p (X.field p)) := by
      funext p
      rw [ThinPartSourceSmooth.gradient_pair Γ0 h0 pr0 e0 ep0 sm0 hg0 f hf]
      change (NormedSpace.fromTangentSpace (f p)) (mfderiv P IR f p (r p • X.field p)) = _
      simp only [map_smul]
      simp only [smul_eq_mul,dF]
    rw [he] at H
    dsimp only [d0]
    exact ⟨H.1,H.2.1,H.2.2⟩
  have HH (f : M → ℝ) (hf : ContMDiff P IR ∞ f) :
      Integrable (fun p => f p * dh p) μh ∧
      Integrable (fun p => dF f p (X.field p)) μh ∧
      (∫ p,f p * dh p ∂μh) = -(∫ p,dF f p (X.field p) ∂μh) := by
    letI := gh
    have H := LocalMaximalitySourceIBP.smooth_ibp Γh hh prh eh eph smh hgh f hf X
    have he : (fun p => @inner ℝ (TangentSpace P p) _ (ThinPartSourceSmooth.gradient Γh hh eh f p)
        (X.field p)) = (fun p => dF f p (X.field p)) := by
      funext p
      exact ThinPartSourceSmooth.gradient_pair Γh hh prh eh eph smh hgh f hf p (X.field p)
    rw [he] at H
    dsimp only [dh]
    exact ⟨H.1,H.2.1,H.2.2⟩
  have h0i : Integrable d0 μ0 := by simpa only [one_mul] using (H0 (fun _ => 1) contMDiff_const).1
  have hhi : Integrable dh μh := by simpa only [one_mul] using (HH (fun _ => 1) contMDiff_const).1
  have hD : Integrable (fun p => r p * dh p - d0 p) μ0 := ((mem_scale dh).mp hhi).sub h0i
  have hz : ∀ f : M → ℝ,ContMDiff P IR ∞ f → (∫ p,f p * (r p * dh p-d0 p) ∂μ0)=0 := by
    intro f hf
    have h0f := H0 f hf
    have hhf := HH f hf
    have hif : Integrable (fun p => f p * (r p * dh p)) μ0 := by
      have H := (mem_scale (fun p => f p * dh p)).mp hhf.1
      convert H using 1 <;> funext p <;> ring
    have he : (∫ p,f p * (r p * dh p) ∂μ0) = (∫ p,f p * d0 p ∂μ0) := by
      have H := hhf.2.2
      rw [int_scale,int_scale] at H
      convert H.trans h0f.2.2.symm using 1 <;> congr 1 <;> funext p <;> ring
    simp_rw [mul_sub]
    rw [integral_sub hif h0f.1,he,sub_self]
  letI := g0
  have hd := LocalMaximalitySourceTestSeparation.smooth_annihilator Γ0 h0 pr0 e0 ep0 sm0 hg0 _ hD hz
  filter_upwards [hd] with p hp
  exact sub_eq_zero.mp hp
end Bolza.LocalMaximalitySourceDivergenceDensity
