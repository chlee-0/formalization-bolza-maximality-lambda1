/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartSourceSmooth
public import Bolza.ThinPartSourceH1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceIBP
open Topology Set MeasureTheory Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun p : M => TangentSpace P p)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M)
  (e : Ambient Γ ≃ₜ M) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
  (sm : IsLocalDiffeomorph C P ω pr)
  (hg : ∀ (z : ℍ) (v w : TangentSpace C z),
    inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w) =
    upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h

/-- Actual source smooth integration by parts includes both compact-test integrability terms. -/
theorem smooth_weak (f : M → ℝ) (hf : ContMDiff P IR ∞ f) :
    ThinPartSourceH1.WeakIdentity Γ h pr e
      (ThinPartSourceSmooth.value Γ h pr e ep sm hg f hf)
      (ThinPartSourceSmooth.gradient Γ h e f) := by
  apply ThinPartSourceH1.weak_push Γ h pr e ep sm hg
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let g := f ∘ e
  have hs := ThinPartSourceSmooth.pull_smooth Γ h pr e ep sm f hf
  have hc := ThinPartSourceSmooth.pull_compact Γ h e f
  intro X
  refine ⟨(Lp.memLp _).integrable_mul (ThinPartAmbientWeakTests.divergence_memLp Γ h ha X),
    ThinPartAmbientSmoothScalar.smoothGradient_pairing_integrable Γ h ha g hs hc X,?_⟩
  rw [← ThinPartAmbientSmoothScalar.smooth_weak Γ h ha g hs hc X]
  apply integral_congr_ae
  filter_upwards [(ThinPartAmbientWeakTests.compact_memLp Γ h ha g hs.continuous hc).coeFn_toLp] with q hq
  rw [show ThinPartAmbientSmoothScalar.smoothValue Γ h ha g hs hc q = g q from hq]

include ep sm hg in
/-- Literal smooth scalar Stokes on the original source, with no assumed IBP correctness law. -/
theorem smooth_ibp (f : M → ℝ) (hf : ContMDiff P IR ∞ f) (X : ThinPartSourceTests.TestField M) :
    Integrable (fun p => f p * ThinPartSourceTests.divergence Γ pr e X.field p) μ ∧
    Integrable (fun p => @inner ℝ (TangentSpace P p) _ (ThinPartSourceSmooth.gradient Γ h e f p) (X.field p)) μ ∧
    (∫ p,f p * ThinPartSourceTests.divergence Γ pr e X.field p ∂μ) =
      -(∫ p,@inner ℝ (TangentSpace P p) _ (ThinPartSourceSmooth.gradient Γ h e f p) (X.field p) ∂μ) := by
  have hw := smooth_weak Γ h pr e ep sm hg f hf X
  have he : (fun p => ThinPartSourceSmooth.value Γ h pr e ep sm hg f hf p *
      ThinPartSourceTests.divergence Γ pr e X.field p) =ᵐ[μ]
      (fun p => f p * ThinPartSourceTests.divergence Γ pr e X.field p) := by
    filter_upwards [ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg f hf] with p hp
    rw [hp]
  exact ⟨hw.1.congr he,hw.2.1,(integral_congr_ae he).symm.trans hw.2.2⟩
end Bolza.LocalMaximalitySourceIBP
