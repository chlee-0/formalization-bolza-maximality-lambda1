/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.ThinPartSourceVolume
public import Bolza.ThinPartAmbientLocalTests
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceTestSeparation
open Topology Set MeasureTheory Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M]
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

include ep sm hg in
/-- Smooth test separation on the actual source uses the existing manifold fundamental lemma. -/
theorem smooth_annihilator (D : M → ℝ) (hD : Integrable D μ)
    (hz : ∀ f : M → ℝ,ContMDiff P IR ∞ f → (∫ p,f p * D p ∂μ)=0) :
    ∀ᵐ p ∂μ,D p=0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  letI := ThinPartAmbientLocalTests.ambient_sigmaCompact Γ h
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  have hp := ThinPartSourceVolume.measurePreserving Γ h pr e ep sm hg
  have hi : Integrable (D ∘ e) ν := (hp.integrable_comp hD.aestronglyMeasurable).mpr hD
  have hn : ∀ᵐ q ∂ν,D (e q)=0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero P hi.locallyIntegrable
    intro g hs hc
    let f := g ∘ e.symm
    have hf : ContMDiff P IR ∞ f :=
      hs.comp ((ThinPartSmoothSource.inverse_analytic Γ h pr e ep sm).of_le (by simp))
    have he := hz f hf
    have hm : AEStronglyMeasurable (fun p => f p * D p) μ :=
      hf.continuous.aestronglyMeasurable.mul hD.aestronglyMeasurable
    have heq := ThinPartSourceVolume.forward_integral Γ h pr e ep sm hg (fun p => f p * D p) hm
    simpa only [f,Function.comp_apply,e.symm_apply_apply,smul_eq_mul] using heq.trans he
  have hb := (ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hn
  simpa only [e.apply_symm_apply] using hb
end Bolza.LocalMaximalitySourceTestSeparation
