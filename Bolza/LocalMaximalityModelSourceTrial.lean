/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityModelMetric

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityModelSourceTrial
open Topology Set MeasureTheory Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [gC : RiemannianBundle (fun p : M => TangentSpace C p)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M)
  (e : Ambient Γ ≃ₜ M) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
  (sm : letI := ThinPartRealModel.chartedSpace M
    IsLocalDiffeomorph C P ω pr)
  (hg : letI := ThinPartRealModel.chartedSpace M
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    ∀ (z : ℍ) (v w : TangentSpace C z),
      inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (A : ThinPartAmbientL2.Cover Γ h)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
variable (f : M → ℝ) (hf : ContMDiff C IR ∞ f)

/-- Admission uses the existing genuine strong source operator domain. -/
def element :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A).domain := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  exact ThinPartSourceSmooth.element Γ h pr e ep sm hg A f (ThinPartRealModel.scalar_smooth f hf)

theorem element_ae :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    ∀ᵐ p ∂μ,(element Γ h pr e ep sm hg A f hf : Lp ℝ 2 μ) p = f p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  exact ThinPartSourceSmooth.value_ae Γ h pr e ep sm hg f (ThinPartRealModel.scalar_smooth f hf)

include h pr ep sm hg

/-- The independently defined native Gram volume is the actual source operator measure. -/
theorem native_volume :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    ThinPartSourceAtlasVolume.atlasVolume (M := M) = μ := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  exact ThinPartSourceAtlasVolume.atlasVolume_eq Γ h pr e ep sm hg

theorem finite_volume :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    IsFiniteMeasure μ := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  rw [← ThinPartSourceVolume.map_metricVolume Γ h pr e ep sm hg]
  infer_instance

include hf

theorem mass_integrable :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    Integrable (fun p => (f p)^2) (ThinPartSourceAtlasVolume.atlasVolume (M := M)) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := finite_volume Γ h pr e ep sm hg
  rw [native_volume Γ h pr e ep sm hg]
  exact (hf.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem moment_integrable :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    Integrable f (ThinPartSourceAtlasVolume.atlasVolume (M := M)) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := finite_volume Γ h pr e ep sm hg
  rw [native_volume Γ h pr e ep sm hg]
  exact hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mass_formula :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    ‖(element Γ h pr e ep sm hg A f hf : Lp ℝ 2 μ)‖^2 =
      ∫ p,(f p)^2 ∂ThinPartSourceAtlasVolume.atlasVolume (M := M) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  rw [native_volume Γ h pr e ep sm hg]
  exact ThinPartSourceSmooth.mass_formula Γ h pr e ep sm hg A f (ThinPartRealModel.scalar_smooth f hf)

theorem moment_formula :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    (∫ p,(element Γ h pr e ep sm hg A f hf : Lp ℝ 2 μ) p ∂μ) =
      ∫ p,f p ∂ThinPartSourceAtlasVolume.atlasVolume (M := M) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  rw [native_volume Γ h pr e ep sm hg]
  exact integral_congr_ae (element_ae Γ h pr e ep sm hg A f hf)

include hf

/-- The supplied complex gradient transports to the literal source gradient. -/
theorem gradient_eq (X : ∀ p : M,TangentSpace C p)
    (hX : ∀ p v,gC.g.inner p (X p) v = mfderiv C IR f p v) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    ThinPartSourceSmooth.gradient Γ h e f = fun p => (LocalMaximalityModelMetric.tangentEquiv p).symm (X p) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  symm
  apply ThinPartSourceSmooth.gradient_unique Γ h pr e ep sm hg f (ThinPartRealModel.scalar_smooth f hf)
  intro p v
  exact LocalMaximalityModelMetric.gradient_pair f (hf.mdifferentiable (by simp)) p (X p) (hX p) v

theorem energy_formula (X : ∀ p : M,TangentSpace C p)
    (hX : ∀ p v,gC.g.inner p (X p) v = mfderiv C IR f p v) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    inner ℝ ((ThinPartSourceOperator.laplace Γ h pr e ep sm hg A)
      (element Γ h pr e ep sm hg A f hf))
      (element Γ h pr e ep sm hg A f hf : Lp ℝ 2 μ) =
      ∫ p,gC.g.inner p (X p) (X p) ∂ThinPartSourceAtlasVolume.atlasVolume (M := M) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  rw [show element Γ h pr e ep sm hg A f hf = ThinPartSourceSmooth.element Γ h pr e ep sm hg A f (ThinPartRealModel.scalar_smooth f hf) from rfl,
    ThinPartSourceSmooth.energy_formula,gradient_eq Γ h pr e ep sm hg f hf X hX,
    native_volume Γ h pr e ep sm hg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    dsimp only
    rw [← real_inner_self_eq_norm_sq,LocalMaximalityModelMetric.gradient_energy])
theorem energy_integrable (X : ∀ p : M,TangentSpace C p)
    (hX : ∀ p v,gC.g.inner p (X p) v = mfderiv C IR f p v) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    Integrable (fun p => gC.g.inner p (X p) (X p))
      (ThinPartSourceAtlasVolume.atlasVolume (M := M)) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  have hi := (ThinPartSourceTests.pushforward_energy Γ h pr e ep sm hg
    (ThinPartAmbientSmoothScalar.smoothGradient Γ h (f ∘ e))
    (ThinPartAmbientSmoothScalar.smoothGradient_energy Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
      (f ∘ e) (ThinPartSourceSmooth.pull_smooth Γ h pr e ep sm f (ThinPartRealModel.scalar_smooth f hf))
      (ThinPartSourceSmooth.pull_compact Γ h e f))).1
  change Integrable (fun p => @norm (TangentSpace P p) _ (ThinPartSourceSmooth.gradient Γ h e f p)^2) μ at hi
  rw [gradient_eq Γ h pr e ep sm hg f hf X hX] at hi
  rw [native_volume Γ h pr e ep sm hg]
  exact hi.congr (Filter.Eventually.of_forall (fun p => by
    dsimp only
    rw [← real_inner_self_eq_norm_sq,LocalMaximalityModelMetric.gradient_energy]))
end Bolza.LocalMaximalityModelSourceTrial
