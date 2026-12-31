/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LipschitzNativeH1.Projection
public import Bolza.LipschitzNativeH1.ChartEnergy
public import Bolza.ThinBalancedCut.ChartTestAssembly

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.LipschitzNativeH1.NativeEnergy

open Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle NNReal InnerProductSpace
open PaperSkeleton.Model
open LipschitzNativeH1.Projection
open ThinBalancedCut.GradientDescent ThinBalancedCut.ChartTestAssembly
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientDivergence

variable {X : Surface}
local notation "P" => 𝓘(ℝ, Plane)
local notation "Γ" => X.group
local notation "h" => X.disjoint
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "A" => Ambient Γ
local notation "μ" => ThinPartAmbientVolume.metricVolume Γ h

private theorem norm_measurable (F : X.carrier → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Measurable (fun q => @norm (TangentSpace P q) _ (nativeGradient F q)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let C := ThinPartAmbientL2.canonicalCover Γ h
  have hm := C.components_measurable ha (nativeGradient F)
    (gradient_measurable Γ h ha (F ∘ X.quotient))
  have he (q : A) := C.norm_sq ha (nativeGradient F) q
  have hsq : Measurable (fun q => @norm (TangentSpace P q) _ (nativeGradient F q) ^ 2) := by
    simp_rw [he]
    exact (hm.fst.pow_const 2).add (hm.snd.pow_const 2)
  have hroot : (fun q => Real.sqrt (@norm (TangentSpace P q) _ (nativeGradient F q) ^ 2)) =
      fun q => @norm (TangentSpace P q) _ (nativeGradient F q) := by
    funext q
    exact Real.sqrt_sq (norm_nonneg _)
  rw [← hroot]
  exact Real.continuous_sqrt.measurable.comp hsq

/-- The Fermi estimate descends to the native metric volume. -/
theorem energy_ae (F : X.carrier → ℝ) {K : ℝ≥0} (hK : 0 < K)
    (hF : letI := intrinsicPseudoMetric X; LipschitzWith K F) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ᵐ q ∂μ, @norm (TangentSpace P q) _ (nativeGradient F q) ^ 2 ≤ (K : ℝ) ^ 2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  apply ae_of_projection Γ h ha
  · exact measurableSet_le ((norm_measurable F).pow_const 2) measurable_const
  filter_upwards [ChartEnergy.chart_energy_ae (pullback_lipschitz hF) hK] with p hp
  rw [← real_inner_self_eq_norm_sq (F := TangentSpace P (projection Γ p)),
    ThinPartAmbientMetric.installed_inner]
  simpa only [nativeGradient, gradient_projection Γ h ha, projection_metric Γ h ha,
    fermi_pullback F] using hp

/-- The native tangent field has square-integrable metric norm. -/
theorem gradient_memLp (F : X.carrier → ℝ) {K : ℝ≥0} (hK : 0 < K)
    (hF : letI := intrinsicPseudoMetric X; LipschitzWith K F) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    MemLp (fun q => @norm (TangentSpace P q) _ (nativeGradient F q)) 2 μ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : A => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : CompactSpace A := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  refine MemLp.of_bound (norm_measurable F).aestronglyMeasurable (K : ℝ) ?_
  filter_upwards [energy_ae F hK hF] with q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (NNReal.coe_nonneg K)).mp hq

end Bolza.LipschitzNativeH1.NativeEnergy
