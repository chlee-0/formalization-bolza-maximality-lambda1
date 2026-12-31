/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.LipschitzNativeH1.NativeEnergy
public import Bolza.LipschitzNativeH1.NativeWeakIdentity
public import Bolza.ThinPartMetricWeakForm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.LipschitzNativeH1.Admission

open Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle NNReal InnerProductSpace
open PaperSkeleton.Model
open LipschitzNativeH1.Projection
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

local notation "P" => 𝓘(ℝ, Plane)

abbrev sourceVolume (X : Surface) :=
  ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient

abbrev SourceH1 (X : Surface) :=
  ThinPartSourceH1.ScalarH1 X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint)

abbrev sourceValue (X : Surface) (u : SourceH1 X) : Lp ℝ 2 (sourceVolume X) :=
  ThinPartSourceH1.value X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint) u

abbrev sourceDirichlet (X : Surface) (u v : SourceH1 X) : ℝ :=
  ThinPartSourceOperator.dirichlet X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback (ThinPartAmbientL2.canonicalCover X.group X.disjoint) u v

/-- The derivative descended from the Fermi chart and transported to the supplied surface. -/
def gradient {X : Surface} (F : X.carrier → ℝ) : X.carrier → Plane :=
  ThinPartSourceTests.pushforward X.group X.disjoint X.quotient (nativeGradient F)

abbrev gradientNorm {X : Surface} (F : X.carrier → ℝ) (y : X.carrier) : ℝ :=
  @norm (TangentSpace P y) _ (gradient F y)

/-- The intrinsic atlas measure equals the native volume transported to the surface. -/
theorem volume_eq (X : Surface) : PaperSkeleton.Model.volume X = sourceVolume X :=
  ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback

variable {X : Surface}
local notation "Γ" => X.group
local notation "h" => X.disjoint
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "e" => X.quotient
local notation "pr" => X.projection
local notation "ep" => X.projection_eq
local notation "sm" => X.localDiffeo
local notation "hg" => X.pullback
local notation "μ" => sourceVolume X
local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h

private theorem scalar_memLp (F : X.carrier → ℝ) {K : ℝ≥0}
    (hF : letI := intrinsicPseudoMetric X; LipschitzWith K F) : MemLp F 2 μ := by
  letI : CompactSpace (Ambient Γ) := X.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  letI : IsFiniteMeasure μ := by
    change IsFiniteMeasure (ThinPartSourceVolume.metricVolume Γ h e)
    rw [← (ThinPartSourceVolume.measurePreserving Γ h pr e ep sm hg).map_eq]
    exact Measure.isFiniteMeasure_map ν e
  have hc : Continuous F := by
    letI := intrinsicPseudoMetric X
    exact hF.continuous
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable B
    (Eventually.of_forall fun y => hB y (Set.mem_univ y))

private theorem native_energy_integrable (F : X.carrier → ℝ) {K : ℝ≥0} (hK : 0 < K)
    (hF : letI := intrinsicPseudoMetric X; LipschitzWith K F) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @norm (TangentSpace P q) _ (nativeGradient F q) ^ 2) ν := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hm := NativeEnergy.gradient_memLp F hK hF
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm

private theorem source_weak_gradient (F : X.carrier → ℝ) {K : ℝ≥0} (hK : 0 < K)
    (hF : letI := intrinsicPseudoMetric X; LipschitzWith K F)
    (u : Lp ℝ 2 μ) (hu : u =ᵐ[μ] F) :
    letI := regularMetric X
    ThinPartMetricWeakForm.IsWeakGradient Γ h e u (gradient F) := by
  letI := regularMetric X
  let L := ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
  let G := nativeGradient F
  have hG := ThinBalancedCut.GradientDescent.gradient_measurable Γ h ha (F ∘ e)
  have hE := native_energy_integrable F hK hF
  have hu' : L u =ᵐ[ν] F ∘ e := by
    have hp := ThinPartSourceVolume.measurePreserving Γ h pr e ep sm hg
    filter_upwards [ThinPartSourceVolume.scalarPull_ae Γ h pr e ep sm hg u,
      hp.quasiMeasurePreserving.ae hu] with q hq hq'
    exact hq.trans hq'
  have hw := NativeWeakIdentity.weak_identity F hF (L u) hu' hE
  have hpush := ThinPartSourceH1.weak_push Γ h pr e ep sm hg (L u) G hw
  change ThinPartSourceH1.WeakIdentity Γ h pr e (L.symm (L u)) (gradient F) at hpush
  rw [LinearIsometryEquiv.symm_apply_apply] at hpush
  apply (ThinPartMetricWeakForm.weakGradient_iff Γ h e pr ep sm hg u (gradient F)).mpr
  exact ⟨ThinPartSourceTests.pushforward_measurable Γ h pr e ep sm G hG,
    (ThinPartSourceTests.pushforward_energy Γ h pr e ep sm hg G hE).1, hpush⟩

private theorem source_norm_bounds (F : X.carrier → ℝ) {K : ℝ≥0} (hK : 0 < K)
    (hF : letI := intrinsicPseudoMetric X; LipschitzWith K F) :
    (∀ᵐ y ∂μ, gradientNorm F y ^ 2 ≤ (K : ℝ) ^ 2) ∧ MemLp (gradientNorm F) 2 μ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let g : Ambient Γ → ℝ := fun q => @norm (TangentSpace P q) _ (nativeGradient F q)
  have hn : gradientNorm F = g ∘ X.quotient.symm := by
    funext y
    exact ThinPartSourceTests.pushforward_norm Γ h pr e ep sm hg (nativeGradient F) y
  have hp := ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg
  rw [hn]
  exact ⟨hp.quasiMeasurePreserving.ae (NativeEnergy.energy_ae F hK hF),
    (NativeEnergy.gradient_memLp F hK hF).comp_measurePreserving hp⟩

/-- Every globally Lipschitz scalar on a compact hyperbolic surface belongs to
the full metric H¹ domain. Its original Dirichlet energy is the integral of
the squared norm of the descended Fermi derivative. -/
theorem lipschitz_native_h1 (X : Surface) (F : X.carrier → ℝ) (K : ℝ≥0) (hK : 0 < K)
    (hF : letI := intrinsicPseudoMetric X; LipschitzWith K F) :
    ∃ u : SourceH1 X,
      (sourceValue X u =ᵐ[sourceVolume X] F) ∧
      (letI := regularMetric X
       ThinPartMetricWeakForm.IsWeakGradient X.group X.disjoint X.quotient
         (sourceValue X u) (gradient F)) ∧
      (∀ᵐ y ∂sourceVolume X, gradientNorm F y ^ 2 ≤ (K : ℝ) ^ 2) ∧
      MemLp (gradientNorm F) 2 (sourceVolume X) ∧
      sourceDirichlet X u u = ∫ y, gradientNorm F y ^ 2 ∂sourceVolume X := by
  letI := regularMetric X
  have hm := scalar_memLp F hF
  let v := hm.toLp F
  have hv := source_weak_gradient F hK hF v hm.coeFn_toLp
  let C := ThinPartAmbientL2.canonicalCover X.group X.disjoint
  let u : SourceH1 X :=
    ⟨v, (ThinPartMetricWeakForm.domain_iff X.group X.disjoint X.quotient X.projection
      X.projection_eq X.localDiffeo X.pullback C v).mpr ⟨gradient F, hv⟩⟩
  obtain ⟨hbound, hLp⟩ := source_norm_bounds F hK hF
  refine ⟨u, hm.coeFn_toLp, hv, hbound, hLp, ?_⟩
  have hp := ThinPartMetricWeakForm.pairing_eq X.group X.disjoint X.quotient X.projection
    X.projection_eq X.localDiffeo X.pullback C u u (gradient F) (gradient F) hv hv
  simpa only [real_inner_self_eq_norm_sq] using hp.symm

end Bolza.LipschitzNativeH1.Admission
