/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.NativeTrialGradient

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.ThinBalancedCut.WeakGradient

open Filter MeasureTheory Bundle
open scoped ContDiff Manifold Bundle UpperHalfPlane InnerProductSpace
open PaperSkeleton.Model PaperSkeleton.Geodesics
open ThinBalancedCut.Distance
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)

variable {X : Surface}
local notation "Γ" => X.group
local notation "h" => X.disjoint
local notation "e" => X.quotient
local notation "pr" => X.projection
local notation "ep" => X.projection_eq
local notation "sm" => X.localDiffeo
local notation "hg" => X.pullback
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
local notation "ν" => PaperSkeleton.Model.volume X
local notation "A" => ThinPartAmbientVolume.metricVolume Γ h

private theorem measure_eq (X : Surface) : PaperSkeleton.Model.volume X =
    ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient :=
  ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback

private def surfaceGradient (c : BalancedCut X) (b : Bool) (W : ℝ) : X.carrier → Plane :=
  ThinPartSourceTests.pushforward Γ h e (NativeTrialGradient.gradient c b W)

private theorem pull_value_ae (c : BalancedCut X) (b : Bool) (W : ℝ) (u : Lp ℝ 2 μ)
    (hu : u =ᵐ[μ] sideTrial c b W) :
    ThinPartSourceVolume.scalarPull Γ h pr e ep sm hg u =ᵐ[A] NativeTrialGradient.value c b W := by
  have hp := ThinPartSourceVolume.measurePreserving Γ h pr e ep sm hg
  filter_upwards [ThinPartSourceVolume.scalarPull_ae Γ h pr e ep sm hg u,
    hp.quasiMeasurePreserving.ae hu] with q hq hq'
  exact hq.trans hq'

private theorem source_test_identity (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W)
    (u : Lp ℝ 2 μ) (hu : u =ᵐ[μ] sideTrial c b W) :
    ThinPartSourceH1.WeakIdentity Γ h pr e u (surfaceGradient c b W) := by
  let L := ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
  have hw := NativeTrialGradient.weak_identity c b W hW (L u) (pull_value_ae c b W u hu)
  have hpush := ThinPartSourceH1.weak_push Γ h pr e ep sm hg (L u)
    (NativeTrialGradient.gradient c b W) hw
  change ThinPartSourceH1.WeakIdentity Γ h pr e (L.symm (L u)) (surfaceGradient c b W) at hpush
  rwa [LinearIsometryEquiv.symm_apply_apply] at hpush

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
private theorem source_weak_gradient (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W)
    (u : Lp ℝ 2 μ) (hu : u =ᵐ[μ] sideTrial c b W) :
    ThinPartSourceH1.IsWeakGradient Γ h pr e u (surfaceGradient c b W) := by
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  let G := NativeTrialGradient.gradient c b W
  have hG := GradientDescent.gradient_measurable Γ h ha (NativeTrialGradient.value c b W)
  have hE := NativeTrialGradient.energy_integrable c b W hW
  exact ⟨ThinPartSourceTests.pushforward_measurable Γ h pr e ep sm G hG,
    (ThinPartSourceTests.pushforward_energy Γ h pr e ep sm hg G hE).1,
    source_test_identity c b W hW u hu⟩

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
private theorem metric_weak_gradient (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W)
    (u : Lp ℝ 2 μ) (hu : u =ᵐ[μ] sideTrial c b W) :
    letI := regularMetric X
    ThinPartIntrinsicSpectrum.IsWeakGradient μ u (surfaceGradient c b W) := by
  letI := regularMetric X
  obtain ⟨hV, hE, htest⟩ := source_weak_gradient c b W hW u hu
  refine ⟨hV, hE, fun Y => ?_⟩
  simpa only [ThinPartMetricDivergence.source_divergence Γ h pr e ep sm hg Y.field Y.regular]
    using htest Y

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
private theorem weak_gradient_at_measure (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W)
    (m : Measure X.carrier) (hm : m = μ) (u : Lp ℝ 2 m)
    (hu : u =ᵐ[m] sideTrial c b W) :
    letI := regularMetric X
    ThinPartIntrinsicSpectrum.IsWeakGradient m u (surfaceGradient c b W) := by
  subst m
  exact metric_weak_gradient c b W hW u hu

private theorem atlas_weak_gradient (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W) :
    letI := regularMetric X
    ThinPartIntrinsicSpectrum.IsWeakGradient ν (sideTrialLp c b W) (surfaceGradient c b W) :=
  weak_gradient_at_measure c b W hW ν (measure_eq X) (sideTrialLp c b W) (sideTrialLp_ae c b W)

private theorem surface_gradient_zero (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W)
    (y : X.carrier) (hy : y ∉ c.side b) : surfaceGradient c b W y = 0 := by
  let G := NativeTrialGradient.gradient c b W
  have hz : G (X.quotient.symm y) = 0 := NativeTrialGradient.gradient_zero c b W hW _
    (by simpa only [X.quotient.apply_symm_apply] using hy)
  change ThinPartSourceTests.pushforward Γ h e G y = 0
  rw [ThinPartSourceTests.pushforward_formula Γ h pr e ep sm G y, hz, map_zero]

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
private theorem surface_energy_ae (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W) :
    ∀ᵐ y ∂ν, @norm (TangentSpace P y) _ (surfaceGradient c b W y) ^ 2 ≤
      ThinBalancedCut.Mass.sideEnergyDensity c b W y := by
  let G := NativeTrialGradient.gradient c b W
  have hinv := ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg
  have hbound := hinv.quasiMeasurePreserving.ae (NativeTrialGradient.energy_ae c b W hW)
  rw [measure_eq X]
  filter_upwards [hbound] with y hy
  change @norm (TangentSpace P y) _ (ThinPartSourceTests.pushforward Γ h e G y) ^ 2 ≤ _
  rw [ThinPartSourceTests.pushforward_norm Γ h pr e ep sm hg G y]
  simpa only [X.quotient.apply_symm_apply] using hy

/-- The zero-extended balanced-cut trial admits an intrinsic weak gradient with the
literal energy density bound and vanishing almost everywhere outside the side. -/
theorem sideTrial_weakGradient_of_pos (c : BalancedCut X) (b : Bool) (W : ℝ) (hW : 0 < W) :
    letI := regularMetric X
    ∃ V : X.carrier → Plane,
      ThinPartIntrinsicSpectrum.IsWeakGradient ν (sideTrialLp c b W) V ∧
      (∀ᵐ y ∂ν, y ∉ c.side b → V y = 0) ∧
      (∀ᵐ y ∂ν, @norm (TangentSpace P y) _ (V y) ^ 2 ≤
        ThinBalancedCut.Mass.sideEnergyDensity c b W y) := by
  letI := regularMetric X
  exact ⟨surfaceGradient c b W, atlas_weak_gradient c b W hW,
    Eventually.of_forall (surface_gradient_zero c b W hW), surface_energy_ae c b W hW⟩

/-- THIN3 at the manuscript's value of the width. -/
theorem sideTrial_weakGradient {S : GenusTwo} (c : BalancedCut S.val) (b : Bool) :
    letI := regularMetric S.val
    ∃ V : S.val.carrier → Plane,
      ThinPartIntrinsicSpectrum.IsWeakGradient (PaperSkeleton.Model.volume S.val)
        (sideTrialLp c b (373 / 500 : ℝ)) V ∧
      (∀ᵐ y ∂PaperSkeleton.Model.volume S.val, y ∉ c.side b → V y = 0) ∧
      (∀ᵐ y ∂PaperSkeleton.Model.volume S.val, @norm (TangentSpace P y) _ (V y) ^ 2 ≤
        ThinBalancedCut.Mass.sideEnergyDensity c b (373 / 500 : ℝ) y) :=
  sideTrial_weakGradient_of_pos c b (373 / 500 : ℝ) (by norm_num)

end Bolza.ThinBalancedCut.WeakGradient
