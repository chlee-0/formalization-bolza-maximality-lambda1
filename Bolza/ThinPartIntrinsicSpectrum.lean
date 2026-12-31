/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceAtlasVolume

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartIntrinsicSpectrum
open Topology Bundle MeasureTheory
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]

/-- Intrinsic metric weak gradients for an independently specified measure, with all actual compact C1 tests. -/
def IsWeakGradient (ν : Measure M) (u : Lp ℝ 2 ν) (V : M → Plane) : Prop :=
  (@Measurable M (TangentBundle P M) inferInstance (borel _)
    (fun y => (⟨y,V y⟩ : TangentBundle P M))) ∧
  Integrable (fun y => @norm (TangentSpace P y) _ (V y)^2) ν ∧
  ∀ X : ThinPartSourceTests.TestField M,
    Integrable (fun y => u y * ThinPartMetricDivergence.divergence X.field y) ν ∧
    Integrable (fun y => @inner ℝ (TangentSpace P y) _ (V y) (X.field y)) ν ∧
    (∫ y, u y * ThinPartMetricDivergence.divergence X.field y ∂ν) =
      -(∫ y, @inner ℝ (TangentSpace P y) _ (V y) (X.field y) ∂ν)

/-- The whole intrinsic form graph for this measure: all H1 values and all actual gradient representatives. -/
def Represents (ν : Measure M) (x f : Lp ℝ 2 ν) : Prop := ∃ V, IsWeakGradient ν x V ∧
  ∀ (v : Lp ℝ 2 ν) (W : M → Plane), IsWeakGradient ν v W →
    (∫ y, @inner ℝ (TangentSpace P y) _ (V y) (W y) ∂ν) = inner ℝ f v

def positiveEigenvalues (ν : Measure M) : Set ℝ := {lambda | 0 < lambda ∧ ∃ x : Lp ℝ 2 ν,
  x ≠ 0 ∧ Represents ν x (lambda • x)}

/-- The first positive metric Laplace value, defined using only the installed metric's
maximal-atlas Gram volume and its full connection-trace weak form. No covering data occurs here. -/
def lambda1 : ℝ := sInf (positiveEigenvalues (ThinPartSourceAtlasVolume.atlasVolume (M := M)))

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
    (ep : ∀ z, e (ambientProjection Γ z) = pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) P pr z v) (mfderiv 𝓘(ℝ,ℂ) P pr z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
include h ep sm hg

/-- After the derived volume equality, every full intrinsic positive eigenvalue is exactly a source eigenvalue. -/
theorem positiveEigenvalues_eq : positiveEigenvalues (ThinPartSourceAtlasVolume.atlasVolume (M := M)) =
    ThinPartMetricFirstValue.positiveEigenvalues Γ h e := by
  rw [ThinPartSourceAtlasVolume.atlasVolume_eq Γ h pr e ep sm hg]
  rfl

/-- Measure and full-form compatibility identify the independent intrinsic lambda1 once. -/
theorem lambda1_eq : lambda1 (M := M) = ThinPartMetricFirstValue.firstPositiveValue Γ h e := by
  unfold lambda1 ThinPartMetricFirstValue.firstPositiveValue
  rw [positiveEigenvalues_eq Γ h pr e ep sm hg]

variable [CompactSpace M]

/-- Actual compact supplied-cover geometry proves this independent spectral infimum positive and attained. -/
theorem lambda1_attained : lambda1 (M := M) ∈ positiveEigenvalues (ThinPartSourceAtlasVolume.atlasVolume (M := M)) := by
  unfold lambda1
  rw [positiveEigenvalues_eq Γ h pr e ep sm hg]
  exact ThinPartMetricFirstValue.firstPositiveValue_attained Γ h e pr ep sm hg

/-- The independently defined metric lambda1 is the canonical sharp value on the entire source H1 domain. -/
theorem lambda1_eq_firstValue (A : ThinPartAmbientL2.Cover Γ h) :
    lambda1 (M := M) = ThinPartSourceThin.firstValue Γ h e A :=
  (lambda1_eq Γ h pr e ep sm hg).trans (ThinPartMetricFirstValue.firstPositiveValue_eq Γ h e pr ep sm hg A)

/-- Thin exclusion for the independent installed-metric/atlas lambda1, without a supplied volume,
area, operator correctness or sharp spectral value hypothesis. -/
theorem lambda1_thin [IsRiemannianManifold P M]
    (rep : ∀ g : Γ,∃ a : SL(2,ℝ),ThinPartUniformizingAction.nativeSL2 a=(g : ℍ ≃ᵢ ℍ))
    (hsys : ThinPartSourceThin.rectifiableSystole M ≤ ENNReal.ofReal (31/20)) :
    lambda1 (M := M) < 3823719/1000000 := by
  rw [lambda1_eq Γ h pr e ep sm hg]
  exact ThinPartMetricFirstValue.firstPositiveValue_thin Γ h e pr ep sm hg rep hsys
end Bolza.ThinPartIntrinsicSpectrum

namespace Bolza.ThinPartIntrinsicSpectrum
open Topology Bundle MeasureTheory
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal MatrixGroups
open ThinPartFermi
local notation "P" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
    [CompactSpace M] [IsRiemannianManifold P M]

/-- A supplied analytic-isometric oriented H-cover gives the intrinsic metric lambda1 thin bound.
Original metric regularity, native data, chart-volume compatibility and area are derived. -/
theorem supplied_oriented_lambda1_thin (pr : ℍ → M) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (v u : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) P pr z v) (mfderiv 𝓘(ℝ,ℂ) P pr z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
    (cov : IsCoveringMap pr) (surj : Function.Surjective pr)
    (Ω : ∀ x : M,TangentSpace P x →ₗ[ℝ] TangentSpace P x →ₗ[ℝ] ℝ)
    (hc : Continuous (ThinPartSourceOrientation.formEvaluation Ω))
    (halt : ∀ x v,Ω x v v=0) (hn : ∀ x,Ω x≠0)
    (hsys : ThinPartSourceThin.rectifiableSystole M≤ENNReal.ofReal (31/20)) :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg surj
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    lambda1 (M := M)<3823719/1000000 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg surj
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact lambda1_thin (ThinPartAnalyticDeck.nativeGroup pr sm hg)
    (ThinPartAnalyticDeck.native_localDisjoint pr sm hg cov surj) pr
    (ThinPartAnalyticDeck.sourceHomeomorph pr sm hg cov surj)
    (ThinPartAnalyticDeck.sourceHomeomorph_projection pr sm hg cov surj) sm hg
    (ThinPartNativeClassification.source_elementwise_SL2 pr sm hg Ω hc halt hn) hsys
end Bolza.ThinPartIntrinsicSpectrum
