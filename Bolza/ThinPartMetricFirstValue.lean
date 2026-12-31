/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartMetricWeakForm
public import Bolza.ThinPartNativeAreaThin

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartMetricFirstValue
open Topology Bundle MeasureTheory Set
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y)]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (e : Ambient Γ ≃ₜ M)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e

/-- Positive eigenvalues defined by the full intrinsic connection-trace weak form.
The actual source Gram measure is retained explicitly. -/
def positiveEigenvalues : Set ℝ := {lambda | 0 < lambda ∧ ∃ x : Lp ℝ 2 μ,
  x ≠ 0 ∧ ThinPartMetricWeakForm.Represents Γ h e x (lambda • x)}

/-- Spectral infimum of the independently specified intrinsic weak-form graph. -/
def firstPositiveValue : ℝ := sInf (positiveEigenvalues Γ h e)

variable (pr : ℍ → M) (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
variable (A : ThinPartAmbientL2.Cover Γ h)
include ep sm hg

/-- Every positive intrinsic weak-form eigenvalue and every canonical operator eigenvalue coincide. -/
theorem mem_positiveEigenvalues_iff (lambda : ℝ) :
    lambda ∈ positiveEigenvalues Γ h e ↔ 0 < lambda ∧ ∃ x : Lp ℝ 2 μ,
      x ≠ 0 ∧ x ∈ ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A lambda := by
  unfold positiveEigenvalues
  simp only [mem_setOf_eq]
  refine and_congr_right (fun _ => exists_congr (fun x => and_congr_right (fun _ => ?_)))
  rw [ThinPartSourceOperator.eigenspace_iff Γ h pr e ep sm hg A,
    ThinPartMetricWeakForm.operator_graph_iff Γ h e pr ep sm hg A]

variable [CompactSpace M]

/-- Compactness supplies actual attainment and excludes all smaller positive intrinsic eigenvalues. -/
theorem firstValue_isLeast :
    IsLeast (positiveEigenvalues Γ h e) (ThinPartSourceThin.firstValue Γ h e A) := by
  constructor
  · apply (mem_positiveEigenvalues_iff Γ h e pr ep sm hg A _).mpr
    obtain ⟨x,hx,he,hm⟩ := ThinPartSourceThin.firstValue_attained Γ h pr e ep sm hg A
    exact ⟨ThinPartSourceThin.firstValue_pos Γ h pr e ep sm hg A,x,hx,he⟩
  · intro lambda hl
    obtain ⟨hp,x,hx,he⟩ := (mem_positiveEigenvalues_iff Γ h e pr ep sm hg A lambda).mp hl
    exact ThinPartSourceThin.firstValue_le_eigenvalue Γ h pr e ep sm hg A lambda hp x he hx

/-- The independently defined least-positive spectral value is the existing canonical sharp value. -/
theorem firstPositiveValue_eq :
    firstPositiveValue Γ h e = ThinPartSourceThin.firstValue Γ h e A :=
  (firstValue_isLeast Γ h e pr ep sm hg A).csInf_eq

/-- The connection-trace weak form has a positive, genuinely attained first spectral value. -/
theorem firstPositiveValue_attained : 0 < firstPositiveValue Γ h e ∧
    ∃ x : Lp ℝ 2 μ, x ≠ 0 ∧
      ThinPartMetricWeakForm.Represents Γ h e x (firstPositiveValue Γ h e • x) := by
  let A := ThinPartAmbientL2.canonicalCover Γ h
  rw [firstPositiveValue_eq Γ h e pr ep sm hg A]
  exact (firstValue_isLeast Γ h e pr ep sm hg A).1

/-- Actual oriented supplied-cover data imply the thin bound for the full intrinsic weak-form
first positive eigenvalue, without an area or spectral-principle premise. -/
theorem firstPositiveValue_thin [IsRiemannianManifold P M]
    (rep : ∀ g : Γ, ∃ a : SL(2,ℝ), ThinPartUniformizingAction.nativeSL2 a = (g : ℍ ≃ᵢ ℍ))
    (hsys : ThinPartSourceThin.rectifiableSystole M ≤ ENNReal.ofReal (31/20)) :
    firstPositiveValue Γ h e < 3823719/1000000 := by
  let A := ThinPartAmbientL2.canonicalCover Γ h
  rw [firstPositiveValue_eq Γ h e pr ep sm hg A]
  exact ThinPartNativeAreaThin.original_firstValue_thin Γ h rep pr e ep sm hg A hsys
end Bolza.ThinPartMetricFirstValue

namespace Bolza.ThinPartMetricFirstValue
open Topology Bundle MeasureTheory
open scoped ContDiff Manifold Bundle UpperHalfPlane ENNReal MatrixGroups
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun y : M => TangentSpace P y)]
    [CompactSpace M] [IsRiemannianManifold P M]

/-- The actual supplied cover derives metric regularity before defining its intrinsic weak-form
spectral value. There is no separately assumed C1 metric, area or variational principle. -/
theorem supplied_firstPositiveValue_thin (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
    (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z, e (ambientProjection Γ z) = pr z)
    (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
    (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
        upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
    (rep : ∀ g : Γ, ∃ a : SL(2,ℝ), ThinPartUniformizingAction.nativeSL2 a = (g : ℍ ≃ᵢ ℍ))
    (hsys : ThinPartSourceThin.rectifiableSystole M ≤ ENNReal.ofReal (31/20)) :
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
      (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    firstPositiveValue Γ h e < 3823719/1000000 := by
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg
    (ThinPartCurvatureIntegral.source_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : M => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact firstPositiveValue_thin Γ h e pr ep sm hg rep hsys
end Bolza.ThinPartMetricFirstValue
