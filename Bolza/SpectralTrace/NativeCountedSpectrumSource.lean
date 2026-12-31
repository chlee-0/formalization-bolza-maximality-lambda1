/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeCountedSpectrum
public import Bolza.ThinPartSourceOperator
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeCountedSpectrumSource

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

local notation "P" => 𝓘(ℝ, Plane)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
  [CompactSpace M]
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
  (pr : ℍ → M) (e : Ambient Γ ≃ₜ M) (ep : ∀ z, e (ambientProjection Γ z) = pr z)
  (sm : IsLocalDiffeomorph Iℂ P ω pr)
  (hg : ∀ (z : ℍ) (u v : TangentSpace Iℂ z),
    inner ℝ (mfderiv Iℂ P pr z u) (mfderiv Iℂ P pr z v) =
      upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))
  (A : ThinPartAmbientL2.Cover Γ h)

local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
local notation "Ltwo" => Lp ℝ 2 (ThinPartSourceVolume.metricVolume Γ h e)
local notation "Hone" => ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
local notation "E" => ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A
local notation "U" => ThinPartSourceVolume.scalarL2Equiv Γ h pr e ep sm hg
local notation "J" => ThinPartSourceH1.value Γ h pr e ep sm hg A
local notation "D" => ThinPartSourceOperator.dirichlet Γ h pr e ep sm hg A
local notation "R" => ThinPartSourceOperator.resolvent Γ h pr e ep sm hg A
local notation "Eig" => ThinPartSourceOperator.eigenspace Γ h pr e ep sm hg A

/-- The same counted sequence on the original metric and volume. Pullback intertwines the
actual source resolvent and all H¹ tests. Its eigenspace isometry preserves every multiplicity. -/
theorem exists_source_counted_weak_spectrum :
    letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
    letI := ThinPartUniformizingAction.finite_volume Γ h ha
    ∃ (b : HilbertBasis ℕ ℝ Ltwo) (lambda : ℕ → ℝ) (u : ℕ → Hone),
      Monotone lambda ∧ Tendsto lambda atTop atTop ∧
      lambda 0 = 0 ∧ U (b 0) ∈ Submodule.span ℝ {ThinPartAmbientCentering.constantValue (h := h) 1} ∧
      (∀ n, 0 < lambda (n + 1)) ∧ (∀ n, R (b n) = (lambda n + 1)⁻¹ • b n) ∧
      (∀ n, J (u n) = b n) ∧
      (∀ n (v : Hone), D (u n) v = inner ℝ (lambda n • b n) (J v)) ∧
      ∀ ν : ℝ, Module.finrank ℝ (Eig ν) = {n | lambda n = ν}.ncard := by
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume Γ h ha
  obtain ⟨b, lambda, u, hm, ht, hzero, hconst, hpos, hR, hu, hw, hc⟩ :=
    NativeCountedSpectrum.exists_counted_weak_spectrum A ha
  let b' := b.mapₗᵢ (U).symm
  let u' (n : ℕ) := (E).symm (u n)
  have hb (n : ℕ) : U (b' n) = b n := by
    change U ((b.mapₗᵢ (U).symm) n) = b n
    rw [HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
  have he (n : ℕ) : E (u' n) = u n := (E).apply_symm_apply _
  refine ⟨b', lambda, u', hm, ht, hzero, (hb 0).symm ▸ hconst, hpos, ?_, ?_, ?_, ?_⟩
  · intro n
    apply (U).injective
    rw [ThinPartSourceOperator.resolvent_intertwine Γ h pr e ep sm hg A, map_smul, hb]
    exact hR n
  · intro n
    apply (U).injective
    rw [← ThinPartSourceOperator.value_pull Γ h pr e ep sm hg A, he, hb]
    exact hu n
  · intro n
    apply (ThinPartSourceOperator.weak_pull_iff Γ h pr e ep sm hg A (u' n) (lambda n • b' n)).mpr
    intro w
    rw [he, map_smul, hb]
    exact hw n w
  · intro ν
    rw [ThinPartSourceOperator.multiplicity_eq Γ h pr e ep sm hg A ν]
    exact hc ν

end Bolza.SpectralTrace.NativeCountedSpectrumSource
