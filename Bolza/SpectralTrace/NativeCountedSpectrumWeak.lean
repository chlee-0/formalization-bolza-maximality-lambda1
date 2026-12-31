/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientEigenspaces

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.NativeCountedSpectrumWeak

open MeasureTheory
open scoped UpperHalfPlane InnerProductSpace
open ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
open ThinPartAmbientResolvent ThinPartAmbientOperator ThinPartAmbientEigenspaces

variable {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {h : LocalDisjoint Γ}
variable (C : ThinPartAmbientL2.Cover Γ h) (ha : AnalyticAction Γ)

/-- The native eigenspace consists exactly of values of solutions tested against the whole H¹ domain. -/
theorem eigenspace_iff_full_weak (lambda : ℝ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    f ∈ eigenspace C ha lambda ↔
      ∃ u : ScalarH1 C ha, value C ha u = f ∧
        ∀ v : ScalarH1 C ha, dirichlet C ha u v = inner ℝ (lambda • f) (value C ha v) := by
  constructor
  · intro hf
    obtain ⟨u, hu, _, hw⟩ := eigen_h1 C ha lambda f hf
    exact ⟨u, hu, hw⟩
  · rintro ⟨u, hu, hw⟩
    have hd := (weak_iff_operator C ha u (lambda • f)).mp hw
    rw [hu] at hd
    exact (eigenspace_iff C ha lambda f).mpr hd

/-- The unit shift on the full native space keeps the exact L² vector, including the constant mode. -/
theorem resolvent_eigenspace_iff (μ : ℝ) (hμ : μ ≠ 0) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    f ∈ Module.End.eigenspace (resolvent C ha).toLinearMap μ ↔ f ∈ eigenspace C ha (μ⁻¹ - 1) := by
  rw [Module.End.mem_eigenspace_iff, eigenspace_iff]
  change resolvent C ha f = μ • f ↔ _
  constructor
  · intro he
    have hr : resolvent C ha (μ⁻¹ • f) = f := by
      rw [map_smul, he, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    let hf : f ∈ operatorDomain C ha := ⟨μ⁻¹ • f, hr⟩
    have hl : load C ha ⟨f, hf⟩ = μ⁻¹ • f :=
      ThinPartAmbientSmoothScalar.resolvent_injective Γ h ha C
        ((resolvent_load C ha ⟨f, hf⟩).trans hr.symm)
    exact ⟨hf, by rw [laplace_apply, hl, sub_smul, one_smul]⟩
  · rintro ⟨hf, he⟩
    have hr := resolvent_shifted C ha ⟨f, hf⟩
    have hsum : (μ⁻¹ - 1) • f + f = μ⁻¹ • f := by
      rw [sub_smul, one_smul, sub_add_cancel]
    rw [he, hsum, map_smul] at hr
    have hh := congrArg (fun x : ThinPartAmbientWeakGraph.Scalar Γ h => μ • x) hr
    simpa only [smul_smul, mul_inv_cancel₀ hμ, one_smul] using hh

/-- The full shifted resolvent and the full weak equation have the same eigenvector values. -/
theorem resolvent_iff_full_weak (μ : ℝ) (hμ : μ ≠ 0) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    resolvent C ha f = μ • f ↔
      ∃ u : ScalarH1 C ha, value C ha u = f ∧
        ∀ v : ScalarH1 C ha, dirichlet C ha u v = inner ℝ ((μ⁻¹ - 1) • f) (value C ha v) := by
  exact (Module.End.mem_eigenspace_iff (f := (resolvent C ha).toLinearMap) (μ := μ) (x := f)).symm.trans
    ((resolvent_eigenspace_iff C ha μ hμ f).trans (eigenspace_iff_full_weak C ha _ f))

/-- The inverse shift identifies the two subspaces literally, so it preserves all multiplicities. -/
theorem eigenspace_eq_resolvent_eigenspace (lambda : ℝ) (hlambda : 0 ≤ lambda) :
    eigenspace C ha lambda = Module.End.eigenspace (resolvent C ha).toLinearMap (lambda + 1)⁻¹ := by
  have hh : (lambda + 1 : ℝ) ≠ 0 := by linarith
  ext f
  rw [resolvent_eigenspace_iff C ha _ (inv_ne_zero hh), inv_inv, add_sub_cancel_right]

variable [IsFiniteMeasure (ThinPartAmbientVolume.metricVolume Γ h)]

/-- Away from the constant mode the actual mean-zero resolvent gives the same full weak problem. -/
theorem meanResolvent_iff_full_weak (μ : ℝ) (hμ : μ ≠ 0)
    (f : ThinPartAmbientFirstEigenvalue.meanZero (h := h)) :
    ThinPartAmbientFirstEigenvalue.meanResolvent C ha f = μ • f ↔
      ∃ u : ScalarH1 C ha, value C ha u = f.val ∧
        ∀ v : ScalarH1 C ha, dirichlet C ha u v = inner ℝ ((μ⁻¹ - 1) • f.val) (value C ha v) := by
  rw [ThinPartAmbientFirstEigenvalue.eigenvector_operator_iff C ha μ hμ f,
    ← eigenspace_iff C ha (μ⁻¹ - 1) f.val, eigenspace_iff_full_weak C ha]

/-- The complete zero eigenspace is the line of actual L² constants. -/
theorem zero_eigenspace : eigenspace C ha 0 =
    Submodule.span ℝ {ThinPartAmbientCentering.constantValue (h := h) 1} := by
  rw [eigenspace_zero]
  exact ThinPartGlobalRigidity.laplace_kernel_span Γ h ha C

end Bolza.SpectralTrace.NativeCountedSpectrumWeak
