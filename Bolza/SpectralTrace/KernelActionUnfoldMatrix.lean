/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.TwistedKernel
import Mathlib.Data.Matrix.Basic

/-! Multiplication by an equivariant vector inside the finite kernel sum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.KernelActionUnfoldMatrix

open Function
open scoped BigOperators Matrix
open TwistedKernel (kernel summand finite_motions)

/-- Equivariance absorbs `χ γ` in each summand, with the given left action. -/
theorem kernel_mulVec_apply {Γ X ι : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    [ProperSpace X] [ProperlyDiscontinuousSMul Γ X] [Fintype ι] [DecidableEq ι]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (φ : ℝ → ℂ) (hφ : HasCompactSupport φ)
    (u : X → ι → ℂ) (hu : ∀ γ w, u (γ • w) = (χ γ).val *ᵥ u w) (z w : X) (i : ι) :
    (kernel χ φ z w *ᵥ u w) i = ∑ᶠ γ : Γ, φ (dist z (γ • w)) * u (γ • w) i := by
  classical
  obtain ⟨B, hB⟩ := hφ.isCompact.bddAbove
  have hfinite := finite_motions (Γ := Γ) z w B
  let s := hfinite.toFinset
  have hwin (γ : Γ) (hγ : φ (dist z (γ • w)) ≠ 0) : γ ∈ s :=
    hfinite.mem_toFinset.mpr (hB (subset_tsupport φ hγ))
  have hmatrix : support (summand χ φ z w) ⊆ (s : Set Γ) := by
    intro γ hγ
    exact hwin γ (fun hzero => hγ (by simp only [summand, hzero, zero_smul]))
  have hscalar : support (fun γ : Γ => φ (dist z (γ • w)) * u (γ • w) i) ⊆ (s : Set Γ) := by
    intro γ hγ
    change φ (dist z (γ • w)) * u (γ • w) i ≠ 0 at hγ
    exact hwin γ (fun hzero => hγ (by rw [hzero, zero_mul]))
  rw [kernel, finsum_eq_sum_of_support_subset _ hmatrix, Matrix.sum_mulVec,
    Finset.sum_apply, finsum_eq_sum_of_support_subset _ hscalar]
  apply Finset.sum_congr rfl
  intro γ _
  rw [summand, Matrix.smul_mulVec, ← hu γ w] <;> rfl

end Bolza.SpectralTrace.KernelActionUnfoldMatrix
