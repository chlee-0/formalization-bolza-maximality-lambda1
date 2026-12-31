/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.TwistedKernel
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-! The relabeling in Hejhal I, p. 347, (4.5), and its diagonal trace consequence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.TwistedKernelCovariance

open Bolza.SpectralTrace.TwistedKernel

variable {Γ X ι : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
  [Fintype ι] [DecidableEq ι]

private theorem summand_relabel [IsIsometricSMul Γ X]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (φ : ℝ → ℂ)
    (α β γ : Γ) (z w : X) :
    summand χ φ (α • z) (β • w) γ =
      (χ α).val * summand χ φ z w (α⁻¹ * γ * β) * (χ β⁻¹).val := by
  have hd : dist (α • z) (γ • (β • w)) = dist z ((α⁻¹ * γ * β) • w) := by
    rw [← dist_smul α⁻¹ (α • z) (γ • (β • w))]
    simp only [mul_smul, inv_smul_smul]
  have hg : α * (α⁻¹ * γ * β) * β⁻¹ = γ := by
    rw [← mul_assoc α (α⁻¹ * γ) β, mul_inv_cancel_left, mul_inv_cancel_right]
  have hχ : (χ γ).val = (χ α).val * (χ (α⁻¹ * γ * β)).val * (χ β⁻¹).val := by
    calc
      _ = (χ (α * (α⁻¹ * γ * β) * β⁻¹)).val :=
        congrArg (fun g => (χ g).val) hg.symm
      _ = _ := by simp only [map_mul, Matrix.UnitaryGroup.mul_val]
  unfold summand
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, ← hχ]

/-- Relabel `γ` as `α⁻¹ * γ * β` and pull the two constant matrices outside the sum. -/
theorem covariance [IsIsometricSMul Γ X] [ProperSpace X] [ProperlyDiscontinuousSMul Γ X]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (φ : ℝ → ℂ) (hφ : HasCompactSupport φ)
    (α β : Γ) (z w : X) :
    kernel χ φ (α • z) (β • w) = (χ α).val * kernel χ φ z w * ((χ β)⁻¹).val := by
  let reindex : Γ ≃ Γ := (Equiv.mulLeft α⁻¹).trans (Equiv.mulRight β)
  let sandwich : Matrix ι ι ℂ →+ Matrix ι ι ℂ :=
    (AddMonoidHom.mulRight (χ β⁻¹).val).comp (AddMonoidHom.mulLeft (χ α).val)
  rw [← map_inv]
  change (∑ᶠ γ : Γ, summand χ φ (α • z) (β • w) γ) =
    sandwich (∑ᶠ γ : Γ, summand χ φ z w γ)
  rw [sandwich.map_finsum (summand_finiteSupport χ φ hφ z w)]
  exact finsum_eq_of_bijective reindex reindex.bijective (fun γ =>
    summand_relabel χ φ α β γ z w)

/-- The diagonal trace is constant on orbits, by cyclicity of matrix trace. -/
theorem diagonal_trace_invariant [IsIsometricSMul Γ X] [ProperSpace X]
    [ProperlyDiscontinuousSMul Γ X]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (φ : ℝ → ℂ) (hφ : HasCompactSupport φ)
    (α : Γ) (z : X) :
    Matrix.trace (kernel χ φ (α • z) (α • z)) = Matrix.trace (kernel χ φ z z) := by
  have hcancel : ((χ α)⁻¹).val * (χ α).val = (1 : Matrix ι ι ℂ) :=
    congrArg (fun U : Matrix.unitaryGroup ι ℂ => U.val) (inv_mul_cancel (χ α))
  rw [covariance χ φ hφ α α z z,
    Matrix.trace_mul_comm ((χ α).val * kernel χ φ z z) ((χ α)⁻¹).val,
    ← Matrix.mul_assoc, hcancel, Matrix.one_mul]

end Bolza.SpectralTrace.TwistedKernelCovariance
