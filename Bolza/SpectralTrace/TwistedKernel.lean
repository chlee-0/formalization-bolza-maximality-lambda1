/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import Mathlib.Topology.Order.Compact

/-! Hejhal I, p. 347, Definition 4.9, for a compactly supported radial profile. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.TwistedKernel

open Function Metric Set

variable {Γ X ι : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
  [Fintype ι] [DecidableEq ι]

/-- The contribution of a group element, with the convention `f(γz) = χ(γ) f(z)`. -/
def summand (χ : Γ →* Matrix.unitaryGroup ι ℂ) (φ : ℝ → ℂ) (z w : X) (γ : Γ) :
    Matrix ι ι ℂ :=
  φ (dist z (γ • w)) • (χ γ).val

/-- The sum is indexed by the group, counting each element of an elliptic stabilizer. -/
def kernel (χ : Γ →* Matrix.unitaryGroup ι ℂ) (φ : ℝ → ℂ) (z w : X) : Matrix ι ι ℂ :=
  ∑ᶠ γ : Γ, summand χ φ z w γ

/-- Apply proper discontinuity to the compact pair `{w}` and `closedBall z R`. -/
theorem finite_motions [ProperSpace X] [ProperlyDiscontinuousSMul Γ X]
    (z w : X) (R : ℝ) : {γ : Γ | dist z (γ • w) ≤ R}.Finite := by
  apply (finite_disjoint_inter_image (Γ := Γ) (K := {w}) (L := closedBall z R)
    isCompact_singleton (isCompact_closedBall z R)).subset
  intro γ hγ
  refine ⟨γ • w, ⟨w, Set.mem_singleton_iff.mpr rfl, rfl⟩, mem_closedBall.mpr ?_⟩
  exact (dist_comm (γ • w) z).trans_le hγ

/-- Compact distance support makes Definition 4.9 a finite sum at each pair of points. -/
theorem summand_finiteSupport [ProperSpace X] [ProperlyDiscontinuousSMul Γ X]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) (φ : ℝ → ℂ) (hφ : HasCompactSupport φ)
    (z w : X) : HasFiniteSupport (summand χ φ z w) := by
  obtain ⟨R, hR⟩ := hφ.isCompact.bddAbove
  change (support (summand χ φ z w)).Finite
  apply (finite_motions (Γ := Γ) z w R).subset
  intro γ hγ
  change dist z (γ • w) ≤ R
  apply hR
  apply subset_tsupport φ
  intro hzero
  exact hγ (by simp only [summand, hzero, zero_smul])

end Bolza.SpectralTrace.TwistedKernel
