/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The real form-space core of contract A. No surface or operator domain is assumed. -/
noncomputable section

namespace Bolza

open scoped InnerProductSpace

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Input data: a bounded bilinear form and its specified positive coercivity constant. -/
structure CoerciveForm where
  form : V →L[ℝ] V →L[ℝ] ℝ
  c : ℝ
  c_pos : 0 < c
  coercive : ∀ v, c * ‖v‖ * ‖v‖ ≤ form v v

namespace CoerciveForm

variable {V} (F : CoerciveForm V)

theorem isCoercive : IsCoercive F.form := ⟨F.c, F.c_pos, F.coercive⟩

def operator : V →L[ℝ] V := InnerProductSpace.continuousLinearMapOfBilin F.form

def equiv : V ≃L[ℝ] V := F.isCoercive.continuousLinearEquivOfBilin

/-- The inverse is obtained from Lax–Milgram; it is not part of the input data. -/
def inverse : V →L[ℝ] V := F.equiv.symm.toContinuousLinearMap

@[simp] theorem operator_inner (v w : V) : ⟪F.operator v, w⟫_ℝ = F.form v w :=
  InnerProductSpace.continuousLinearMapOfBilin_apply F.form v w

@[simp] theorem equiv_apply (v : V) : F.equiv v = F.operator v := rfl

@[simp] theorem operator_inverse (v : V) : F.operator (F.inverse v) = v :=
  F.equiv.apply_symm_apply v

@[simp] theorem inverse_operator (v : V) : F.inverse (F.operator v) = v :=
  F.equiv.symm_apply_apply v

theorem norm_le_operator_div (v : V) : ‖v‖ ≤ ‖F.operator v‖ / F.c := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h := (F.coercive v).trans
    ((F.operator_inner v v).symm.le.trans (real_inner_le_norm (F.operator v) v))
  have hlow : F.c * ‖v‖ ≤ ‖F.operator v‖ := (mul_le_mul_iff_left₀ hn).mp h
  exact (le_div_iff₀ F.c_pos).mpr (by simpa [mul_comm] using hlow)

theorem norm_inverse_apply_le (v : V) : ‖F.inverse v‖ ≤ ‖v‖ / F.c := by
  simpa using F.norm_le_operator_div (F.inverse v)

theorem norm_inverse_le : ‖F.inverse‖ ≤ 1 / F.c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg zero_le_one F.c_pos.le)
  intro v
  simpa [div_eq_mul_inv, mul_comm] using F.norm_inverse_apply_le v

def solve (ℓ : StrongDual ℝ V) : V :=
  F.inverse ((InnerProductSpace.toDual ℝ V).symm ℓ)

@[simp] theorem solve_weak (ℓ : StrongDual ℝ V) (v : V) :
    F.form (F.solve ℓ) v = ℓ v := by
  rw [← F.operator_inner]
  simp [solve, InnerProductSpace.toDual_symm_apply]

theorem existsUnique_weak (ℓ : StrongDual ℝ V) :
    ∃! h : V, ∀ v, F.form h v = ℓ v := by
  refine ⟨F.solve ℓ, F.solve_weak ℓ, ?_⟩
  intro h hh
  have heq : F.operator h = F.operator (F.solve ℓ) := by
    apply ext_inner_right ℝ
    intro v
    simp [hh]
  have := congrArg F.inverse heq
  simpa using this

theorem norm_solve_le (ℓ : StrongDual ℝ V) : ‖F.solve ℓ‖ ≤ ‖ℓ‖ / F.c := by
  simpa [solve] using F.norm_inverse_apply_le ((InnerProductSpace.toDual ℝ V).symm ℓ)

/-- Riesz translation of the residual, with its actual functional norm. -/
theorem riesz_residual (ℓ : StrongDual ℝ V) (trial : V) :
    (InnerProductSpace.toDual ℝ V).symm (ℓ - F.form trial) =
      (InnerProductSpace.toDual ℝ V).symm ℓ - F.operator trial := by
  rw [map_sub]
  rfl

theorem norm_residual (ℓ : StrongDual ℝ V) (trial : V) :
    ‖ℓ - F.form trial‖ =
      ‖(InnerProductSpace.toDual ℝ V).symm ℓ - F.operator trial‖ := by
  rw [← F.riesz_residual]
  exact ((InnerProductSpace.toDual ℝ V).symm.norm_map _).symm

theorem solve_residual (ℓ : StrongDual ℝ V) (trial : V) :
    F.solve (ℓ - F.form trial) = F.solve ℓ - trial := by
  simp only [solve, F.riesz_residual, map_sub, F.inverse_operator]

theorem residual_error_le (ℓ : StrongDual ℝ V) (trial : V) :
    ‖F.solve ℓ - trial‖ ≤ ‖ℓ - F.form trial‖ / F.c := by
  rw [← F.solve_residual]
  exact F.norm_solve_le _

end CoerciveForm
end Bolza
