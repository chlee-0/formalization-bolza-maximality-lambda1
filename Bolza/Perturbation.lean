/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.Coercive
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Bolza
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def representative (B : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V :=
  InnerProductSpace.continuousLinearMapOfBilin B

@[simp] theorem representative_inner (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    ⟪representative B v, w⟫_ℝ = B v w :=
  InnerProductSpace.continuousLinearMapOfBilin_apply B v w

theorem norm_representative (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    ‖representative B v‖ = ‖B v‖ :=
  (InnerProductSpace.toDual ℝ V).symm.norm_map _

/-- Give the real specialization an ordinary linear-map type before adding forms. -/
def referenceForm : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ

@[simp] theorem referenceForm_apply (v w : V) : referenceForm v w = ⟪v, w⟫_ℝ := rfl

def perturbedForm (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ + B v v) : CoerciveForm V where
  form := referenceForm + B
  c := c
  c_pos := hc
  coercive := hcoer

variable (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (hc : 0 < c)
  (hcoer : ∀ v, c * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ + B v v)

local notation "F" => perturbedForm B c hc hcoer
local notation "T" => representative B

@[simp] theorem perturbed_operator (v : V) : (F).operator v = v + T v := by
  apply ext_inner_right ℝ
  intro w
  simp [perturbedForm, inner_add_left]

/-- Second-order inverse identity; no commutation or symmetry is assumed. -/
theorem second_order_inverse (ψ : V) :
    (F).inverse ψ = ψ - T ψ + T ((F).inverse (T ψ)) := by
  have hl : (F).inverse ψ + T ((F).inverse ψ) = ψ := by
    simpa only [perturbed_operator] using (F).operator_inverse ψ
  have hr : (F).inverse ψ + (F).inverse (T ψ) = ψ := by
    simpa only [perturbed_operator, map_add] using (F).inverse_operator ψ
  have hrt : (F).inverse (T ψ) = ψ - (F).inverse ψ := by
    rw [eq_sub_iff_add_eq]
    simpa [add_comm] using hr
  rw [hrt, map_sub]
  calc
    (F).inverse ψ = ψ - T ((F).inverse ψ) := eq_sub_of_add_eq hl
    _ = ψ - T ψ + (T ψ - T ((F).inverse ψ)) := by abel

theorem second_order_operator :
    (F).inverse = ContinuousLinearMap.id ℝ V - T + (T).comp ((F).inverse.comp T) := by
  ext ψ
  exact second_order_inverse B c hc hcoer ψ

/-- The paper's pairing identity, with the perturbation in the prescribed order. -/
theorem resolvent_pairing (hsym : ∀ v w, B v w = B w v) (χ ψ : V) :
    ⟪χ, (F).inverse ψ⟫_ℝ = ⟪χ, ψ⟫_ℝ - B ψ χ + ⟪T χ, (F).inverse (T ψ)⟫_ℝ := by
  have hmove (u : V) : ⟪χ, T u⟫_ℝ = ⟪T χ, u⟫_ℝ := by
    calc
      ⟪χ, T u⟫_ℝ = ⟪T u, χ⟫_ℝ := real_inner_comm _ _
      _ = B u χ := representative_inner B u χ
      _ = B χ u := hsym u χ
      _ = ⟪T χ, u⟫_ℝ := (representative_inner B χ u).symm
  rw [second_order_inverse, inner_add_right, inner_sub_right, hmove ((F).inverse (T ψ))]
  have hmid : ⟪χ, T ψ⟫_ℝ = B ψ χ := by
    rw [real_inner_comm]
    exact representative_inner B ψ χ
  rw [hmid]

theorem resolvent_remainder_le (χ ψ : V) :
    |⟪T χ, (F).inverse (T ψ)⟫_ℝ| ≤ ‖T χ‖ * ‖T ψ‖ / c := by
  calc
    _ ≤ ‖T χ‖ * ‖(F).inverse (T ψ)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖T χ‖ * (‖T ψ‖ / c) :=
      mul_le_mul_of_nonneg_left ((F).norm_inverse_apply_le _) (norm_nonneg _)
    _ = _ := by ring

theorem resolvent_remainder_dual_le (χ ψ : V) :
    |⟪T χ, (F).inverse (T ψ)⟫_ℝ| ≤ ‖B χ‖ * ‖B ψ‖ / c := by
  simpa only [norm_representative] using resolvent_remainder_le B c hc hcoer χ ψ

/-- The remainder bound applied to the actual difference of the paper's pairings. -/
theorem pairing_error_dual_le (hsym : ∀ v w, B v w = B w v) (χ ψ : V) :
    |⟪χ, (F).inverse ψ⟫_ℝ - (⟪χ, ψ⟫_ℝ - B ψ χ)| ≤ ‖B χ‖ * ‖B ψ‖ / c := by
  have he : ⟪χ, (F).inverse ψ⟫_ℝ - (⟪χ, ψ⟫_ℝ - B ψ χ) =
      ⟪T χ, (F).inverse (T ψ)⟫_ℝ := by
    rw [resolvent_pairing B c hc hcoer hsym]
    ring
  rw [he]
  exact resolvent_remainder_dual_le B c hc hcoer χ ψ

end Bolza
