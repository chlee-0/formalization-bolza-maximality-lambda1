/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Bolza.PositiveNormalization
open scoped InnerProductSpace
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (S G : U →L[ℝ] U)

/-- Positivity supplies the lower bound on S+I without any matrix norm convention. -/
theorem norm_le_add (hS : S.IsPositive) (x : U) : ‖x‖ ≤ ‖S x + x‖ := by
  have hp : 0 ≤ ⟪S x, x⟫_ℝ := hS.inner_nonneg_left x
  have hi := real_inner_le_norm (S x + x) x
  rw [inner_add_left, real_inner_self_eq_norm_sq] at hi
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact norm_nonneg _
  · have hx' : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    nlinarith

/-- Congruence plus positivity yields a quadratic Gram-error estimate. -/
theorem sub_one_norm_le (hS : S.IsPositive) (hc : S * G * S = 1) :
    ‖S - 1‖ ≤ ‖S‖ * ‖1 - G‖ * ‖S‖ := by
  have hid : (S + 1) * (S - 1) = S * (1 - G) * S := by
    calc
      _ = S * S - 1 := by noncomm_ring
      _ = S * S - S * G * S := by rw [hc]
      _ = _ := by noncomm_ring
  have hnorm : ‖S - 1‖ ≤ ‖(S + 1) * (S - 1)‖ := by
    apply (S - 1).opNorm_le_bound (norm_nonneg _)
    intro x
    calc
      _ ≤ ‖S ((S - 1) x) + (S - 1) x‖ := norm_le_add S hS _
      _ = ‖((S + 1) * (S - 1)) x‖ := rfl
      _ ≤ _ := ((S + 1) * (S - 1)).le_opNorm x
  rw [hid] at hnorm
  exact hnorm.trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg S)))

end Bolza.PositiveNormalization
