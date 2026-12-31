/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Ring

/-! The pointwise expansions of the two squares in KY. -/

@[expose] public section

namespace Bolza.KYBall.BetaPointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def squareTerm (n : Fin 3 → ℝ) (T : Fin 3 → E) (i j : Fin 3) : ℝ :=
  n i ^ 2 * ‖T j‖ ^ 2

noncomputable def crossTerm (n : Fin 3 → ℝ) (T : Fin 3 → E) (i j : Fin 3) : ℝ :=
  n i * n j * inner ℝ (T i) (T j)

theorem sub_square (n : Fin 3 → ℝ) (T : Fin 3 → E) :
    ‖n 0 • T 1 - n 1 • T 0‖ ^ 2 + ‖n 0 • T 0‖ ^ 2 =
      squareTerm n T 0 1 + squareTerm n T 1 0 + squareTerm n T 0 0 -
        2 * crossTerm n T 0 1 := by
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right, squareTerm, crossTerm]
  rw [real_inner_comm (T 0) (T 1)]
  ring

theorem add_square (n : Fin 3 → ℝ) (T : Fin 3 → E) :
    ‖n 0 • T 1 + n 1 • T 0‖ ^ 2 =
      squareTerm n T 0 1 + squareTerm n T 1 0 + 2 * crossTerm n T 0 1 := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right, squareTerm, crossTerm]
  rw [real_inner_comm (T 0) (T 1)]
  ring

theorem sum_square (n : Fin 3 → ℝ) (T : Fin 3 → E) :
    ‖n 0 • T 0 + n 1 • T 1 + n 2 • T 2‖ ^ 2 =
      squareTerm n T 0 0 + squareTerm n T 1 1 + squareTerm n T 2 2 +
        2 * (crossTerm n T 0 1 + crossTerm n T 0 2 + crossTerm n T 1 2) := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_add_left, real_inner_smul_left, real_inner_smul_right, squareTerm, crossTerm]
  ring

theorem plus_square (n : Fin 3 → ℝ) (T : Fin 3 → E) :
    ‖n 0 • T 1 + n 1 • T 0‖ ^ 2 +
        (1 / 3 : ℝ) * ‖n 0 • T 0 + n 1 • T 1 + n 2 • T 2‖ ^ 2 =
      (squareTerm n T 0 1 + squareTerm n T 1 0 +
        (1 / 3 : ℝ) * (squareTerm n T 0 0 + squareTerm n T 1 1 + squareTerm n T 2 2)) +
      (2 * crossTerm n T 0 1 +
        (2 / 3 : ℝ) * (crossTerm n T 0 1 + crossTerm n T 0 2 + crossTerm n T 1 2)) := by
  rw [add_square, sum_square]
  ring

end Bolza.KYBall.BetaPointwise
