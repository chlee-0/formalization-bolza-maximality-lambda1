/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

namespace Bolza.KYBall.Gap.GroundStateAlgebra

open scoped InnerProductSpace

/-- The weak test uses the derivative of `u²/p`. The residual square is
written using `∇u - (u/p) ∇p`, without a separate H¹ quotient premise. -/
theorem pointwise {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d v : V) (a : ℝ) :
    inner ℝ d d - inner ℝ v ((2 * a) • d - a ^ 2 • v) =
      ‖d - a • v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v d]
  ring

end Bolza.KYBall.Gap.GroundStateAlgebra
