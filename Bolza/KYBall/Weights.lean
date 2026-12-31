/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.Octahedral

@[expose] public section
noncomputable section

namespace Bolza.KYBall.Weights

/-- The KY splitting matrix, with zero-based coordinate indices. -/
def O (e : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, e 2, e 1; e 2, 0, e 0; e 1, e 0, 0]

def U (e : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (Real.sqrt 3 / 2) • O e

def W (e : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 + U e

/-- Euclidean length of a coordinate column. -/
def length (e : Fin 3 → ℝ) : ℝ := ‖WithLp.toLp 2 e‖

theorem length_sq (e : Fin 3 → ℝ) : length e ^ 2 = ∑ i, e i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

private def splittingSlots (e : Fin 3 → ℝ) : Fin 3 → ℝ := ![e 1, e 2, -e 0]

private theorem splitting_eq_smul (a : ℝ) (e : Fin 3 → ℝ) :
    Octahedral.splitting a (splittingSlots e) = a • O e := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Octahedral.splitting, splittingSlots, O, Matrix.smul_apply, smul_eq_mul]

theorem O_isHermitian (e : Fin 3 → ℝ) : (O e).IsHermitian := by
  rw [← one_smul ℝ (O e), ← splitting_eq_smul]
  exact Octahedral.splitting_isHermitian _ _

theorem O_trace (e : Fin 3 → ℝ) : (O e).trace = 0 := by
  rw [← one_smul ℝ (O e), ← splitting_eq_smul]
  exact Octahedral.splitting_trace _ _

theorem U_isHermitian (e : Fin 3 → ℝ) : (U e).IsHermitian := by
  rw [U, ← splitting_eq_smul]
  exact Octahedral.splitting_isHermitian _ _

theorem U_trace (e : Fin 3 → ℝ) : (U e).trace = 0 := by
  rw [U, ← splitting_eq_smul]
  exact Octahedral.splitting_trace _ _

theorem U_trace_square (e : Fin 3 → ℝ) :
    (U e * U e).trace = 3 * length e ^ 2 / 2 := by
  have hslots : ∑ i, splittingSlots e i ^ 2 = ∑ i, e i ^ 2 := by
    simp [splittingSlots, Fin.sum_univ_three]
    <;> ring
  rw [U, ← splitting_eq_smul, Octahedral.splitting_moment, length_sq, hslots,
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem W_isHermitian (e : Fin 3 → ℝ) : (W e).IsHermitian :=
  Matrix.isHermitian_one.add (U_isHermitian e)

/-- The KY weight splitting identity before multiplication by the splitting coefficient. -/
theorem W_trace_mul_O (e y : Fin 3 → ℝ) :
    (W e * O y).trace = Real.sqrt 3 * dotProduct e y := by
  rw [W, add_mul, one_mul, Matrix.trace_add, O_trace, zero_add]
  simp [U, O, Matrix.trace, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Fin.sum_univ_three]
  <;> ring

end Bolza.KYBall.Weights
