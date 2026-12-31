/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYBall.Weights
public import Bolza.T3NativeScaledBudget
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
noncomputable section

namespace Bolza.KYBall.WeightBounds

open Weights
open scoped InnerProductSpace

private theorem first_sq_le (a b c s : ℝ) (htrace : a + b + c = 0)
    (hmoment : a ^ 2 + b ^ 2 + c ^ 2 = 3 * s ^ 2 / 2) : a ^ 2 ≤ s ^ 2 := by
  have hsum : b + c = -a := by linarith only [htrace]
  have hsq : (b + c) ^ 2 = a ^ 2 := by rw [hsum, neg_sq]
  nlinarith only [hmoment, hsq, sq_nonneg (b - c)]

/-- The trace condition allows Cauchy–Schwarz on the other two slots. -/
theorem abs_U_eigenvalue_le (e : Fin 3 → ℝ) (i : Fin 3) :
    |(U_isHermitian e).eigenvalues i| ≤ length e := by
  let z := (U_isHermitian e).eigenvalues
  have htrace : z 0 + z 1 + z 2 = 0 := by
    have h := (U_isHermitian e).trace_eq_sum_eigenvalues
    rw [U_trace] at h
    simpa [z, Fin.sum_univ_three, add_assoc] using h.symm
  have hmoment : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 3 * length e ^ 2 / 2 := by
    have h := SpectralWitness.trace_square_eq_sum_eigenvalues_sq (U_isHermitian e)
    rw [U_trace_square] at h
    simpa [z, Fin.sum_univ_three, add_assoc] using h.symm
  refine abs_le_of_sq_le_sq ?_ (show 0 ≤ length e from norm_nonneg (WithLp.toLp 2 e))
  change z i ^ 2 ≤ _
  fin_cases i
  · exact first_sq_le (z 0) (z 1) (z 2) (length e) htrace hmoment
  · change z 1 ^ 2 ≤ length e ^ 2
    apply first_sq_le (z 1) (z 0) (z 2)
    · linarith only [htrace]
    · linarith only [hmoment]
  · change z 2 ^ 2 ≤ length e ^ 2
    apply first_sq_le (z 2) (z 0) (z 1)
    · linarith only [htrace]
    · linarith only [hmoment]

private theorem abs_quadratic_le (e : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    |SpectralWitness.quadratic (U e) v| ≤ length e * ‖v‖ ^ 2 := by
  let hU := U_isHermitian e
  let a : Fin 3 → ℝ := fun i => ⟪hU.eigenvectorBasis i, v⟫_ℝ
  have hparseval : ∑ i, a i ^ 2 = ‖v‖ ^ 2 := by
    simpa only [a, Real.norm_eq_abs, sq_abs] using
      hU.eigenvectorBasis.sum_sq_norm_inner_right v
  rw [T3NativeScaledBudget.quadratic_eq_sum hU]
  change |∑ i, hU.eigenvalues i * a i ^ 2| ≤ _
  calc
    _ ≤ ∑ i, |hU.eigenvalues i * a i ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, length e * a i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (a i))]
      exact mul_le_mul_of_nonneg_right (abs_U_eigenvalue_le e i) (sq_nonneg (a i))
    _ = _ := by rw [← Finset.mul_sum, hparseval]

/-- The spectral bound expressed on real coordinate columns. -/
theorem abs_U_quadratic_le (e x : Fin 3 → ℝ) :
    |dotProduct x ((U e).mulVec x)| ≤ length e * length x ^ 2 := by
  have hq : SpectralWitness.quadratic (U e) (WithLp.toLp 2 x) =
      dotProduct x ((U e).mulVec x) := by
    rw [SpectralWitness.quadratic, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct ((U e).mulVec x) (star x) = _
    rw [star_trivial, dotProduct_comm]
  rw [← hq]
  exact abs_quadratic_le e (WithLp.toLp 2 x)

/-- Unit-ball weights are positive semidefinite. -/
theorem W_posSemidef (e : Fin 3 → ℝ) (he : length e ≤ 1) : (W e).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (W_isHermitian e)
  intro x
  rw [star_trivial, W, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have hx : dotProduct x x = length x ^ 2 := by
    rw [length_sq]
    simp only [dotProduct, pow_two]
  have hlower := (abs_le.mp (abs_U_quadratic_le e x)).1
  have hscale := mul_le_mul_of_nonneg_right he (sq_nonneg (length x))
  rw [one_mul] at hscale
  rw [hx]
  linarith only [hlower, hscale]

end Bolza.KYBall.WeightBounds
