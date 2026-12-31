/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Budgets
import Bolza.KYBall.WeightBounds

noncomputable section

namespace Bolza.KYBall.JoinWeightCoordinates

open Budgets

theorem norm_sq (e : Triple) : euclideanNorm e ^ 2 = TraceQuadSlot.sq e :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (e i))

theorem length_eq (e : Triple) : Weights.length e = euclideanNorm e := by
  have h : Weights.length e ^ 2 = euclideanNorm e ^ 2 :=
    (Weights.length_sq e).trans (norm_sq e).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp h

theorem trace_eq (e : Triple) : (W e).trace = 3 := by
  change (1 + Weights.U e).trace = 3
  rw [Matrix.trace_add, Weights.U_trace, add_zero]
  simp [Matrix.trace]

theorem psd (e : Triple) (he : euclideanNorm e ≤ 1) : (W e).PosSemidef :=
  WeightBounds.W_posSemidef e ((length_eq e).le.trans he)

theorem quad_eq (M : Mat) (x : Triple) : quad M x = dotProduct x (M.mulVec x) := by
  simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem abs_quad_le (e x : Triple) :
    |quad (U e) x| ≤ euclideanNorm e * TraceQuadSlot.sq x := by
  rw [quad_eq]
  have h := WeightBounds.abs_U_quadratic_le e x
  rw [length_eq, length_eq, norm_sq] at h
  exact h

/-- The source trace pairing after the physical splitting matrix has been identified. -/
theorem splitTrace_of_upstream {G : WPNativeBolzaEvaluation.Geometry}
    {A : ThinPartAmbientL2.Cover G.group G.disjoint} (P : Inputs.Frame G A) (x y : Triple)
    (hB : B P x y = Inputs.alpha P • O y) : SplitTrace P x y := by
  intro e
  unfold traceB
  rw [hB]
  have hsym (i j : Fin 3) : O y j i = O y i j :=
    congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp (Weights.O_isHermitian y)) i) j
  calc
    _ = Inputs.alpha P * (W e * O y).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
        Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]
      ring
    _ = _ := by
      change Inputs.alpha P * (Weights.W e * Weights.O y).trace = _
      rw [Weights.W_trace_mul_O]
      simp only [Budgets.dot, dotProduct]
      ring

end Bolza.KYBall.JoinWeightCoordinates
