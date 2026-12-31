/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Assembly
import Bolza.KYBall.JoinDirection

noncomputable section

namespace Bolza.KYBall.JoinChosen

open WPNativeBolzaEvaluation Budgets

private theorem normalized_length (y : Triple) (hs : 0 < euclideanNorm y) :
    euclideanNorm ((euclideanNorm y)⁻¹ • y) = 1 := by
  rw [← JoinWeightCoordinates.length_eq, Weights.length]
  change ‖(euclideanNorm y)⁻¹ • (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  change (euclideanNorm y)⁻¹ * Weights.length y = 1
  rw [JoinWeightCoordinates.length_eq, inv_mul_cancel₀ hs.ne']

private theorem normalized_dot (y : Triple) (hs : 0 < euclideanNorm y) :
    dot ((euclideanNorm y)⁻¹ • y) y = euclideanNorm y := by
  have hd : dot ((euclideanNorm y)⁻¹ • y) y = (euclideanNorm y)⁻¹ * TraceQuadSlot.sq y := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, TraceQuadSlot.sq,
      pow_two]
  rw [hd, ← JoinWeightCoordinates.norm_sq y, pow_two, ← mul_assoc, inv_mul_cancel₀ hs.ne',
    one_mul]

private theorem chosen_values (t : ℝ) (y : Triple) :
    euclideanNorm (chosen t y) ≤ 1 ∧
      (if euclideanNorm y ≤ 5 * t ^ 2 / 6 then
        euclideanNorm (chosen t y) = 0 ∧ dot (chosen t y) y = 0
      else euclideanNorm (chosen t y) = 1 ∧ dot (chosen t y) y = euclideanNorm y) := by
  by_cases hy : euclideanNorm y ≤ 5 * t ^ 2 / 6
  · simp only [chosen, if_pos hy]
    simp [euclideanNorm, TraceQuadSlot.sq, dot]
  · have hs : 0 < euclideanNorm y :=
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) (by norm_num)).trans_lt
        (lt_of_not_ge hy)
    simp only [chosen, if_neg hy, normalized_length y hs, normalized_dot y hs, le_refl, true_and]

/-- The actual native bound and the literal zero or unit choice from KY. -/
theorem chosen_geometry (G : Geometry) {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (P : Inputs.Frame G A) (inp : Inputs.Bounds P) (x y : Triple) (t : ℝ)
    (ht : 0 ≤ t) (hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2) :
    Assembly.ChosenGeometry G x y t := by
  obtain ⟨he, hchoice⟩ := chosen_values t y
  refine ⟨JoinDirection.k_le G P inp x y t ht hrad, he,
    JoinWeightCoordinates.abs_quad_le _ x, ?_, hchoice⟩
  rw [JoinWeightCoordinates.norm_sq]
  exact JoinWeightCoordinates.abs_quad_le _ y

end Bolza.KYBall.JoinChosen
