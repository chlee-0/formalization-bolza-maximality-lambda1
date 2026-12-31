/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Budgets
import Bolza.KYBall.WeightBounds

noncomputable section

namespace Bolza.KYBall.MassPointwise

open scoped BigOperators

open Budgets (Mat Triple U W dot euclideanNorm quad)

def pair (M : Mat) (a b : Triple) : ℝ :=
  ∑ i, ∑ j, M i j * a i * b j

theorem quad_eq_dot (M : Mat) (a : Triple) :
    quad M a = dotProduct a (M.mulVec a) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem euclideanNorm_sq (a : Triple) : euclideanNorm a ^ 2 = TraceQuadSlot.sq a :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a i))

private theorem euclideanNorm_eq_length (a : Triple) :
    euclideanNorm a = Weights.length a := by
  rw [euclideanNorm, TraceQuadSlot.sq, ← Weights.length_sq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (show 0 ≤ Weights.length a from norm_nonneg _)]

theorem abs_quad_U_le (e a : Triple) :
    |quad (U e) a| ≤ euclideanNorm e * TraceQuadSlot.sq a := by
  rw [quad_eq_dot, euclideanNorm_eq_length, show TraceQuadSlot.sq a = Weights.length a ^ 2 from
    (Weights.length_sq a).symm]
  exact WeightBounds.abs_U_quadratic_le e a

theorem quad_U_sq_le (e a : Triple) :
    quad (U e) a ^ 2 ≤ euclideanNorm e ^ 2 * (TraceQuadSlot.sq a) ^ 2 := by
  have h := abs_quad_U_le e a
  have hsq := mul_le_mul h h (abs_nonneg _) ((abs_nonneg _).trans h)
  simpa only [← pow_two, sq_abs, mul_pow] using hsq

/-- The pointwise splitting of the weighted trial square. -/
theorem square_add (e a b : Triple) :
    quad (W e) (a + b) =
      quad (W e) a + 2 * dot a b + 2 * pair (U e) a b + quad (W e) b := by
  simp [quad, W, U, Budgets.O, dot, pair, Matrix.one_apply, Fin.sum_univ_three,
    Matrix.smul_apply, smul_eq_mul]
  <;> ring

theorem square_decomp (e a : Triple) : quad (W e) a = TraceQuadSlot.sq a + quad (U e) a := by
  simp [quad, W, TraceQuadSlot.sq, Matrix.one_apply, Fin.sum_univ_three]
  <;> ring

theorem quad_W_nonneg (e a : Triple) (he : euclideanNorm e ≤ 1) :
    0 ≤ quad (W e) a := by
  have ha : 0 ≤ TraceQuadSlot.sq a := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have h := mul_le_mul_of_nonneg_right he ha
  rw [one_mul] at h
  rw [square_decomp]
  linarith only [h, (abs_le.mp (abs_quad_U_le e a)).1]

theorem h_le (x e : Triple) {r : ℝ} (hx : TraceQuadSlot.sq x ≤ r) (he : euclideanNorm e ≤ 1) :
    Budgets.h x e ≤ 3 * r / 2 := by
  have ha : 0 ≤ TraceQuadSlot.sq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have h := mul_le_mul_of_nonneg_right he ha
  rw [one_mul] at h
  unfold Budgets.h
  linarith only [hx, h, (abs_le.mp (abs_quad_U_le e x)).1]

theorem h_nonneg (x e : Triple) (he : euclideanNorm e ≤ 1) : 0 ≤ Budgets.h x e := by
  have ha : 0 ≤ TraceQuadSlot.sq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have h := mul_le_mul_of_nonneg_right he ha
  rw [one_mul] at h
  unfold Budgets.h
  linarith only [ha, h, (abs_le.mp (abs_quad_U_le e x)).2]

/-- The pointwise estimate for the unweighted mixed term. -/
theorem diagonal_cross_sq_le (a b : Triple) (ha : TraceQuadSlot.sq a ≤ 1 / 2) :
    (2 * dot a b) ^ 2 ≤ 2 * TraceQuadSlot.sq b := by
  have hc : dot a b ^ 2 ≤ TraceQuadSlot.sq a * TraceQuadSlot.sq b :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hb : 0 ≤ TraceQuadSlot.sq b := Finset.sum_nonneg fun i _ => sq_nonneg (b i)
  nlinarith only [hc, mul_le_mul_of_nonneg_right ha hb]

private theorem polarization (e a b : Triple) :
    4 * pair (U e) a b = quad (U e) (a + b) - quad (U e) (a - b) := by
  simp [pair, quad, U, Budgets.O, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  <;> ring

private theorem sum_sq_add_sub (a b : Triple) :
    TraceQuadSlot.sq (a + b) + TraceQuadSlot.sq (a - b) = 2 * (TraceQuadSlot.sq a + TraceQuadSlot.sq b) := by
  simp [TraceQuadSlot.sq, Fin.sum_univ_three]
  <;> ring

private theorem abs_pair_le_sum (e a b : Triple) :
    |pair (U e) a b| ≤ euclideanNorm e * (TraceQuadSlot.sq a + TraceQuadSlot.sq b) / 2 := by
  have h : |4 * pair (U e) a b| ≤ euclideanNorm e * (2 * (TraceQuadSlot.sq a + TraceQuadSlot.sq b)) :=
    calc
      _ = |quad (U e) (a + b) - quad (U e) (a - b)| := by rw [polarization]
      _ ≤ |quad (U e) (a + b)| + |quad (U e) (a - b)| := abs_sub _ _
      _ ≤ euclideanNorm e * TraceQuadSlot.sq (a + b) + euclideanNorm e * TraceQuadSlot.sq (a - b) :=
        add_le_add (abs_quad_U_le e (a + b)) (abs_quad_U_le e (a - b))
      _ = _ := by rw [← mul_add, sum_sq_add_sub]
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))] at h
  nlinarith only [h]

private theorem norm_eq_zero {a : Triple} (h : euclideanNorm a = 0) : a = 0 := by
  have hs := euclideanNorm_sq a
  rw [h, zero_pow two_ne_zero] at hs
  funext i
  have hi : a i ^ 2 ≤ TraceQuadSlot.sq a :=
    Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
  change a i = 0
  exact eq_zero_of_pow_eq_zero (le_antisymm (hi.trans_eq hs.symm) (sq_nonneg _))

private theorem sq_scale (s : ℝ) (a : Triple) :
    TraceQuadSlot.sq (fun i => s * a i) = s ^ 2 * TraceQuadSlot.sq a := by
  simp only [TraceQuadSlot.sq, mul_pow, Finset.mul_sum]

private theorem pair_scale (M : Mat) (s t : ℝ) (a b : Triple) :
    pair M (fun i => s * a i) (fun i => t * b i) = s * t * pair M a b := by
  simp only [pair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Scale the two columns to equal length before polarizing the spectral bound. -/
theorem abs_pair_U_le (e a b : Triple) :
    |pair (U e) a b| ≤ euclideanNorm e * (euclideanNorm a * euclideanNorm b) := by
  have han : 0 ≤ euclideanNorm a := Real.sqrt_nonneg _
  have hbn : 0 ≤ euclideanNorm b := Real.sqrt_nonneg _
  by_cases ha : euclideanNorm a = 0
  · simp [norm_eq_zero ha, pair, euclideanNorm, TraceQuadSlot.sq]
  by_cases hb : euclideanNorm b = 0
  · simp [norm_eq_zero hb, pair, euclideanNorm, TraceQuadSlot.sq]
  have hp : 0 < euclideanNorm a * euclideanNorm b :=
    mul_pos (lt_of_le_of_ne han (Ne.symm ha)) (lt_of_le_of_ne hbn (Ne.symm hb))
  have h := abs_pair_le_sum e (fun i => euclideanNorm b * a i)
    (fun i => euclideanNorm a * b i)
  rw [pair_scale, mul_comm (euclideanNorm b) (euclideanNorm a), abs_mul,
    abs_of_pos hp, sq_scale, sq_scale, ← euclideanNorm_sq a, ← euclideanNorm_sq b] at h
  apply (mul_le_mul_iff_of_pos_left hp).mp
  calc
    _ ≤ euclideanNorm e *
        (euclideanNorm b ^ 2 * euclideanNorm a ^ 2 +
          euclideanNorm a ^ 2 * euclideanNorm b ^ 2) / 2 := h
    _ = _ := by ring

/-- The pointwise estimate for the weighted mixed term. -/
theorem weighted_cross_sq_le (e a b : Triple) (ha : TraceQuadSlot.sq a ≤ 1 / 2) :
    (2 * pair (U e) a b) ^ 2 ≤ 2 * euclideanNorm e ^ 2 * TraceQuadSlot.sq b := by
  have h := abs_pair_U_le e a b
  have hsq := mul_le_mul h h (abs_nonneg _) ((abs_nonneg _).trans h)
  have hprod : pair (U e) a b ^ 2 ≤ euclideanNorm e ^ 2 * (TraceQuadSlot.sq a * TraceQuadSlot.sq b) := by
    simpa only [← pow_two, sq_abs, mul_pow, euclideanNorm_sq a, euclideanNorm_sq b] using hsq
  have hb : 0 ≤ TraceQuadSlot.sq b := Finset.sum_nonneg fun i _ => sq_nonneg (b i)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hb)
    (sq_nonneg (euclideanNorm e))
  nlinarith only [hprod, hm]

end Bolza.KYBall.MassPointwise
