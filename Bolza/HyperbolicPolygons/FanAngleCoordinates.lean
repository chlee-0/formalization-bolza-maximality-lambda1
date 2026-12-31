/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartTriangleDirections

@[expose] public section
noncomputable section

namespace Bolza.HyperbolicPolygons.FanAngleCoordinates
open scoped UpperHalfPlane
open Real ThinPartTriangleDirections
open ThinPartTriangleSquare (determinant)

theorem determinant_sin (x p q : ℍ) :
    determinant x p q =
      (2 * x.im * (scale x p 0 * scale x q 0)) * sin (angle x q 0 - angle x p 0) := by
  have he := endpoint_determinant x p q
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  rw [velocity_direction x p 0 h0, velocity_direction x q 0 h0] at he
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, direction] at he
  have hp : 0 < 2 * x.im := mul_pos (by norm_num) x.im_pos
  have he' := (eq_div_iff (ne_of_gt hp)).mp he
  rw [sin_sub]
  linear_combination -he'

theorem direction_factor_pos {x p q : ℍ} (hp : x ≠ p) (hq : x ≠ q) :
    0 < 2 * x.im * (scale x p 0 * scale x q 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  exact mul_pos (mul_pos (by norm_num) x.im_pos)
    (mul_pos (scale_pos x p hp 0 h0) (scale_pos x q hq 0 h0))

theorem oriented_sin_nonneg {x p q : ℍ} {e : ℝ} (hp : x ≠ p) (hq : x ≠ q)
    (he : 0 ≤ e * determinant x p q) : 0 ≤ e * sin (angle x q 0 - angle x p 0) := by
  rw [determinant_sin, mul_left_comm e] at he
  exact (mul_nonneg_iff_of_pos_left (direction_factor_pos hp hq)).mp he

theorem oriented_sin_pos {x p q : ℍ} {e : ℝ} (hp : x ≠ p) (hq : x ≠ q)
    (he : 0 < e * determinant x p q) : 0 < e * sin (angle x q 0 - angle x p 0) := by
  rw [determinant_sin, mul_left_comm e] at he
  exact (mul_pos_iff_of_pos_left (direction_factor_pos hp hq)).mp he

def turnSign (e : ℝ) : ℝ := if 0 ≤ e then 1 else -1

theorem turnSign_sq (e : ℝ) : turnSign e ^ 2 = 1 := by
  unfold turnSign
  split <;> norm_num

theorem turnSign_mul_pos {e : ℝ} (he : e ≠ 0) : 0 < e * turnSign e := by
  unfold turnSign
  split_ifs with h
  · simpa using (lt_of_le_of_ne h (Ne.symm he))
  · simpa using neg_pos.mpr (lt_of_not_ge h)

theorem relative_cos (x a t : ℍ) :
    cos (corner x a t) = cos (angle x t 0 - angle x a 0) := by
  rw [corner_cos, outgoing_pairing,
    show angle x a 0 - angle x t 0 = -(angle x t 0 - angle x a 0) by ring, cos_neg]

/-- On one directed half-circle at the first ray, the sine of the lifted
relative angle has the prescribed sign times the sine of the metric angle. -/
theorem relative_sin {x a t : ℍ} {e : ℝ} (he : e ≠ 0) (ha : x ≠ a) (ht : x ≠ t)
    (hdet : 0 ≤ e * determinant x a t) :
    sin (angle x t 0 - angle x a 0) = turnSign e * sin (corner x a t) := by
  let d := angle x t 0 - angle x a 0
  let θ := corner x a t
  have hsign := turnSign_sq e
  have hmul : 0 ≤ (e * turnSign e) * (turnSign e * sin d) := by
    have hprod : (e * turnSign e) * (turnSign e * sin d) = e * sin d := by
      linear_combination (e * sin d) * hsign
    rw [hprod]
    exact oriented_sin_nonneg ha ht hdet
  have hds := (mul_nonneg_iff_of_pos_left (turnSign_mul_pos he)).mp hmul
  have hθ : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have hcos : cos θ = cos d := relative_cos x a t
  have hsq : (turnSign e * sin d)^2 = (sin θ)^2 := by
    rw [mul_pow, hsign, one_mul]
    have hd := sin_sq_add_cos_sq d
    rw [← hcos] at hd
    nlinarith only [hd, sin_sq_add_cos_sq θ]
  have hs := (sq_eq_sq₀ hds hθ).mp hsq
  change sin d = turnSign e * sin θ
  linear_combination turnSign e * hs - sin d * hsign

theorem relative_difference_sin {x a t s : ℍ} {e : ℝ} (he : e ≠ 0)
    (ha : x ≠ a) (ht : x ≠ t) (hs : x ≠ s)
    (hat : 0 ≤ e * determinant x a t) (has : 0 ≤ e * determinant x a s) :
    sin (angle x s 0 - angle x t 0) =
      turnSign e * sin (corner x a s - corner x a t) := by
  rw [show angle x s 0 - angle x t 0 =
        (angle x s 0 - angle x a 0) - (angle x t 0 - angle x a 0) by ring,
    sin_sub, relative_sin he ha hs has, relative_sin he ha ht hat,
    ← relative_cos x a t, ← relative_cos x a s, sin_sub]
  ring

theorem relative_difference_cos {x a t s : ℍ} {e : ℝ} (he : e ≠ 0)
    (ha : x ≠ a) (ht : x ≠ t) (hs : x ≠ s)
    (hat : 0 ≤ e * determinant x a t) (has : 0 ≤ e * determinant x a s) :
    cos (angle x s 0 - angle x t 0) = cos (corner x a s - corner x a t) := by
  rw [show angle x s 0 - angle x t 0 =
        (angle x s 0 - angle x a 0) - (angle x t 0 - angle x a 0) by ring,
    cos_sub, relative_sin he ha hs has, relative_sin he ha ht hat,
    ← relative_cos x a t, ← relative_cos x a s, cos_sub]
  linear_combination (sin (corner x a s) * sin (corner x a t)) * turnSign_sq e

/-- For successive rays in the same oriented half-circle, the native metric
angle is the increase of their angles from the initial ray. -/
theorem corner_eq_increase {x a t s : ℍ} {e : ℝ}
    (ha : x ≠ a) (ht : x ≠ t) (hs : x ≠ s)
    (hat : 0 ≤ e * determinant x a t) (has : 0 ≤ e * determinant x a s)
    (hts : 0 < e * determinant x t s) :
    corner x t s = corner x a s - corner x a t := by
  have he : e ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt hts)).1
  have hsin := oriented_sin_pos ht hs hts
  rw [relative_difference_sin he ha ht hs hat has, ← mul_assoc] at hsin
  have hd := (mul_pos_iff_of_pos_left (turnSign_mul_pos he)).mp hsin
  have h₁ : 0 ≤ corner x a t := arccos_nonneg _
  have h₂ : 0 ≤ corner x a s := arccos_nonneg _
  have h₃ : corner x a t ≤ π := arccos_le_pi _
  have h₄ : corner x a s ≤ π := arccos_le_pi _
  have hlo : 0 ≤ corner x a s - corner x a t := by
    by_contra! hn
    exact (not_lt_of_ge (sin_nonpos_of_nonpos_of_neg_pi_le hn.le (by linarith))) hd
  have hhi : corner x a s - corner x a t ≤ π := by linarith
  have hc := congrArg arccos (relative_difference_cos he ha ht hs hat has)
  rw [arccos_cos hlo hhi] at hc
  rw [corner, outgoing_pairing,
    show angle x t 0 - angle x s 0 = -(angle x s 0 - angle x t 0) by ring, cos_neg]
  exact hc

end Bolza.HyperbolicPolygons.FanAngleCoordinates
