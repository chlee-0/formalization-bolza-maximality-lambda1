/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact two-cuff distance calculations. The geometric use of the formula
requires actual paths in the hexagons, with both arclength origins at the
feet of the same common perpendicular. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN

open Real

/-- Cosh of the common perpendicular in the equilateral pants. -/
def D : ℝ := 1 + Real.sqrt 2 / 2
def P : ℝ := (D + 1) / 2
def Q : ℝ := (D - 1) / 2
theorem D_gt : 1 < D := by unfold D; linarith [root_bounds.1]
theorem D_pos : 0 < D := lt_trans zero_lt_one D_gt
theorem P_pos : 0 < P := by unfold P; linarith [D_gt]
theorem Q_pos : 0 < Q := by unfold Q; linarith [D_gt]

/-- Specialization of the right-angled hexagon formula. -/
theorem seam_of_hexagon {d : ℝ}
    (hd : cosh d * (sinh a) ^ 2 = cosh a + cosh a * cosh a) : cosh d = D := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (sinh_pos_iff.mpr a_pos).ne')
  rw [hd, sinh_sq, cosh_a, C, D]
  linear_combination (- (Real.sqrt 2 / 2 + 1)) * root_sq

/-- Cosh of the joining length in the development across the common seam. -/
def F (r s : ℝ) : ℝ := D * cosh r * cosh s + sinh r * sinh s

/-- Lorentz product of (cosh r, 0, sinh r) with
(cosh d cosh s, sinh d cosh s, -sinh s). -/
theorem lorentz {d : ℝ} (hd : cosh d = D) (r s : ℝ) :
    cosh r * (cosh d * cosh s) - 0 * (sinh d * cosh s) -
      sinh r * (-sinh s) = F r s := by
  rw [hd, F]
  ring

theorem F_swap (r s : ℝ) : F r s = F s r := by unfold F; ring
theorem F_neg (r s : ℝ) : F (-r) (-s) = F r s := by
  simp only [F, cosh_neg, sinh_neg, neg_mul_neg]

theorem F_decomp (r s : ℝ) : F r s = P * cosh (r + s) + Q * cosh (r - s) := by
  rw [cosh_add, cosh_sub]
  unfold P Q F
  ring

theorem F_x : F x x = C := by
  rw [F_decomp, ← two_mul, cosh_two_x, sub_self, cosh_zero]
  unfold P Q D T C
  nlinarith only [root_sq]

theorem sinh_product : sinh a * sinh (2 * x) = (12 + 4 * Real.sqrt 2) / 7 := by
  have ha := sinh_pos_iff.mpr a_pos
  have hx := sinh_pos_iff.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) x_pos)
  apply (sq_eq_sq₀ (mul_pos ha hx).le (by positivity)).mp
  rw [mul_pow, sinh_sq, sinh_sq, cosh_a, cosh_two_x, C, T]
  linear_combination ((16 * (Real.sqrt 2)^2 + 72 * Real.sqrt 2 + 72) / 49) * root_sq

theorem cosh_complement : cosh (a - 2 * x) = (1 + 5 * Real.sqrt 2) / 7 := by
  rw [cosh_sub, sinh_product, cosh_a, cosh_two_x, C, T]
  nlinarith only [root_sq]

theorem shifted_x : P * cosh (a - 2 * x) + Q * cosh a = C := by
  rw [cosh_complement, cosh_a]
  unfold P Q D C
  nlinarith only [root_sq]

theorem cosh_half_sq : cosh (a / 2) ^ 2 = D := by
  have hh := cosh_a
  rw [show a = 2 * (a / 2) by ring, cosh_two_mul, sinh_sq, C] at hh
  unfold D
  linarith

theorem cosh_small {v : ℝ} (hv : 0 ≤ v) (h : v ≤ a / 2) : cosh v < 4 / 3 := by
  have hle := cosh_strictMonoOn.monotoneOn hv (half_pos a_pos).le h
  have hs := cosh_half_sq
  unfold D at hs
  nlinarith [root_bounds.2]

/-- If 0 ≤ u ≤ v ≤ a/2 then opposite-signed offsets are too close. -/
theorem opposite_ordered {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ a / 2) :
    F u (-v) < C := by
  have hcv := cosh_small (hu.trans huv) hv
  have hd : D < 7 / 4 := by unfold D; linarith [root_bounds.2]
  have hprod : (D - 1) * cosh v < 1 := by
    nlinarith only [mul_lt_mul_of_pos_right (show D - 1 < 3 / 4 by linarith)
      (cosh_pos v), hcv]
  have hsum : cosh u + cosh (v - u) - 1 ≤ cosh v := by
    have hh := cosh_add u (v - u)
    rw [show u + (v - u) = v by ring] at hh
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr (one_le_cosh u))
      (sub_nonneg.mpr (one_le_cosh (v - u))),
      mul_nonneg (sinh_nonneg_iff.mpr hu) (sinh_nonneg_iff.mpr (sub_nonneg.mpr huv))]
  calc
    F u (-v) = (D - 1) * cosh v * cosh u + cosh (v - u) := by
      rw [F, cosh_neg, sinh_neg, cosh_sub]
      ring
    _ ≤ D * cosh v := by
      nlinarith only [hsum, mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hprod.le) (sub_nonneg.mpr (one_le_cosh u))]
    _ < 7 / 3 := by nlinarith only [mul_lt_mul_of_pos_right hd (cosh_pos v), hcv]
    _ < C := by unfold C; linarith [root_bounds.1]

theorem opposite {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ≤ a / 2)
    (k : v ≤ a / 2) : F u (-v) < C := by
  rcases le_total u v with hle | hle
  · exact opposite_ordered hu hle k
  · have he : F u (-v) = F v (-u) := by
      rw [F_swap, ← F_neg (-v) u, neg_neg]
    rw [he]
    exact opposite_ordered hv hle h

end Bolza.PaperSkeleton.BolzaFN
