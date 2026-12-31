/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.Point
import Bolza.PaperSkeleton.IntegratedChart.TwistCylinder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The arclength normalization of the reference twist has the shear
bound used in the KY collar energy estimate. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.ReferenceTwistCalibration

open Real Set
open ThinPartEdgePrimitive (phase)

private theorem length_lt : WPLeaf.bolzaLength < (3.058 : ℝ) := by
  let x := exp 1.529
  have hCube : exp (3 / 2) ^ 2 = exp 1 ^ 3 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul]
    norm_num
  have hPower : (4.4816 : ℝ) ^ 2 < exp (3 / 2) ^ 2 := by
    rw [hCube]
    calc
      _ < (2.71828 : ℝ) ^ 3 := by norm_num
      _ < exp 1 ^ 3 := pow_lt_pow_left₀
        (by linarith only [exp_one_gt_d9]) (by norm_num) (by norm_num)
  have hExp : (4.4816 : ℝ) ≤ exp (3 / 2) := by
    by_contra! h
    exact (not_le_of_gt hPower) (pow_le_pow_left₀ (exp_pos _).le h.le 2)
  have hExpSmall : (1.0145 : ℝ) ^ 2 ≤ exp (0.029 : ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.0145)
      (by linarith only [add_one_le_exp (0.0145 : ℝ)] : (1.0145 : ℝ) ≤ exp 0.0145) 2
    rw [← exp_natCast_mul] at h
    convert h using 1 <;> norm_num
  have hX : (4.612 : ℝ) ≤ x := by
    calc
      _ ≤ 4.4816 * (1.0145 : ℝ) ^ 2 := by norm_num
      _ ≤ exp (3 / 2) * exp 0.029 := mul_le_mul hExp hExpSmall (by norm_num) (exp_pos _).le
      _ = x := by rw [← exp_add]; norm_num [x]
  have hx : 0 < x := exp_pos _
  have hdiff : (4.612 : ℝ) + (4.612 : ℝ)⁻¹ ≤ x + x⁻¹ := by
    have hEq : x + x⁻¹ - (4.612 + (4.612 : ℝ)⁻¹) =
        (x - 4.612) * (x * 4.612 - 1) / (x * 4.612) := by
      field_simp [hx.ne'] <;> ring
    apply sub_nonneg.mp
    rw [hEq]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hX) (by linarith only [hX]))
      (mul_nonneg hx.le (by norm_num))
  have hs : sqrt 2 < (1.4143 : ℝ) := by
    nlinarith [BolzaFN.root_sq, sqrt_nonneg (2 : ℝ)]
  have hc : cosh BolzaFN.a < cosh (1.529 : ℝ) := by
    rw [BolzaFN.cosh_a, BolzaFN.C, cosh_eq, exp_neg]
    change 1 + sqrt 2 < (x + x⁻¹) / 2
    norm_num at hdiff
    linarith only [hs, hdiff]
  have ha := cosh_lt_cosh.mp hc
  rw [abs_of_pos BolzaFN.a_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.529)] at ha
  rw [BolzaFN.length_eq]
  linarith only [ha]

private theorem sinh_width_lower : (0.5925 : ℝ) < sinh (9 / 16) := by
  let x := exp (9 / 16)
  have hx : 0 < x := exp_pos _
  have hPower : (1.755 : ℝ) ^ 16 < x ^ 16 := by
    have hEq : x ^ 16 = exp 1 ^ 9 := by
      unfold x
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      norm_num
    rw [hEq]
    calc
      _ < (2.71828 : ℝ) ^ 9 := by norm_num
      _ < exp 1 ^ 9 := pow_lt_pow_left₀
        (by linarith only [exp_one_gt_d9]) (by norm_num) (by norm_num)
  have hX : (1.755 : ℝ) < x := by
    by_contra! h
    exact (not_le_of_gt hPower) (pow_le_pow_left₀ hx.le h 16)
  have hInv : x⁻¹ ≤ (1.755 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hX.le
  rw [sinh_eq, exp_neg]
  change (0.5925 : ℝ) < (x - x⁻¹) / 2
  norm_num at hInv
  linarith only [hX, hInv]

private def arctanLower (x : ℝ) : ℝ :=
  x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11

private theorem arctanLower_le {x : ℝ} (hx : 0 ≤ x) : arctanLower x ≤ arctan x := by
  let f (t : ℝ) := arctan t - arctanLower t
  have hPow (n : ℕ) (t : ℝ) :
      HasDerivAt (fun y : ℝ => y ^ (n + 1) / (n + 1 : ℕ))
        (t ^ n) t := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert (hasDerivAt_pow (n + 1) t).div_const ((n + 1 : ℕ) : ℝ) using 1
    field_simp [hn] <;> simp only [Nat.add_sub_cancel]
  have hd (t : ℝ) : HasDerivAt f (t ^ 12 / (1 + t ^ 2)) t := by
    have hp := ((((hasDerivAt_id' t).sub (hPow 2 t)).add (hPow 4 t)).sub
      (hPow 6 t)).add (hPow 8 t) |>.sub (hPow 10 t)
    have hf : HasDerivAt f _ t := (hasDerivAt_arctan t).sub hp
    apply hf.congr_deriv
    have hn : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hn] <;> ring
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t _ => by
      rw [(hd t).deriv]
      positivity
  have h := hm self_mem_Ici hx hx
  exact sub_nonneg.mp (by simpa [f, arctanLower] using h)

theorem phase_lower : (0.5348 : ℝ) < phase (9 / 16) := by
  calc
    _ < arctanLower 0.5925 := by norm_num [arctanLower]
    _ ≤ arctan 0.5925 := arctanLower_le (by norm_num)
    _ < phase (9 / 16) := arctan_strictMono sinh_width_lower

/-- The shear coefficient for the exact arclength boundary shift
satisfies the bound used in the twist energy estimate. -/
theorem normalized_shear_bound {ell : ℝ} (hell : 0 ≤ ell) (hL : ell ≤ WPLeaf.bolzaLength)
    (delta : ℝ) : |ell * delta / (2 * phase (9 / 16))| / 2 ≤ 1.43 * |delta| := by
  have hp : 0 < phase (9 / 16) := (by norm_num : (0 : ℝ) < 0.5348).trans phase_lower
  have hd : 0 < 2 * phase (9 / 16) := mul_pos (by norm_num) hp
  have hLen := hL.trans_lt length_lt
  have hCoef : ell ≤ 1.43 * (2 * phase (9 / 16) * 2) := by
    linarith only [hLen, phase_lower]
  rw [abs_div, abs_mul, abs_of_nonneg hell, abs_of_pos hd, div_div]
  apply (div_le_iff₀ (mul_pos hd (by norm_num))).mpr
  calc
    _ ≤ (1.43 * (2 * phase (9 / 16) * 2)) * |delta| := mul_le_mul_of_nonneg_right hCoef (abs_nonneg _)
    _ = _ := by ring

end Bolza.PaperSkeleton.IntegratedChart.ReferenceTwistCalibration

#print axioms Bolza.PaperSkeleton.IntegratedChart.ReferenceTwistCalibration.phase_lower
#print axioms Bolza.PaperSkeleton.IntegratedChart.ReferenceTwistCalibration.normalized_shear_bound
