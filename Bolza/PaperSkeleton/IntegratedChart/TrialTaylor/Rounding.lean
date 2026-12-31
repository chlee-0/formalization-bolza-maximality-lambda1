/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! The exact Euclidean divisions and fixed-point radii used in the trial engine. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rounding

theorem fl (a : ℤ) {d : ℕ} (h : 0 < d) : |(a : ℝ) / d - ((a / (d : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have p : (0 : ℝ) < d := by exact_mod_cast h
  have a1 : (a / (d : ℤ)) * d ≤ a := Int.ediv_mul_le _ (by exact_mod_cast h.ne')
  have a2 : a < (a / (d : ℤ) + 1) * d := Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast h)
  have b1 : ((a / (d : ℤ) : ℤ) : ℝ) * d ≤ a := by exact_mod_cast a1
  have b2 : (a : ℝ) < ((a / (d : ℤ) : ℤ) + 1) * d := by exact_mod_cast a2
  have c1 := (le_div_iff₀ p).2 b1; have c2 := (div_lt_iff₀ p).2 b2
  rw [abs_le]; constructor <;> linarith

theorem near_mul {a b A B ea eb Ma Mb : ℝ} (h : |2 ^ 60 * a - A| ≤ ea) (h' : |2 ^ 60 * b - B| ≤ eb) (hA : |a| ≤ Ma) (hB : |b| ≤ Mb) : |2 ^ 120 * (a * b) - A * B| ≤ 2 ^ 60 * (Ma * eb + Mb * ea) + ea * eb := by
  rw [show 2 ^ 120 * (a * b) - A * B = 2 ^ 60 * (a * (2 ^ 60 * b - B)) + 2 ^ 60 * (b * (2 ^ 60 * a - A)) - (2 ^ 60 * a - A) * (2 ^ 60 * b - B) by ring]
  have m1 : |a * (2 ^ 60 * b - B)| ≤ Ma * eb := by
    rw [abs_mul]
    exact mul_le_mul hA h' (abs_nonneg _) ((abs_nonneg _).trans hA)
  have m2 : |b * (2 ^ 60 * a - A)| ≤ Mb * ea := by
    rw [abs_mul]
    exact mul_le_mul hB h (abs_nonneg _) ((abs_nonneg _).trans hB)
  have m3 : |(2 ^ 60 * a - A) * (2 ^ 60 * b - B)| ≤ ea * eb := by
    rw [abs_mul]
    exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [abs_le] at *; constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2]
theorem near_dv {a : ℝ} {A : ℤ} {k : ℕ} {e : ℝ} (h : |2 ^ 40 * a * 2 ^ k - A| ≤ e * 2 ^ k) : |2 ^ 40 * a - ((A / 2 ^ k : ℤ) : ℝ)| ≤ e + 1 := by
  have f := fl A (d := 2 ^ k) (by positivity); rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at f
  have P : (0 : ℝ) < 2 ^ k := by positivity
  have : |2 ^ 40 * a - A / 2 ^ k| ≤ e := by rw [show 2 ^ 40 * a - A / 2 ^ k = (2 ^ 40 * a * 2 ^ k - A) / 2 ^ k by field_simp, abs_div, abs_of_pos P, div_le_iff₀ P]; exact h
  rw [abs_le] at *; constructor <;> linarith [f.1, f.2, this.1, this.2]
/-- a weighted value; the error of the weight dominates -/
theorem wgt_ok {W x : ℝ} {w t : ℤ} (hw : |2 ^ 60 * W - w| ≤ 2097152) (W0 : |W| ≤ 1) (hx : |2 ^ 60 * x - t| ≤ 4) (x0 : |x| ≤ 4) : |2 ^ 60 * (W * x) - ((w * t / 2 ^ 60 : ℤ) : ℝ)| ≤ 8388672 := by
  have a := near_mul hw hx W0 x0
  have f := fl (w * t) (d := 2 ^ 60) (by positivity); rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at f
  generalize w * t / 2 ^ 60 = z at f ⊢; push_cast at f
  rw [abs_le] at *; constructor <;> linarith [f.1, f.2, a.1, a.2]
theorem wgl_ok {W x : ℝ} {w t : ℤ} (hw : |2 ^ 60 * W - w| ≤ 2097152) (W0 : |W| ≤ 1) (hx : |2 ^ 60 * x - t| ≤ 4) (x0 : |x| ≤ 4) : |2 ^ 60 * (-(383818 / 100000) * (W * x)) - ((-383818 * (w * t) / (100000 * 2 ^ 60) : ℤ) : ℝ)| ≤ 32197120 := by
  have a := near_mul hw hx W0 x0
  have f := fl (-383818 * (w * t)) (d := 100000 * 2 ^ 60) (by positivity); rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at f
  generalize -383818 * (w * t) / (100000 * 2 ^ 60) = z at f ⊢; push_cast at f
  rw [abs_le] at *; constructor <;> linarith [f.1, f.2, a.1, a.2]

private theorem rescale_product (v : ℝ) :
    2 ^ 40 * v * 2 ^ 80 = 2 ^ 120 * v := by
  rw [mul_right_comm ((2 : ℝ) ^ 40) v ((2 : ℝ) ^ 80), ← pow_add] <;> rfl

theorem pr_ok {X x E : ℝ} {Z t : ℤ} (k : ℕ) (hE : 2 ^ 60 * (16 * 4 + 4 * E) + E * 4 ≤ (k : ℝ) * 2 ^ 80) (hX : |2 ^ 60 * X - Z| ≤ E) (X0 : |X| ≤ 16) (hx : |2 ^ 60 * x - t| ≤ 4) (x0 : |x| ≤ 4) :
    |2 ^ 40 * (X * x) - ((Z * t / 2 ^ 80 : ℤ) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_add, Nat.cast_one]
  apply near_dv (a := X * x) (A := Z * t) (k := 80) (e := (k : ℝ))
  rw [rescale_product, Int.cast_mul]
  exact (near_mul hX hx X0 x0).trans hE

theorem pr2_ok {X x Y y : ℝ} {Z t Z' t' : ℤ} (hX : |2 ^ 60 * X - Z| ≤ 8388672) (X0 : |X| ≤ 16) (hx : |2 ^ 60 * x - t| ≤ 4) (x0 : |x| ≤ 4) (hY : |2 ^ 60 * Y - Z'| ≤ 8388672) (Y0 : |Y| ≤ 16) (hy : |2 ^ 60 * y - t'| ≤ 4) (y0 : |y| ≤ 4) :
    |2 ^ 40 * (X * y + Y * x) - (((Z * t' + Z' * t) / 2 ^ 80 : ℤ) : ℝ)| ≤ ((66 : ℕ) : ℝ) := by
  have a := near_mul hX hy X0 y0
  have b := near_mul hY hx Y0 x0
  refine (near_dv (a := X * y + Y * x) (A := Z * t' + Z' * t)
    (k := 80) (e := 65) ?_).trans (by norm_num)
  rw [rescale_product, Int.cast_add, Int.cast_mul, Int.cast_mul, mul_add,
    add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans (by norm_num))

/-- The integer weight for the density error must carry the weight radius. -/
theorem weight_error_upper {W : ℝ} {w : ℤ} (hW : |2 ^ 60 * W - w| ≤ 2097152)
    (e : ℕ) : W * ((e : ℝ) / 2 ^ 40) ≤
      ((e * (w.toNat + 2097152) : ℕ) : ℝ) / 2 ^ 100 := by
  have hCast : (w : ℝ) ≤ (w.toNat : ℕ) := by exact_mod_cast Int.self_le_toNat w
  have hSide := (abs_le.mp hW).2
  have hUpper : 2 ^ 60 * W ≤ ((w.toNat + 2097152 : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    norm_num only [Nat.cast_ofNat]
    linarith only [hCast, hSide]
  rw [le_div_iff₀ (by positivity), Nat.cast_mul]
  calc
    W * ((e : ℝ) / 2 ^ 40) * 2 ^ 100 = e * (2 ^ 60 * W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hUpper (Nat.cast_nonneg _)

theorem derivative_product_ok {X x : ℝ} {Z t : ℤ}
    (hX : |2 ^ 60 * X - Z| ≤ 8388672) (hX16 : |X| ≤ 16)
    (hx : |2 ^ 60 * x - t| ≤ 4) (hx4 : |x| ≤ 4) :
    |2 ^ 40 * (X * x) - ((Z * t / 2 ^ 80 : ℤ) : ℝ)| ≤ 34 := by
  have h := pr_ok 33 (by norm_num) hX hX16 hx hx4
  norm_num at h ⊢
  exact h

theorem mass_product_ok {F x : ℝ} {z t : ℤ}
    (hF : |2 ^ 60 * F - z| ≤ 32197120) (hF16 : |F| ≤ 16)
    (hx : |2 ^ 60 * x - t| ≤ 4) (hx4 : |x| ≤ 4) :
    |2 ^ 40 * (F * x) - ((z * t / 2 ^ 80 : ℤ) : ℝ)| ≤ 124 := by
  have h := pr_ok 123 (by norm_num) hF hF16 hx hx4
  norm_num at h ⊢
  exact h

theorem mean_product_ok {W x : ℝ} {w t : ℤ}
    (hW : |2 ^ 60 * W - w| ≤ 2097152) (hW1 : |W| ≤ 1)
    (hx : |2 ^ 60 * x - t| ≤ 4) (hx4 : |x| ≤ 4) :
    |2 ^ 40 * (W * x) - ((w * t / 2 ^ 80 : ℤ) : ℝ)| ≤ 10 := by
  have h := pr_ok 9 (by norm_num) hW (hW1.trans (by norm_num)) hx hx4
  norm_num at h ⊢
  exact h

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Rounding
