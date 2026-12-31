/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZShortDensity
import Bolza.S33PsiRoundedComplex

/-! The uniform Euler argument radius and the boxed root on the forward
disk branch. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZGaussGeometry

open Set Complex
open KYNativeZChart (branch length)
open S33PsiRoundedComplex (ComplexBox)

/-- The Gauss argument stays inside the same rational disk throughout
the closed integration square. -/
theorem argument_norm_le {q t : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖branch q t ^ 4‖ ≤ (9 / 125 : ℝ) := by
  have hq₄ : q ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hq.1 hq.2 4
  have ht₂ : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have hLen₂ : length q t ^ 2 = 1 + q ^ 4 * (1 + t ^ 2) := by
    unfold length
    exact Real.sq_sqrt (by positivity)
  have hLen₀ : 0 ≤ length q t := Real.sqrt_nonneg _
  have hProd : q ^ 4 * (1 + t ^ 2) ≤ (1 : ℝ) * 2 :=
    mul_le_mul hq₄ (by linarith only [ht₂]) (by positivity) zero_le_one
  have hLen : length q t ≤ (26 / 15 : ℝ) := by
    apply (sq_le_sq₀ hLen₀ (by norm_num)).mp
    rw [hLen₂]
    linarith only [hProd]
  have hSq : ‖branch q t‖ ^ 2 ≤ (11 / 41 : ℝ) := by
    have h := KYNativeZShortDensity.one_add_branch_norm_sq q t
    have hDiv : 2 * length q t / (1 + length q t) ≤ 1 + (11 / 41 : ℝ) := by
      apply (div_le_iff₀ (by linarith only [hLen₀])).2
      linarith only [hLen]
    linarith only [h, hDiv]
  rw [norm_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hSq 2).trans (by norm_num)

/-- The principal square root used in the actual disk formula can be
evaluated by the existing Cartesian root box. -/
theorem root_contains {Z : ComplexBox} {z : ℂ} (hz : Z.Contains z) (hc : Z.RootChecked) :
    Z.root.Contains (z ^ (2⁻¹ : ℂ)) := by
  have hre : 0 < z.re := (show (0 : ℝ) < (Z.re.lo : ℝ) by exact_mod_cast hc.1).trans_le hz.1.1
  have hn : z ≠ 0 := by
    intro he
    simp [he] at hre
  let r := z ^ (2⁻¹ : ℂ)
  have hSq : r ^ 2 = z := Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  have hr₀ : 0 ≤ r.re := by
    have hExp : r = exp (log z / 2) := by
      unfold r
      rw [Complex.cpow_def_of_ne_zero hn, div_eq_mul_inv]
    have hArg : (log z / 2).im ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      simp only [div_ofNat_im, log_im]
      exact ⟨by linarith [neg_pi_lt_arg z], by linarith [arg_le_pi z]⟩
    rw [hExp, exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc hArg)
  have hReal := congrArg Complex.re hSq
  have hImag := congrArg Complex.im hSq
  change (r ^ 2).re = z.re at hReal
  change (r ^ 2).im = z.im at hImag
  simp only [pow_two, mul_re] at hReal
  simp only [pow_two, mul_im] at hImag
  have hr : 0 < r.re := by
    by_contra! h
    rw [le_antisymm h hr₀, zero_mul] at hReal
    nlinarith only [hReal, hre, sq_nonneg r.im]
  have hNorm : ‖z‖ = r.re ^ 2 + r.im ^ 2 := by
    rw [← hSq, norm_pow, ← normSq_eq_norm_sq, normSq_apply] <;> ring
  have hRealRoot : Real.sqrt ((‖z‖ + z.re) / 2) = r.re := by
    rw [show (‖z‖ + z.re) / 2 = r.re ^ 2 by linarith only [hNorm, hReal],
      Real.sqrt_sq hr₀]
  have hImagRoot : z.im / (2 * r.re) = r.im := by
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hr.ne')).2
    nlinarith only [hImag]
  simpa only [hRealRoot, hImagRoot] using ComplexBox.contains_root hz hc

end Bolza.KYBall.KYNativeZGaussGeometry

#print axioms Bolza.KYBall.KYNativeZGaussGeometry.argument_norm_le
#print axioms Bolza.KYBall.KYNativeZGaussGeometry.root_contains
