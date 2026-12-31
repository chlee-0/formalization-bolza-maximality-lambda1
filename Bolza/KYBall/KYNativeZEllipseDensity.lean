/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseTrace
import Bolza.KYBall.KYNativeZArea

/-! The complex continuation of the 96-copy area density in the forward
square. The two square roots in each pair carry their own branches. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseDensity

open Complex Set
open scoped ComplexConjugate
open KYNativeZEllipseDisk (root radicand branchC diskC)
open KYNativeZChart (branch length disk)
open KYInverseSchwarzRows (lowerEuler)

def densityC (c : ℝ) (q t : ℂ) : ℂ :=
  let n := root (radicand q t)
  let w := branchC q t ^ 4
  let ws := branchC q (-t) ^ 4
  let x := diskC c q t * diskC c q (-t)
  192 * q / ((c : ℂ) * (root (1 + I * t) * root (1 - I * t)) * n * (1 + n) *
    (root (1 - w) * root (1 - ws)) *
    (lowerEuler w * lowerEuler ws * (1 - x)) ^ 2)

private theorem root_pair {z : ℂ} (hz : 0 < z.re) :
    root z * root (conj z) = (‖z‖ : ℂ) := by
  have hSlit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz)
  have hConj : root (conj z) = conj (root z) := by
    unfold root
    simpa only [map_inv₀, map_ofNat] using conj_cpow z (2⁻¹ : ℂ) (slitPlane_arg_ne_pi hSlit)
  have hSq : root z ^ 2 = z := cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  rw [hConj, mul_conj, normSq_eq_norm_sq, ← norm_pow, hSq]

private theorem radicand_real (q t : ℝ) :
    root (radicand (q : ℂ) (t : ℂ)) = (length q t : ℂ) := by
  have h : radicand (q : ℂ) (t : ℂ) = ((1 + q ^ 4 * (1 + t ^ 2) : ℝ) : ℂ) := by
    unfold radicand
    push_cast
    rfl
  rw [h, length, root, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  congr 1
  norm_num

private theorem branch_partner (q t : ℝ) :
    branchC (q : ℂ) (-(t : ℂ)) = conj (branch q t) := by
  rw [← Complex.ofReal_neg, KYNativeZEllipseTrace.branch_real,
    KYNativeZChart.branch_eq, KYNativeZChart.branch_eq]
  have hLen : length q (-t) = length q t := by simp only [length, neg_sq]
  rw [hLen]
  simp [map_mul, map_add, Complex.conj_I] <;> ring

theorem density_real {c q t : ℝ} (hc : 0 ≤ c) (hq : q ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    densityC c (q : ℂ) (t : ℂ) = ((96 * KYNativeZArea.density c q t : ℝ) : ℂ) := by
  have hRe := KYNativeZShortDensity.branch_fourth_re_lt_one hq ht
  have hRootA : root (1 + I * (t : ℂ)) * root (1 - I * (t : ℂ)) =
      (Real.sqrt (1 + t ^ 2) : ℂ) := by
    have hC : conj (1 + I * (t : ℂ)) = 1 - I * (t : ℂ) := by
      simp [Complex.conj_I] <;> ring
    have hN : ‖1 + I * (t : ℂ)‖ = Real.sqrt (1 + t ^ 2) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [← normSq_eq_norm_sq, Real.sq_sqrt (by positivity), normSq_apply]
      simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
        one_re, one_im, one_mul, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      ring
    rw [← hC, root_pair (by simp), hN]
  have hRootW : root (1 - branch q t ^ 4) * root (1 - (conj (branch q t)) ^ 4) =
      (‖1 - branch q t ^ 4‖ : ℂ) := by
    have hConj : 1 - (conj (branch q t)) ^ 4 = conj (1 - branch q t ^ 4) := by
      simp only [map_sub, map_one, map_pow]
    rw [hConj]
    exact root_pair (by simpa only [sub_re, one_re] using sub_pos.mpr hRe)
  have hEuler : lowerEuler ((conj (branch q t)) ^ 4) = conj (lowerEuler (branch q t ^ 4)) := by
    rw [← map_pow]
    exact NativeChamberSchwarzPairedDensity.euler_conj _ _ _ (by norm_num) (by norm_num) _ hRe
  simp only [densityC, radicand_real, KYNativeZEllipseTrace.branch_real, branch_partner,
    KYNativeZEllipseTrace.disk_real hc, KYNativeZEllipseTrace.disk_partner hc hq ht,
    hRootA, hRootW, hEuler, mul_conj, normSq_eq_norm_sq]
  push_cast [KYNativeZArea.density]
  ring

end Bolza.KYBall.KYNativeZEllipseDensity

#print axioms Bolza.KYBall.KYNativeZEllipseDensity.density_real
