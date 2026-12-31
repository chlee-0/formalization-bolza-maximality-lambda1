/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseRoots
import Bolza.KYBall.KYNativeZChart

/-! Holomorphic continuation of the forward branch and disk coordinate
in one variable, with explicit Euler argument bounds on the chosen set. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseDisk

open Complex Set
open KYInverseSchwarzRows (lowerEuler upperEuler)
open ThinPartVertexEulerIntegral (euler_analytic_halfplane)

def root (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

def radicand (q t : ℂ) : ℂ := 1 + q ^ 4 * (1 + t ^ 2)

def branchC (q t : ℂ) : ℂ :=
  q ^ 2 / (1 + root (radicand q t)) * (1 + I * t)

def diskC (c : ℝ) (q t : ℂ) : ℂ :=
  q * root (1 + I * t) / ((Real.sqrt c : ℂ) * root (1 + root (radicand q t))) *
    (upperEuler (branchC q t ^ 4) / lowerEuler (branchC q t ^ 4))

private theorem root_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (root z).re := by
  have hNe : z ≠ 0 := by
    intro h
    rw [h, zero_re] at hz
    exact (lt_irrefl 0) hz
  have hNonneg : 0 ≤ (root z).re := by
    have hExp : root z = exp (log z / 2) := by
      unfold root
      rw [Complex.cpow_def_of_ne_zero hNe, div_eq_mul_inv]
    rw [hExp, exp_re]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    simp only [div_ofNat_im, log_im]
    exact ⟨by linarith [neg_pi_lt_arg z], by linarith [arg_le_pi z]⟩
  have hSquare : root z ^ 2 = z := Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  have h := congrArg Complex.re hSquare
  rw [pow_two, mul_re] at h
  by_contra! hNonpos
  rw [le_antisymm hNonpos hNonneg, zero_mul] at h
  nlinarith only [h, hz, sq_nonneg (root z).im]

private theorem analyticAt_root {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w)
    (hRe : 0 < (f w).re) : AnalyticAt ℂ (fun z => root (f z)) w :=
  hf.cpow analyticAt_const (Complex.mem_slitPlane_iff.mpr (Or.inl hRe))

private theorem add_root_re_pos {z : ℂ} (h : 0 < z.re) : 0 < (1 + root z).re := by
  rw [add_re, one_re]
  linarith only [root_re_pos h]

private theorem ne_zero_of_re_pos {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  intro he
  rw [he, zero_re] at h
  exact (lt_irrefl 0) h

theorem branch_analyticOnNhd {S : Set ℂ} {Q T : ℂ → ℂ}
    (hQ : AnalyticOnNhd ℂ Q S) (hT : AnalyticOnNhd ℂ T S)
    (hRad : ∀ z ∈ S, 0 < (radicand (Q z) (T z)).re) :
    AnalyticOnNhd ℂ (fun z => branchC (Q z) (T z)) S := by
  intro z hz
  have hR : AnalyticAt ℂ (fun w => radicand (Q w) (T w)) z := by
    unfold radicand
    exact analyticAt_const.add (((hQ z hz).pow 4).mul (analyticAt_const.add ((hT z hz).pow 2)))
  have hRoot := analyticAt_root hR (hRad z hz)
  unfold branchC
  exact (((hQ z hz).pow 2).div (analyticAt_const.add hRoot)
    (ne_zero_of_re_pos (add_root_re_pos (hRad z hz)))).mul
    (analyticAt_const.add (analyticAt_const.mul (hT z hz)))

theorem disk_analyticOnNhd {S : Set ℂ} {Q T : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hQ : AnalyticOnNhd ℂ Q S) (hT : AnalyticOnNhd ℂ T S)
    (hRad : ∀ z ∈ S, 0 < (radicand (Q z) (T z)).re)
    (hTRe : ∀ z ∈ S, 0 < (1 + I * T z).re)
    (hW : ∀ z ∈ S, (branchC (Q z) (T z) ^ 4).re < 1)
    (hH : ∀ z ∈ S, lowerEuler (branchC (Q z) (T z) ^ 4) ≠ 0) :
    AnalyticOnNhd ℂ (fun z => diskC c (Q z) (T z)) S := by
  intro z hz
  let W (w : ℂ) := branchC (Q w) (T w) ^ 4
  have hAw : AnalyticAt ℂ W z := ((branch_analyticOnNhd hQ hT hRad) z hz).pow 4
  have hR : AnalyticAt ℂ (fun w => radicand (Q w) (T w)) z := by
    unfold radicand
    exact analyticAt_const.add (((hQ z hz).pow 4).mul (analyticAt_const.add ((hT z hz).pow 2)))
  have hD : AnalyticAt ℂ (fun w => root (1 + root (radicand (Q w) (T w)))) z :=
    analyticAt_root (analyticAt_const.add (analyticAt_root hR (hRad z hz)))
      (add_root_re_pos (hRad z hz))
  have hA : AnalyticAt ℂ (fun w => root (1 + I * T w)) z :=
    analyticAt_root (analyticAt_const.add (analyticAt_const.mul (hT z hz))) (hTRe z hz)
  have hLower : AnalyticAt ℂ lowerEuler (W z) :=
    euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8) (by norm_num) (by norm_num) (by norm_num)
      (W z) (hW z hz)
  have hUpper : AnalyticAt ℂ upperEuler (W z) :=
    euler_analytic_halfplane (1 / 4) (3 / 8) (9 / 8) (by norm_num) (by norm_num) (by norm_num)
      (W z) (hW z hz)
  unfold diskC
  exact (((hQ z hz).mul hA).div (analyticAt_const.mul hD)
    (mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne')
      (ne_zero_of_re_pos (root_re_pos (add_root_re_pos (hRad z hz)))))).mul
    ((hUpper.comp hAw).div (hLower.comp hAw) (hH z hz))

end Bolza.KYBall.KYNativeZEllipseDisk

#print axioms Bolza.KYBall.KYNativeZEllipseDisk.branch_analyticOnNhd
#print axioms Bolza.KYBall.KYNativeZEllipseDisk.disk_analyticOnNhd
