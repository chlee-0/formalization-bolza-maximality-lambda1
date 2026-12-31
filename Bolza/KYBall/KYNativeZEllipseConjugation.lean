/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZEllipseDensity

/-! Conjugation exchanges the two complex branches used in the frontier bounds. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseConjugation

open Complex
open scoped ComplexConjugate
open KYNativeZEllipseDisk (root radicand branchC diskC)
open KYNativeZEllipseDensity (densityC)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open private add_root_re_pos from Bolza.KYBall.KYNativeZEllipseDisk

private theorem root_conj {z : ℂ} (hz : 0 < z.re) : root (conj z) = conj (root z) := by
  have hs := slitPlane_arg_ne_pi (mem_slitPlane_iff.mpr (Or.inl hz))
  simpa only [root, map_inv₀, map_ofNat] using conj_cpow z (2⁻¹ : ℂ) hs

private theorem radicand_conj (q t : ℂ) :
    radicand (conj q) (-conj t) = conj (radicand q t) := by
  simp only [radicand, neg_sq, map_add, map_one, map_mul, map_pow]

private theorem linear_conj (t : ℂ) : 1 + I * -conj t = conj (1 + I * t) := by
  simp only [map_add, map_one, map_mul, conj_I, neg_mul, mul_neg]

theorem branch_partner {q t : ℂ} (hRad : 0 < (radicand q t).re) :
    branchC (conj q) (-conj t) = conj (branchC q t) := by
  unfold branchC
  rw [radicand_conj, root_conj hRad, linear_conj]
  simp only [map_mul, map_div₀, map_pow, map_add, map_one]

private theorem lower_conj {z : ℂ} (hz : z.re < 1) :
    lowerEuler (conj z) = conj (lowerEuler z) :=
  NativeChamberSchwarzPairedDensity.euler_conj _ _ _ (by norm_num) (by norm_num) z hz

private theorem upper_conj {z : ℂ} (hz : z.re < 1) :
    upperEuler (conj z) = conj (upperEuler z) :=
  NativeChamberSchwarzPairedDensity.euler_conj _ _ _ (by norm_num) (by norm_num) z hz

theorem disk_partner (c : ℝ) {q t : ℂ} (hRad : 0 < (radicand q t).re)
    (hLinear : 0 < (1 + I * t).re) (hEuler : (branchC q t ^ 4).re < 1) :
    diskC c (conj q) (-conj t) = conj (diskC c q t) := by
  have hOuter : root (1 + root (radicand (conj q) (-conj t))) =
      conj (root (1 + root (radicand q t))) := by
    rw [radicand_conj, root_conj hRad]
    have hAdd : 1 + conj (root (radicand q t)) = conj (1 + root (radicand q t)) := by simp
    rw [hAdd, root_conj (add_root_re_pos hRad)]
  have hW : branchC (conj q) (-conj t) ^ 4 = conj (branchC q t ^ 4) := by
    rw [branch_partner hRad, map_pow]
  simp only [diskC, hOuter, linear_conj, root_conj hLinear, hW, lower_conj hEuler,
    upper_conj hEuler, map_mul, map_div₀, conj_ofReal]

theorem density_conj (c : ℝ) {q t : ℂ} (hRad : 0 < (radicand q t).re)
    (hPlus : 0 < (1 + I * t).re) (hMinus : 0 < (1 - I * t).re)
    (hW : (branchC q t ^ 4).re < 1) (hWs : (branchC q (-t) ^ 4).re < 1) :
    densityC c (conj q) (conj t) = conj (densityC c q t) := by
  have hRad' : 0 < (radicand q (-t)).re := by simpa only [radicand, neg_sq] using hRad
  have hLinear' : 0 < (1 + I * -t).re := by simpa only [mul_neg, ← sub_eq_add_neg] using hMinus
  have hRadC : radicand (conj q) (conj t) = conj (radicand q t) := by
    simpa only [radicand, neg_sq] using radicand_conj q t
  have hPlusC : 1 + I * conj t = conj (1 - I * t) := by
    simpa only [map_neg, neg_neg, mul_neg, ← sub_eq_add_neg] using linear_conj (-t)
  have hMinusC : 1 - I * conj t = conj (1 + I * t) := by
    simpa only [mul_neg, ← sub_eq_add_neg] using linear_conj t
  have hBranchC : branchC (conj q) (conj t) = conj (branchC q (-t)) := by
    simpa only [map_neg, neg_neg] using branch_partner hRad'
  have hDiskC : diskC c (conj q) (conj t) = conj (diskC c q (-t)) := by
    simpa only [map_neg, neg_neg] using disk_partner c hRad' hLinear' hWs
  have hFourth : branchC (conj q) (conj t) ^ 4 = conj (branchC q (-t) ^ 4) := by
    rw [hBranchC, map_pow]
  have hFourthS : branchC (conj q) (-conj t) ^ 4 = conj (branchC q t ^ 4) := by
    rw [branch_partner hRad, map_pow]
  have hCut (z : ℂ) (hz : z.re < 1) : root (1 - conj z) = conj (root (1 - z)) := by
    have he : 1 - conj z = conj (1 - z) := by simp
    rw [he, root_conj (by simpa only [sub_re, one_re] using sub_pos.mpr hz)]
  dsimp only [densityC]
  rw [hRadC, root_conj hRad, hPlusC, hMinusC, root_conj hPlus, root_conj hMinus,
    hFourth, hFourthS, hDiskC, disk_partner c hRad hPlus hW,
    hCut _ hW, hCut _ hWs, lower_conj hW, lower_conj hWs]
  simp only [map_div₀, map_mul, map_sub, map_add, map_pow, map_ofNat, map_one, conj_ofReal]
  ring

end Bolza.KYBall.KYNativeZEllipseConjugation

#print axioms Bolza.KYBall.KYNativeZEllipseConjugation.branch_partner
#print axioms Bolza.KYBall.KYNativeZEllipseConjugation.disk_partner
#print axioms Bolza.KYBall.KYNativeZEllipseConjugation.density_conj
