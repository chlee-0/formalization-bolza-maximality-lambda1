/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseDisk
import Bolza.KYBall.KYNativeZShortDensity
import Bolza.NativeChamberSchwarzPairedDensity

/-! Identify the real trace and reflected partner of the complex forward
disk used in the ellipse formulas. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseTrace

open Complex Set
open scoped ComplexConjugate
open KYNativeZEllipseDisk (root radicand branchC diskC)
open KYNativeZChart (length branch disk)
open KYInverseSchwarzRows (lowerEuler upperEuler)

private theorem root_real {x : ℝ} (hx : 0 ≤ x) :
    root (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [root, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  congr 1
  norm_num

private theorem length_real (q t : ℝ) :
    root (radicand (q : ℂ) (t : ℂ)) = (length q t : ℂ) := by
  have h : radicand (q : ℂ) (t : ℂ) = ((1 + q ^ 4 * (1 + t ^ 2) : ℝ) : ℂ) := by
    unfold radicand
    push_cast
    rfl
  rw [h, root_real (by positivity), length]

theorem branch_real (q t : ℝ) : branchC (q : ℂ) (t : ℂ) = branch q t := by
  rw [branchC, length_real, KYNativeZChart.branch_eq] <;> push_cast <;> rfl

theorem disk_real {c : ℝ} (hc : 0 ≤ c) (q t : ℝ) :
    diskC c (q : ℂ) (t : ℂ) = disk c q t := by
  have hAdd : 1 + (length q t : ℂ) = ((1 + length q t : ℝ) : ℂ) := by push_cast; rfl
  have hL : 0 ≤ 1 + length q t := by unfold length; positivity
  rw [diskC, branch_real, length_real, hAdd, root_real hL, disk, Real.sqrt_mul hc] <;>
    push_cast <;> rfl

theorem disk_partner {c q t : ℝ} (hc : 0 ≤ c) (hq : q ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    diskC c (q : ℂ) (-(t : ℂ)) = conj (disk c q t) := by
  rw [← Complex.ofReal_neg, disk_real hc]
  have hLen : length q (-t) = length q t := by simp only [length, neg_sq]
  have hBranch : branch q (-t) = conj (branch q t) := by
    rw [KYNativeZChart.branch_eq, KYNativeZChart.branch_eq, hLen]
    simp [map_mul, map_add, Complex.conj_I] <;> ring
  have hRe := KYNativeZShortDensity.branch_fourth_re_lt_one hq ht
  have hLower : lowerEuler (conj (branch q t ^ 4)) = conj (lowerEuler (branch q t ^ 4)) :=
    NativeChamberSchwarzPairedDensity.euler_conj _ _ _ (by norm_num) (by norm_num) _ hRe
  have hUpper : upperEuler (conj (branch q t ^ 4)) = conj (upperEuler (branch q t ^ 4)) :=
    NativeChamberSchwarzPairedDensity.euler_conj _ _ _ (by norm_num) (by norm_num) _ hRe
  have hArg : conj (1 + I * (t : ℂ)) = 1 + I * ((-t : ℝ) : ℂ) := by simp [Complex.conj_I] <;> ring
  have hPow : conj ((1 + I * (t : ℂ)) ^ (2⁻¹ : ℂ)) =
      (conj (1 + I * (t : ℂ))) ^ (2⁻¹ : ℂ) := by
    have hs : (1 + I * (t : ℂ)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    simpa only [map_inv₀, map_ofNat] using (Complex.conj_cpow (1 + I * (t : ℂ)) (2⁻¹ : ℂ)
      (Complex.slitPlane_arg_ne_pi hs)).symm
  have hFourth : branch q (-t) ^ 4 = conj (branch q t ^ 4) := by
    rw [hBranch, map_pow]
  simp only [disk, hLen, hFourth, hLower, hUpper, map_mul, map_div₀,
    Complex.conj_ofReal, hPow, hArg]

end Bolza.KYBall.KYNativeZEllipseTrace

#print axioms Bolza.KYBall.KYNativeZEllipseTrace.branch_real
#print axioms Bolza.KYBall.KYNativeZEllipseTrace.disk_real
#print axioms Bolza.KYBall.KYNativeZEllipseTrace.disk_partner
