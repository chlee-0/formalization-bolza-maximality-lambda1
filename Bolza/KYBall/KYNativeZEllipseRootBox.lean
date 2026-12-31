/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZEllipseDisk
import Bolza.S33PsiRoundedComplex

/-! Connect the rational root enclosure to the principal root used by the
KY analytic extension. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseRootBox

open Complex
open S33PsiRoundedComplex (ComplexBox)
open KYNativeZEllipseDisk (root)
open private root_re_pos from Bolza.KYBall.KYNativeZEllipseDisk

private theorem root_cartesian {z : ℂ} (hz : 0 < z.re) :
    let x := Real.sqrt ((‖z‖ + z.re) / 2)
    root z = ⟨x, z.im / (2 * x)⟩ := by
  let r := root z
  have hSq : r ^ 2 = z := Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  have hre := congrArg Complex.re hSq
  have him := congrArg Complex.im hSq
  simp only [pow_two, Complex.mul_re] at hre
  simp only [pow_two, Complex.mul_im] at him
  have hR : 0 < r.re := root_re_pos hz
  have hNorm : ‖z‖ = r.re ^ 2 + r.im ^ 2 := by
    rw [← hSq, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> ring
  have hx : Real.sqrt ((‖z‖ + z.re) / 2) = r.re := by
    rw [show (‖z‖ + z.re) / 2 = r.re ^ 2 by linarith only [hNorm, hre],
      Real.sqrt_sq hR.le]
  change r = ⟨Real.sqrt ((‖z‖ + z.re) / 2), z.im / (2 * Real.sqrt ((‖z‖ + z.re) / 2))⟩
  apply Complex.ext
  · exact hx.symm
  · change r.im = z.im / (2 * Real.sqrt ((‖z‖ + z.re) / 2))
    rw [hx]
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hR.ne')).2
    nlinarith only [him]

theorem root_contains {B : ComplexBox} {z : ℂ} (hz : B.Contains z) (hB : B.RootChecked) :
    B.root.Contains (root z) := by
  have hLo : (0 : ℝ) < (B.re.lo : ℝ) := by exact_mod_cast hB.1
  rw [root_cartesian (hLo.trans_le hz.1.1)]
  exact ComplexBox.contains_root hz hB

end Bolza.KYBall.KYNativeZEllipseRootBox

#print axioms Bolza.KYBall.KYNativeZEllipseRootBox.root_contains
