/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZEllipseDensity

/-! The reciprocal order of the frontier evaluator gives the same forward
disk coordinate and complex density. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseReciprocalOrder

open Complex
open KYNativeZEllipseDisk (root radicand branchC diskC)
open KYNativeZEllipseDensity (densityC)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open private add_root_re_pos from Bolza.KYBall.KYNativeZEllipseDisk

private theorem root_inv {z : ℂ} (hz : 0 < z.re) : root z⁻¹ = (root z)⁻¹ := by
  have hSlit : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz)
  have hNe := slitPlane_ne_zero hSlit
  rw [root, root, cpow_def_of_ne_zero (inv_ne_zero hNe), cpow_def_of_ne_zero hNe,
    Complex.log_inv _ (slitPlane_arg_ne_pi hSlit), neg_mul, Complex.exp_neg]

theorem disk_reciprocal_order (c : ℝ) (q t : ℂ) (hRad : 0 < (radicand q t).re) :
    let d := 1 + root (radicand q t)
    let w := branchC q t ^ 4
    diskC c q t =
      ((q * root d⁻¹) * (Real.sqrt c⁻¹ : ℂ)) * root (1 + I * t) *
        (upperEuler w * (lowerEuler w)⁻¹) := by
  dsimp only
  rw [diskC, root_inv (add_root_re_pos hRad), Real.sqrt_inv, Complex.ofReal_inv]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem density_reciprocal_order (c : ℝ) (q t : ℂ) :
    let n := root (radicand q t)
    let w := branchC q t ^ 4
    let ws := branchC q (-t) ^ 4
    let x := diskC c q t * diskC c q (-t)
    let g := lowerEuler w * lowerEuler ws * (1 - x)
    let cut := root (1 - w) * root (1 - ws)
    densityC c q t = ((q * (1 + n)⁻¹) * ((192 / c : ℝ) : ℂ)) *
      (root (1 + I * t) * root (1 + I * (-t)) * n * cut * g ^ 2)⁻¹ := by
  simp only [densityC, mul_neg, sub_eq_add_neg, div_eq_mul_inv, mul_inv_rev,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

end Bolza.KYBall.KYNativeZEllipseReciprocalOrder

#print axioms Bolza.KYBall.KYNativeZEllipseReciprocalOrder.disk_reciprocal_order
#print axioms Bolza.KYBall.KYNativeZEllipseReciprocalOrder.density_reciprocal_order
