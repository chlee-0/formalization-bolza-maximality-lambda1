/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthEnergy
import Bolza.ThinPartAmbientSmoothScalar

/-! Relate the ordinary derivative in the half-plane to the native trial
gradient in the scale-one Fermi chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.FermiCovector

open LengthMap (toC toC_re toC_im)
open ThinPartFermi (Plane coordinates coordinates_hasFDerivAt differential differential_apply
  lift lift_re lift_im y)
open ThinPartAmbientSmoothScalar (planarGradient)
open scoped UpperHalfPlane

private theorem lift_coe_eq (p : Plane) : (lift 1 p : ℂ) = toC (coordinates 1 p) := by
  apply Complex.ext
  · change (lift 1 p).re = _
    rw [lift_re, toC_re] <;> rfl
  · change (lift 1 p).im = _
    rw [lift_im, toC_im] <;> rfl

private theorem toC_basis :
    toC (1, 0) = 1 ∧ toC (0, 1) = Complex.I := by
  constructor <;> apply Complex.ext <;> simp only [toC_re, toC_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im]

/-- The norm of the native Fermi-coordinate gradient is the squared
Euclidean covector norm times the squared hyperbolic height. -/
theorem gradient_norm {W : ℂ → ℝ} {D : ℂ →L[ℝ] ℝ} {p : Plane}
    (hW : HasFDerivAt W D (lift 1 p : ℂ)) :
    let G := planarGradient (fun q => W (lift 1 q : ℂ)) p
    ThinPartCollarCylinder.metric 1 p.1 G G =
      (lift 1 p).im ^ 2 * (D 1 ^ 2 + D Complex.I ^ 2) := by
  have hcoe : (fun q : Plane => (lift 1 q : ℂ)) = toC ∘ coordinates 1 :=
    funext lift_coe_eq
  have hL : HasFDerivAt (fun q : Plane => (lift 1 q : ℂ))
      (toC.comp (differential 1 p)) p := by
    rw [hcoe]
    exact toC.hasFDerivAt.comp p (coordinates_hasFDerivAt 1 p)
  have hD : fderiv ℝ (fun q => W (lift 1 q : ℂ)) p =
      D.comp (toC.comp (differential 1 p)) :=
    (hW.comp p hL).fderiv
  have hcol (q : Plane) : D (toC q) = q.1 * D 1 + q.2 * D Complex.I := by
    have hq : q.1 • ((1, 0) : Plane) + q.2 • ((0, 1) : Plane) = q := by
      apply Prod.ext <;> simp [smul_eq_mul]
    calc
      D (toC q) = D (toC (q.1 • ((1, 0) : Plane) + q.2 • ((0, 1) : Plane))) :=
        congrArg (fun q => D (toC q)) hq.symm
      _ = _ := by simp only [map_add, map_smul, toC_basis.1, toC_basis.2, smul_eq_mul]
  simp only [planarGradient, hD, ThinPartCollarCylinder.metric, ContinuousLinearMap.comp_apply,
    hcol, differential_apply, one_mul, mul_zero, mul_one, add_zero, zero_add, lift_im]
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh := (Real.cosh_pos p.1).ne'
  calc
    _ = y 1 p ^ 2 * (D 1 ^ 2 + D Complex.I ^ 2) *
        ((1 + Real.sinh p.1 ^ 2) / Real.cosh p.1 ^ 2) := by
      field_simp [hcosh] <;> ring
    _ = _ := by
      have he : 1 + Real.sinh p.1 ^ 2 = Real.cosh p.1 ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq p.1]
      rw [he, div_self (pow_ne_zero _ hcosh), mul_one]

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.FermiCovector

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.FermiCovector.gradient_norm
