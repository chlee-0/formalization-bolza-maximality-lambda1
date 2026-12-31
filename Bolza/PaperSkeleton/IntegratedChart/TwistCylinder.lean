/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartEdgePrimitive
import Bolza.ThinPartFermiQuotient
import Mathlib.Tactic.Ring

/-! The arclength shear in the KY reference collar. Its boundary shifts
are taken modulo the cuff length. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TwistCylinder

open ThinPartEdgePrimitive (phase phase_derivative)

def shift (w b r : ℝ) : ℝ := b * (phase r - phase (-w))

theorem shift_left (w b : ℝ) : shift w b (-w) = 0 := by
  simp [shift]

theorem shift_right (w b : ℝ) : shift w b w = b * (2 * phase w) := by
  have h : phase (-w) = -phase w := by
    simp only [phase, Real.sinh_neg, Real.arctan_neg]
  rw [shift, h]
  ring

theorem shift_right_normalized (w ell delta : ℝ) (hw : phase w ≠ 0) :
    shift w (ell * delta / (2 * phase w)) w = ell * delta := by
  rw [shift_right, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hw)]

theorem shift_hasDerivAt (w b r : ℝ) : HasDerivAt (shift w b) (b / Real.cosh r) r := by
  unfold shift
  rw [← mul_one_div]
  exact ((phase_derivative r).sub_const (phase (-w))).const_mul b

/-- The collar map preserves the radial coordinate and translates the
arclength circle by the prescribed shift at that radius. -/
def shear (ell w b : ℝ) : (ℝ × AddCircle ell) ≃ₜ (ℝ × AddCircle ell) where
  toFun p := (p.1, p.2 + (shift w b p.1 : AddCircle ell))
  invFun p := (p.1, p.2 - (shift w b p.1 : AddCircle ell))
  left_inv p := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv p := Prod.ext rfl (sub_add_cancel _ _)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add <|
    ((AddCircle.continuous_mk' ell).comp
      (continuous_iff_continuousAt.2 fun r => (shift_hasDerivAt w b r).continuousAt)).comp continuous_fst)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub <|
    ((AddCircle.continuous_mk' ell).comp
      (continuous_iff_continuousAt.2 fun r => (shift_hasDerivAt w b r).continuousAt)).comp continuous_fst)

theorem shear_left (ell w b : ℝ) (s : AddCircle ell) :
    shear ell w b (-w, s) = (-w, s) := by
  change (-w, s + (shift w b (-w) : AddCircle ell)) = (-w, s)
  rw [shift_left]
  simp

theorem shear_right (ell w delta : ℝ) (hw : phase w ≠ 0) (s : AddCircle ell) :
    shear ell w (ell * delta / (2 * phase w)) (w, s) = (w, s + (ell * delta : AddCircle ell)) := by
  change (w, s + (shift w (ell * delta / (2 * phase w)) w : AddCircle ell)) = _
  rw [shift_right_normalized w ell delta hw]

private def shearDifferential (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ + a • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The shear derivative on arclength lifts of the collar. -/
theorem shear_hasFDerivAt (w b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 + shift w b q.1))
      (shearDifferential (b / Real.cosh p.1)) p := by
  have hFst := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hSnd := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  exact hFst.prodMk (hSnd.add ((shift_hasDerivAt w b p.1).comp_hasFDerivAt p hFst))

/-- In the orthonormal Fermi frame, the arclength component acquires
exactly (b) times the radial component. -/
theorem shear_orthonormal (w b : ℝ) (p v : ℝ × ℝ) :
    let D := fderiv ℝ (fun q : ℝ × ℝ => (q.1, q.2 + shift w b q.1)) p
    (Real.cosh p.1 * (D v).2, (D v).1) =
      (Real.cosh p.1 * v.2 + b * v.1, v.1) := by
  dsimp only
  rw [(shear_hasFDerivAt w b p).fderiv]
  change (Real.cosh p.1 * (v.2 + b / Real.cosh p.1 * v.1), v.1) = _
  congr 1
  field_simp [ne_of_gt (Real.cosh_pos p.1)]
  <;> ring

end Bolza.PaperSkeleton.IntegratedChart.TwistCylinder

#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistCylinder.shift_hasDerivAt
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistCylinder.shear_left
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistCylinder.shear_right
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistCylinder.shear_hasFDerivAt
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistCylinder.shear_orthonormal
