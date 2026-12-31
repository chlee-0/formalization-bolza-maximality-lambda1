/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TwistCylinder
import Bolza.ThetaFamily.Fold

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand

open ThinPartEdgePrimitive (phase phase_derivative)
open ThetaFamily.Fold (fold)
open TwistCylinder (shift)
open scoped unitInterval

/-- In outward radial coordinates on either cut half, the cuff moves by
arclength `a` and the outer boundary stays fixed. -/
def halfShift (w a r : ℝ) : ℝ := a * (1 - phase r / phase w)

theorem halfShift_zero (w a : ℝ) : halfShift w a 0 = a := by
  simp [halfShift, phase]

theorem halfShift_boundary (w a : ℝ) (hw : phase w ≠ 0) : halfShift w a w = 0 := by
  rw [halfShift, div_self hw, sub_self, mul_zero]

theorem halfShift_hasDerivAt (w a r : ℝ) :
    HasDerivAt (halfShift w a) (-a / (phase w * Real.cosh r)) r := by
  unfold halfShift
  refine ((((phase_derivative r).div_const (phase w)).const_sub 1).const_mul a).congr_deriv ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The far half uses the reversed cuff coordinate and the target twist
origin. In those coordinates the two halves have the same shift. -/
theorem halfShift_eq_signed (w a r : ℝ) (hw : phase w ≠ 0) :
    shift w (a / phase w) (-r) = halfShift w a r ∧
      2 * a - shift w (a / phase w) r = halfShift w a r := by
  have hneg (x : ℝ) : phase (-x) = -phase x := by
    simp only [phase, Real.sinh_neg, Real.arctan_neg]
  constructor <;> simp only [shift, hneg, halfShift] <;> field_simp [hw] <;> ring

/-- The translations by half the twist commute with the old and new
cuff pairings. The full change in sewing arclength is `2 * a`. -/
theorem fold_halfShift (ell t a : ℝ) (s : AddCircle ell) :
    fold ell (t + 2 * a) (s + (a : AddCircle ell)) =
      fold ell t s + (a : AddCircle ell) := by
  change ((t + 2 * a : ℝ) : AddCircle ell) - (s + (a : AddCircle ell)) =
    (t : AddCircle ell) - s + (a : AddCircle ell)
  rw [show t + 2 * a = t + a + a by ring, AddCircle.coe_add, AddCircle.coe_add]
  abel

/-- The map on a closed half-band with the radial coordinate scaled to
the unit interval. The arclength circle has the original cuff period. -/
def shear (ell w a : ℝ) : (AddCircle ell × unitInterval) ≃ₜ (AddCircle ell × unitInterval) := by
  have hAngle : Continuous (fun u : unitInterval => (halfShift w a (w * (u : ℝ)) : AddCircle ell)) :=
    (AddCircle.continuous_mk' ell).comp
      ((continuous_iff_continuousAt.mpr fun r => (halfShift_hasDerivAt w a r).continuousAt).comp
        (continuous_const.mul continuous_subtypeVal))
  exact {
    toFun := fun p => (p.1 + (halfShift w a (w * (p.2 : ℝ)) : AddCircle ell), p.2)
    invFun := fun p => (p.1 - (halfShift w a (w * (p.2 : ℝ)) : AddCircle ell), p.2)
    left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
    right_inv p := Prod.ext (sub_add_cancel _ _) rfl
    continuous_toFun := (continuous_fst.add (hAngle.comp continuous_snd)).prodMk continuous_snd
    continuous_invFun := (continuous_fst.sub (hAngle.comp continuous_snd)).prodMk continuous_snd }

theorem shear_cuff (ell w a : ℝ) (s : AddCircle ell) :
    shear ell w a (s, 0) = (s + (a : AddCircle ell), 0) := by
  change (s + (halfShift w a (w * 0) : AddCircle ell), (0 : unitInterval)) = _
  rw [mul_zero, halfShift_zero]

theorem shear_boundary (ell w a : ℝ) (hw : phase w ≠ 0) (s : AddCircle ell) :
    shear ell w a (s, 1) = (s, 1) := by
  change (s + (halfShift w a (w * 1) : AddCircle ell), (1 : unitInterval)) = _
  rw [mul_one, halfShift_boundary w a hw, AddCircle.coe_zero, add_zero]

end Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand

#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand.halfShift_hasDerivAt
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand.halfShift_eq_signed
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand.fold_halfShift
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand.shear_cuff
#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand.shear_boundary
