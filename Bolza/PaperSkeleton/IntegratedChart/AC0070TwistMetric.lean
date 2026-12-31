/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TwistHalfBand
import Bolza.ThetaFamily.Dumbbell.DistortionFermiCutoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Native distance bounds for the phase shear on a closed half-band. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070TwistMetric

open Set
open ThinPartFermi (lift)
open ThinPartEdgePrimitive (phase phase_derivative)
open TwistHalfBand (halfShift halfShift_boundary)
open ThetaFamily.Dumbbell.DistortionFermiCutoff (supported_shear_dist_le)
open scoped UpperHalfPlane

/-- The angular shift is measured in periods. Clamping the absolute radius
gives the same profile on either signed bank and zero beyond the edge. -/
def angularShift (ell w a r : ℝ) : ℝ :=
  halfShift w a (min |r| w) / ell

theorem angularShift_on_band (ell w a r : ℝ) (hr : |r| ≤ w) :
    angularShift ell w a r = halfShift w a |r| / ell := by
  rw [angularShift, min_eq_left hr]

theorem angularShift_off_band (ell w a r : ℝ) (hw : 0 < phase w) (hr : w ≤ |r|) :
    angularShift ell w a r = 0 := by
  rw [angularShift, min_eq_right hr, halfShift_boundary _ _ hw.ne', zero_div]

private theorem phase_change (r s : ℝ) : |phase r - phase s| ≤ |r - s| := by
  have hb (t : ℝ) : ‖1 / Real.cosh t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.cosh_pos t))]
    exact (div_le_one (Real.cosh_pos t)).mpr (Real.one_le_cosh t)
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (phase_derivative t).hasDerivWithinAt) (fun t _ => hb t)
    (mem_univ s) (mem_univ r)
  simpa only [Real.norm_eq_abs, one_mul] using h

private theorem radius_change (w r s : ℝ) : |min |r| w - min |s| w| ≤ |r - s| := by
  apply le_trans _ (abs_abs_sub_abs_le_abs_sub r s)
  rcases le_total |r| w with hr | hr <;> rcases le_total |s| w with hs | hs
  · rw [min_eq_left hr, min_eq_left hs]
  · rw [min_eq_left hr, min_eq_right hs, abs_of_nonpos (sub_nonpos.mpr hr),
      abs_of_nonpos (sub_nonpos.mpr (hr.trans hs))]
    exact neg_le_neg (sub_le_sub_left hs _)
  · rw [min_eq_right hr, min_eq_left hs, abs_of_nonneg (sub_nonneg.mpr hs),
      abs_of_nonneg (sub_nonneg.mpr (hs.trans hr))]
    exact sub_le_sub_right hr _
  · rw [min_eq_right hr, min_eq_right hs, sub_self, abs_zero]
    exact abs_nonneg _

theorem angularShift_change {ell w : ℝ} (hell : 0 < ell) (hw : 0 < phase w)
    (a r s : ℝ) :
    |angularShift ell w a r - angularShift ell w a s| ≤
      (|a| / (phase w * ell)) * |r - s| := by
  let u := min |r| w
  let v := min |s| w
  have h := (phase_change v u).trans (radius_change w s r)
  rw [abs_sub_comm s r] at h
  change |a * (1 - phase u / phase w) / ell - a * (1 - phase v / phase w) / ell| ≤ _
  rw [show a * (1 - phase u / phase w) / ell - a * (1 - phase v / phase w) / ell =
      (a / (phase w * ell)) * (phase v - phase u) by ring,
    abs_mul, abs_div, abs_of_pos (mul_pos hw hell)]
  exact mul_le_mul_of_nonneg_left h (div_nonneg (abs_nonneg a) (mul_pos hw hell).le)

/-- The same factor bounds both shear directions, including pairs on
opposite sides of the edge. -/
theorem shear_dist_le {ell w : ℝ} (hell : 0 < ell) (hw : 0 < phase w)
    (a r s θ η : ℝ) :
    dist (lift ell (r, θ + angularShift ell w a r)) (lift ell (s, η + angularShift ell w a s)) ≤
      (1 + Real.cosh w * (|a| / phase w)) * dist (lift ell (r, θ)) (lift ell (s, η)) := by
  have h := supported_shear_dist_le ell w (angularShift ell w a)
    (div_nonneg (abs_nonneg a) (mul_pos hw hell).le) (angularShift_change hell hw a)
    (fun x hx => angularShift_off_band ell w a x hw hx.le) r s θ η
  rw [abs_of_pos hell, show ell * (|a| / (phase w * ell)) = |a| / phase w by
    field_simp [hell.ne', hw.ne']] at h
  exact h

theorem inverse_shear_dist_le {ell w : ℝ} (hell : 0 < ell) (hw : 0 < phase w)
    (a r s θ η : ℝ) :
    dist (lift ell (r, θ - angularShift ell w a r)) (lift ell (s, η - angularShift ell w a s)) ≤
      (1 + Real.cosh w * (|a| / phase w)) * dist (lift ell (r, θ)) (lift ell (s, η)) := by
  simpa only [angularShift, halfShift, neg_mul, neg_div, ← sub_eq_add_neg, abs_neg]
    using shear_dist_le hell hw (-a) r s θ η

/-- In outward coordinates the closed bank uses the literal half-shift,
with the arclength-to-period conversion of the native chart. -/
theorem closed_half_dist_le {ell w : ℝ} (hell : 0 < ell) (hw : 0 < phase w)
    (a : ℝ) {r s : ℝ} (hr : r ∈ Icc 0 w) (hs : s ∈ Icc 0 w) (θ η : ℝ) :
    dist (lift ell (r, θ + halfShift w a r / ell)) (lift ell (s, η + halfShift w a s / ell)) ≤
      (1 + Real.cosh w * (|a| / phase w)) * dist (lift ell (r, θ)) (lift ell (s, η)) := by
  have h := shear_dist_le hell hw a r s θ η
  rw [angularShift_on_band _ _ _ _ (by rw [abs_of_nonneg hr.1]; exact hr.2),
    angularShift_on_band _ _ _ _ (by rw [abs_of_nonneg hs.1]; exact hs.2),
    abs_of_nonneg hr.1, abs_of_nonneg hs.1] at h
  exact h

end Bolza.PaperSkeleton.IntegratedChart.AC0070TwistMetric

#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistMetric.angularShift_on_band
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistMetric.angularShift_off_band
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistMetric.angularShift_change
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistMetric.shear_dist_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistMetric.inverse_shear_dist_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.AC0070TwistMetric.closed_half_dist_le
