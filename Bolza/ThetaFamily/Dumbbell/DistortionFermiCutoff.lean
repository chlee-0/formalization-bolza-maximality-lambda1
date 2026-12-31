/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.DistortionFermiAngular
import Bolza.ThinPartFermiQuotient
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.DistortionFermiCutoff

open scoped UpperHalfPlane
open ThinPartFermi (lift dilation_isometry)
open ThinPartFermiQuotient (lift_add)
open ThetaFamily.Dumbbell.DistortionFermiRadial (abs_radial_sub_le_dist)
open ThetaFamily.Dumbbell.DistortionFermiAngular (angular_dist_le)

/-- Angular shift equal to `a` at the cuff and zero at radius `R` and beyond. -/
def cutoffShift (R a r : ℝ) : ℝ := a * max (1 - |r| / R) 0

theorem cutoffShift_zero (R a : ℝ) : cutoffShift R a 0 = a := by
  simp only [cutoffShift, abs_zero, zero_div, sub_zero, max_eq_left zero_le_one, mul_one]

theorem cutoffShift_eq_zero {R a r : ℝ} (hR : 0 < R) (hr : R ≤ |r|) :
    cutoffShift R a r = 0 := by
  have h : 1 ≤ |r| / R := (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hr)
  rw [cutoffShift, max_eq_right (sub_nonpos.mpr h), mul_zero]

theorem cutoffShift_sub_le {R : ℝ} (hR : 0 < R) (a r s : ℝ) :
    |cutoffShift R a r - cutoffShift R a s| ≤ (|a| / R) * |r - s| := by
  have hsub : (1 - |r| / R) - (1 - |s| / R) = (|s| - |r|) / R := by rw [sub_div]; ring
  rw [cutoffShift, cutoffShift, ← mul_sub, abs_mul]
  calc
    _ ≤ |a| * |(1 - |r| / R) - (1 - |s| / R)| :=
      mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ 0) (abs_nonneg a)
    _ = |a| * (abs (|s| - |r|) / R) := by rw [hsub, abs_div, abs_of_pos hR]
    _ ≤ |a| * (|r - s| / R) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub s r).trans_eq (abs_sub_comm s r))
          hR.le) (abs_nonneg a)
    _ = _ := by rw [← mul_div_assoc, div_mul_eq_mul_div]

private theorem shear_dist_target_in_band (ell R : ℝ) (β : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hβ : ∀ r s, |β r - β s| ≤ L * |r - s|) {r s θ η : ℝ} (hs : |s| ≤ R) :
    dist (lift ell (r, θ + β r)) (lift ell (s, η + β s)) ≤
      (1 + Real.cosh R * (|ell| * L)) * dist (lift ell (r, θ)) (lift ell (s, η)) := by
  let z := lift ell (s, η + β r)
  have hiso : dist (lift ell (r, θ + β r)) z = dist (lift ell (r, θ)) (lift ell (s, η)) := by
    dsimp only [z]
    rw [lift_add ell r θ, lift_add ell s η]
    exact (dilation_isometry (ell * β r)).dist_eq _ _
  have hcosh : Real.cosh s ≤ Real.cosh R := by
    rw [← Real.cosh_abs s]
    exact Real.cosh_strictMonoOn.monotoneOn (abs_nonneg s) ((abs_nonneg s).trans hs) hs
  have hrad := abs_radial_sub_le_dist ell r s θ η
  have hshift := (hβ r s).trans (mul_le_mul_of_nonneg_left hrad hL)
  have hang : dist z (lift ell (s, η + β s)) ≤
      (Real.cosh R * (|ell| * L)) * dist (lift ell (r, θ)) (lift ell (s, η)) := by
    calc
      _ ≤ Real.cosh s * (|ell| * |(η + β r) - (η + β s)|) := angular_dist_le _ _ _ _
      _ = Real.cosh s * (|ell| * |β r - β s|) := by
        rw [show (η + β r) - (η + β s) = β r - β s by ring]
      _ ≤ Real.cosh R * (|ell| * (L * dist (lift ell (r, θ)) (lift ell (s, η)))) :=
        mul_le_mul hcosh (mul_le_mul_of_nonneg_left hshift (abs_nonneg ell))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.cosh_pos R).le
      _ = _ := by ring
  calc
    _ ≤ dist (lift ell (r, θ + β r)) z + dist z (lift ell (s, η + β s)) := dist_triangle _ _ _
    _ ≤ _ := by
      rw [hiso, add_mul, one_mul]
      exact add_le_add le_rfl hang

theorem supported_shear_dist_le (ell R : ℝ) (β : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hβ : ∀ r s, |β r - β s| ≤ L * |r - s|) (hsupp : ∀ r, R < |r| → β r = 0)
    (r s θ η : ℝ) :
    dist (lift ell (r, θ + β r)) (lift ell (s, η + β s)) ≤
      (1 + Real.cosh R * (|ell| * L)) * dist (lift ell (r, θ)) (lift ell (s, η)) := by
  by_cases hs : |s| ≤ R
  · exact shear_dist_target_in_band ell R β hL hβ hs
  · by_cases hr : |r| ≤ R
    · rw [dist_comm (lift ell (r, θ + β r)), dist_comm (lift ell (r, θ))]
      exact shear_dist_target_in_band ell R β hL hβ hr
    · rw [hsupp r (lt_of_not_ge hr), hsupp s (lt_of_not_ge hs), add_zero, add_zero]
      calc
        _ = 1 * dist (lift ell (r, θ)) (lift ell (s, η)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg (Real.cosh_pos R).le (mul_nonneg (abs_nonneg ell) hL)))
          dist_nonneg

/-- The cutoff shear on the unwrapped Fermi plane has a native distance
bound tending to one as its cuff shift tends to zero. The same bound
applies with the opposite shift, which is its inverse. -/
theorem cutoff_shear_dist_le (ell : ℝ) {R : ℝ} (hR : 0 < R) (a r s θ η : ℝ) :
    dist (lift ell (r, θ + cutoffShift R a r)) (lift ell (s, η + cutoffShift R a s)) ≤
      (1 + Real.cosh R * (|ell| * (|a| / R))) * dist (lift ell (r, θ)) (lift ell (s, η)) :=
  supported_shear_dist_le ell R (cutoffShift R a) (div_nonneg (abs_nonneg a) hR.le)
    (cutoffShift_sub_le hR a) (fun _ hr => cutoffShift_eq_zero hR hr.le) r s θ η

end Bolza.ThetaFamily.Dumbbell.DistortionFermiCutoff

#print axioms Bolza.ThetaFamily.Dumbbell.DistortionFermiCutoff.supported_shear_dist_le
#print axioms Bolza.ThetaFamily.Dumbbell.DistortionFermiCutoff.cutoff_shear_dist_le
