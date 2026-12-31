/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZSliceCoefficientSound

/-! Convert the frontier radial and paired quartic caps into trial evaluation radii. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSliceRadiusReadout

open Complex

theorem radial_norm_sq_le {r : ℂ} {centre R D : ℝ}
    (hCentre : centre ≤ Real.sqrt 2)
    (hR : ‖(Real.sqrt 2 : ℂ) * (1 - r ^ 2) - (centre : ℂ)‖ ≤ R)
    (hD : (1 - D) * Real.sqrt 2 ≤ centre - R) : ‖r‖ ^ 2 ≤ D := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsC : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  let offset := (Real.sqrt 2 : ℂ) * (1 - r ^ 2) - (centre : ℂ)
  have hSplit : r ^ 2 = ((1 - centre / Real.sqrt 2 : ℝ) : ℂ) - offset / (Real.sqrt 2 : ℂ) := by
    push_cast
    unfold offset
    field_simp [hsC] <;> ring
  have hConst : 0 ≤ 1 - centre / Real.sqrt 2 :=
    sub_nonneg.mpr ((div_le_one hs).mpr hCentre)
  have hCap : ‖r ^ 2‖ ≤ 1 - centre / Real.sqrt 2 + R / Real.sqrt 2 := by
    rw [hSplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hConst, abs_of_pos hs]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hR hs.le)
  have hScaled : 1 - centre / Real.sqrt 2 + R / Real.sqrt 2 ≤ D := by
    have hAux : (1 - D) ≤ (centre - R) / Real.sqrt 2 := (le_div_iff₀ hs).mpr hD
    rw [sub_div] at hAux
    linarith only [hAux]
  rw [← norm_pow]
  exact hCap.trans hScaled

theorem angular_norm_le {k ks : ℂ} {A : ℝ}
    (hA : (‖k‖ ^ 4 + ‖ks‖ ^ 4) / 2 ≤ A) :
    ‖((k ^ 4 + ks ^ 4) / 2) ^ 2 / (4 : ℂ)‖ ≤ A ^ 2 / 4 := by
  have hQuartic : ‖(k ^ 4 + ks ^ 4) / (2 : ℂ)‖ ≤ A := by
    rw [norm_div, norm_ofNat]
    apply le_trans (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num))
    simpa only [norm_pow] using hA
  rw [norm_div, norm_pow, norm_ofNat]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hQuartic 2) (by norm_num)

end Bolza.KYBall.KYNativeZSliceRadiusReadout

#print axioms Bolza.KYBall.KYNativeZSliceRadiusReadout.radial_norm_sq_le
#print axioms Bolza.KYBall.KYNativeZSliceRadiusReadout.angular_norm_le
