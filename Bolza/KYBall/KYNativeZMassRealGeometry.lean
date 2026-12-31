/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinDiskCoframe
import Bolza.KYBall.OctagonTrialColumns

/-! Real readouts for the marked disk point and the squared trial column. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassRealGeometry

open Complex
open ThinPartFermi (Plane)
open KleinDiskCoframe (diskToKlein)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open OctagonTrialColumns (trialZ trialZ_eq_polynomial swapZX swapZX_defect
  swapDenominator swapDenominator_pos)
open KleinOctagonSquare (chi)
open OctagonResidualTrial (polynomial)

/-- Recover the real part from the square and the squared norm on the
right half-plane. -/
theorem re_of_square (z : ℂ) (hz : 0 ≤ z.re) :
    z.re = Real.sqrt ((normSq z + (z ^ 2).re) / 2) := by
  have h : (normSq z + (z ^ 2).re) / 2 = z.re ^ 2 := by
    rw [pow_two, mul_re, normSq_apply]
    ring
  rw [h, Real.sqrt_sq hz]

/-- The imaginary part follows by dividing the cross term by the positive
real part. -/
theorem im_of_square (z : ℂ) (hz : 0 < z.re) :
    z.im = (z ^ 2).im / (2 * Real.sqrt ((normSq z + (z ^ 2).re) / 2)) := by
  rw [← re_of_square z hz.le, pow_two, mul_im]
  field_simp [hz.ne'] <;> ring

theorem klein_defect (z : ℂ) :
    d (diskToKlein z) = ((1 - normSq z) / (1 + normSq z)) ^ 2 := by
  have hn : 0 < 1 + normSq z := add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)
  unfold d diskToKlein
  dsimp only
  field_simp [hn.ne']
  rw [normSq_apply]
  ring

/-- The second mass column uses the clockwise eighth turn of the
same Klein point. -/
theorem turned_klein (z : ℂ) :
    let u := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - I) * z
    let p := diskToKlein z
    ‖u‖ = ‖z‖ ∧ diskToKlein u =
      ((p.1 + p.2) / Real.sqrt 2, (p.2 - p.1) / Real.sqrt 2) := by
  dsimp only
  let s := Real.sqrt 2
  let u := ((s / 2 : ℝ) : ℂ) * (1 - I) * z
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hre : u.re = (s / 2) * (z.re + z.im) := by
    simp only [u, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im,
      I_re, I_im, sub_zero, zero_sub]
    ring
  have him : u.im = (s / 2) * (z.im - z.re) := by
    simp only [u, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im,
      I_re, I_im, sub_zero, zero_sub]
    ring
  have hnorm : normSq u = normSq z := by
    simp only [normSq_apply, hre, him]
    ring_nf
    rw [hs]
    ring
  change ‖u‖ = ‖z‖ ∧ diskToKlein u =
    (((diskToKlein z).1 + (diskToKlein z).2) / s, ((diskToKlein z).2 - (diskToKlein z).1) / s)
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simpa only [normSq_eq_norm_sq] using hnorm), ?_⟩
  have hd : 0 < 1 + normSq z := add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)
  have hi : 1 / s = s / 2 := by
    apply (div_eq_div_iff hs₀.ne' (by norm_num : (2 : ℝ) ≠ 0)).mpr
    nlinarith only [hs]
  unfold diskToKlein
  rw [hnorm, hre, him]
  apply Prod.ext <;> dsimp only <;> rw [div_eq_mul_one_div _ s, hi] <;>
    ring

/-- The real defect factor attached to a translated Klein column. -/
theorem translated_defect (p : Plane) (hp : 0 < d p) {e : ℝ} (he : d p = e ^ 2) :
    d (swapZX p) = (chi * e / swapDenominator p) ^ 2 := by
  rw [swapZX_defect (swapDenominator_pos hp).ne', he, div_pow, mul_pow]

/-- The squared trial depends only on a nonnegative square root of the
Klein defect and the polynomial evaluated in real Klein variables. -/
theorem trial_square (p : Plane) {e : ℝ} (he : 0 ≤ e) (hd : d p = e ^ 2) :
    let n : ℝ := p.1 ^ 2 + p.2 ^ 2
    let A : ℝ := n ^ 2 - 8 * p.1 ^ 2 * p.2 ^ 2
    trialZ p ^ 2 = e ^ 3 * polynomial (Real.sqrt 2 * n) (A ^ 2 / 4) ^ 2 := by
  dsimp only
  have hdef : 1 - (p.1 ^ 2 + p.2 ^ 2) = e ^ 2 := by
    unfold d at hd
    simpa only [pow_two, sub_sub] using hd
  have hA : p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4 =
      (p.1 ^ 2 + p.2 ^ 2) ^ 2 - 8 * p.1 ^ 2 * p.2 ^ 2 := by ring
  rw [trialZ_eq_polynomial, hA, mul_pow, hdef]
  congr 1
  rcases eq_or_lt_of_le he with hZero | hPos
  · rw [← hZero]
    norm_num [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  have htwo : e ^ (2 : ℝ) = e ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast e 2
  have hthree : e ^ (3 : ℝ) = e ^ (3 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast e 3
  rw [← htwo, ← Real.rpow_mul he, pow_two, ← Real.rpow_add hPos]
  norm_num [hthree]

end Bolza.KYBall.KYNativeZMassRealGeometry

#print axioms Bolza.KYBall.KYNativeZMassRealGeometry.re_of_square
#print axioms Bolza.KYBall.KYNativeZMassRealGeometry.im_of_square
#print axioms Bolza.KYBall.KYNativeZMassRealGeometry.klein_defect
#print axioms Bolza.KYBall.KYNativeZMassRealGeometry.turned_klein
#print axioms Bolza.KYBall.KYNativeZMassRealGeometry.translated_defect
#print axioms Bolza.KYBall.KYNativeZMassRealGeometry.trial_square
