/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.SurfaceArea
public import Bolza.ThinPartNativeClassification

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.RadialGeometry

open ThinPartFermi ThinPartNativeClassification ThinPartUniformizingAction
open PaperSkeleton.Model SurfaceArea
open scoped UpperHalfPlane MatrixGroups

private theorem radius_circle (ell r t : ℝ) :
    (lift ell (r, t)).re ^ 2 + (lift ell (r, t)).im ^ 2 = scale ell t ^ 2 := by
  rw [lift_re, lift_im]
  simp only [x, y, Prod.fst, Prod.snd, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos r).ne']
  linear_combination -(scale ell t) ^ 2 * Real.cosh_sq_sub_sinh_sq r

/-- Points on a single normal ray have hyperbolic distance equal to the
difference of their signed radii. -/
theorem radial_dist (ell r s t : ℝ) :
    dist (lift ell (r, t)) (lift ell (s, t)) = |r - s| := by
  let z := lift ell (r, t)
  let w := lift ell (s, t)
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg _)
  change Real.cosh (dist z w) = Real.cosh |r - s|
  rw [UpperHalfPlane.cosh_dist', Real.cosh_abs, Real.cosh_sub]
  have hz : z.re ^ 2 + z.im ^ 2 = scale ell t ^ 2 := radius_circle ell r t
  have hw : w.re ^ 2 + w.im ^ 2 = scale ell t ^ 2 := radius_circle ell s t
  have hnum : (z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2 =
      2 * scale ell t ^ 2 - 2 * z.re * w.re := by
    linear_combination hz + hw
  rw [hnum]
  apply (div_eq_iff (by positivity : 2 * z.im * w.im ≠ 0)).mpr
  dsimp only [z, w]
  simp only [lift_re, lift_im, x, y, Prod.fst, Prod.snd, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos r).ne', (Real.cosh_pos s).ne'] <;> ring

/-- The determinant-one map z ↦ -1/z reverses both Fermi coordinates. -/
def normalReverse : SL(2, ℝ) := rotation 0 1 (by norm_num)

private theorem reverse_lift (ell r t : ℝ) :
    nativeSL2 normalReverse (lift ell (r, t)) = lift ell (-r, -t) := by
  have hscale : scale ell (-t) = (scale ell t)⁻¹ := by
    simp [scale, Real.exp_neg]
  have hs : scale ell t ≠ 0 := Real.exp_ne_zero _
  have hr : Real.cosh r ≠ 0 := (Real.cosh_pos _).ne'
  unfold normalReverse
  apply rotation_sends
  · calc
      _ = (Real.sinh r ^ 2 + 1) / Real.cosh r ^ 2 := by
        simp only [zero_mul, zero_add]
        apply (eq_div_iff (pow_ne_zero _ hr)).mpr
        nlinarith [Real.cosh_sq_sub_sinh_sq r]
      _ = _ := by
        simp only [lift_re, lift_im, x, y, Prod.fst, Prod.snd, hscale, Real.tanh_neg,
          Real.cosh_neg, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, add_zero, neg_mul, one_mul]
        field_simp [hs, hr] <;> ring
  · simp only [lift_re, lift_im, x, y, Prod.fst, Prod.snd, hscale, Real.tanh_neg,
      Real.cosh_neg, zero_mul, add_zero, neg_mul, one_mul]
    ring

/-- Flipping the inward sign while retaining an SL2 chart reverses the
angular parameter as well. -/
theorem normalMap_reverse (X : Surface) (ell : ℝ) (m : SL(2, ℝ)) (r t : ℝ) :
    normalMap X ell (m * normalReverse) (r, t) = normalMap X ell m (-r, -t) := by
  change X.projection (nativeSL2 (m * normalReverse) (lift ell (r, t))) = _
  rw [map_mul]
  change X.projection (nativeSL2 m (nativeSL2 normalReverse (lift ell (r, t)))) = _
  exact congrArg (fun z => X.projection (nativeSL2 m z)) (reverse_lift ell r t)

end Bolza.ThinBalancedCut.RadialGeometry
