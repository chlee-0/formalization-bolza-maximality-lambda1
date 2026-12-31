/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity

/-! Area factors of real plane differentials from their metric pairings. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.PlanarMetricJacobian

open ThinPartFermi (Plane)
open scoped Matrix

/-- Determinant in the ordered coordinate basis of the real plane. -/
theorem det_columns (L : Plane →L[ℝ] Plane) :
    L.toLinearMap.det =
      (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, mul_comm]

def dot (v w : Plane) : ℝ := v.1 * w.1 + v.2 * w.2

/-- The square of the weighted absolute Jacobian is the determinant of
the weighted Gram matrix on the two coordinate vectors. -/
private theorem weighted_det_sq (L : Plane →L[ℝ] Plane) (a : ℝ) :
    (a * |L.toLinearMap.det|) ^ 2 =
      (a * dot (L (1, 0)) (L (1, 0))) * (a * dot (L (0, 1)) (L (0, 1))) -
      (a * dot (L (1, 0)) (L (0, 1))) ^ 2 := by
  rw [mul_pow, sq_abs, det_columns]
  unfold dot
  ring

/-- Equal pulled-back metrics give equal area densities. -/
theorem weighted_det_eq (L M : Plane →L[ℝ] Plane) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ v w, a * dot (L v) (L w) = b * dot (M v) (M w)) :
    a * |L.toLinearMap.det| = b * |M.toLinearMap.det| := by
  apply (sq_eq_sq₀ (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))).mp
  rw [weighted_det_sq, weighted_det_sq, h (1, 0) (1, 0), h (0, 1) (0, 1), h (1, 0) (0, 1)]

end Bolza.KYBall.PlanarMetricJacobian

#print axioms Bolza.KYBall.PlanarMetricJacobian.det_columns
#print axioms Bolza.KYBall.PlanarMetricJacobian.weighted_det_eq
