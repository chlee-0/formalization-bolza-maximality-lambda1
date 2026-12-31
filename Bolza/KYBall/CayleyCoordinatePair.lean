/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EuclideanRadialPair
import Bolza.WPDiskVolume

/-! Conformal comparison of the two Dirichlet pairings in the
upper-half-plane and Cayley disk coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.CayleyCoordinatePair

open Complex
open scoped UpperHalfPlane ComplexConjugate
open ThinPartCayleySchwarz (inverseExpr fromDisk)
open EuclideanRadialPair (pairing)

private theorem linear_pairing_mul (L M : ℂ →L[ℝ] ℝ) (a : ℂ) :
    L a * M a + L (a * I) * M (a * I) =
      normSq a * (L 1 * M 1 + L I * M I) := by
  have h (N : ℂ →L[ℝ] ℝ) (u : ℂ) :
      N u = u.re * N 1 + u.im * N I := by
    have he : u = u.re • (1 : ℂ) + u.im • I := by
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im u).symm
    calc
      N u = N (u.re • 1 + u.im • I) := congrArg N he
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  rw [h L a, h M a, h L (a * I), h M (a * I)]
  simp only [Complex.mul_re, Complex.mul_im, I_re, I_im, mul_zero, mul_one,
    zero_sub, zero_add, add_zero, normSq_apply]
  ring

theorem pairing_comp_inverseExpr (z : ℍ) {u : ℂ} (hu : ‖u‖ < 1)
    {F T : ℂ → ℝ} (hF : DifferentiableAt ℝ F (inverseExpr z u))
    (hT : DifferentiableAt ℝ T (inverseExpr z u)) :
    pairing (F ∘ inverseExpr z) (T ∘ inverseExpr z) u =
      normSq (((z : ℂ) - conj (z : ℂ)) / (1 - u) ^ 2) *
        pairing F T (inverseExpr z u) := by
  let a : ℂ := ((z : ℂ) - conj (z : ℂ)) / (1 - u) ^ 2
  have ha := (WPDiskVolume.inverseExpr_hasDerivAt z u hu).complexToReal_fderiv
  let J : ℂ →L[ℝ] ℂ := fderiv ℝ (inverseExpr z) u
  have hJ (v : ℂ) : J v = a * v := by
    dsimp only [J]
    rw [ha.fderiv]
    simp [a, smul_eq_mul]
  have hf : fderiv ℝ (F ∘ inverseExpr z) u =
      (fderiv ℝ F (inverseExpr z u)).comp J :=
    (hF.hasFDerivAt.comp u ha.differentiableAt.hasFDerivAt).fderiv
  have ht : fderiv ℝ (T ∘ inverseExpr z) u =
      (fderiv ℝ T (inverseExpr z u)).comp J :=
    (hT.hasFDerivAt.comp u ha.differentiableAt.hasFDerivAt).fderiv
  simp only [pairing, hf, ht, ContinuousLinearMap.comp_apply, hJ, mul_one]
  exact linear_pairing_mul _ _ a

/-- The unweighted disk energy density equals the hyperbolic
energy density expressed in the upper coordinates times
the disk's native volume density. -/
theorem hyperbolic_pairing (z : ℍ) {u : ℂ} (hu : ‖u‖ < 1)
    {F T : ℂ → ℝ} (hF : DifferentiableAt ℝ F (inverseExpr z u))
    (hT : DifferentiableAt ℝ T (inverseExpr z u)) :
    pairing (F ∘ inverseExpr z) (T ∘ inverseExpr z) u =
      WPDiskMeanValue.density u *
        ((fromDisk z u).im ^ 2 * pairing F T (inverseExpr z u)) := by
  rw [pairing_comp_inverseExpr z hu hF hT, ← WPDiskVolume.cayley_density z u hu]
  have him : (fromDisk z u).im ^ 2 ≠ 0 := pow_ne_zero 2 (fromDisk z u).im_pos.ne'
  field_simp [him]

end Bolza.KYBall.CayleyCoordinatePair

#print axioms Bolza.KYBall.CayleyCoordinatePair.pairing_comp_inverseExpr
#print axioms Bolza.KYBall.CayleyCoordinatePair.hyperbolic_pairing
