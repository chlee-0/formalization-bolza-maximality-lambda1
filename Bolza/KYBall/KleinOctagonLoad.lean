/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinTrialProduct
import Bolza.KYBall.KleinTrialWeight
import Bolza.KYBall.OctagonTrialColumns

/-! The load of the literal central branch in its vertex-axis Klein chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinOctagonLoad

open scoped ContDiff
open ThinPartFermi (Plane)
open ThinPartConformalLaplacian (flatLaplacian)
open KleinTrialLaplacian (laplacian laplacian_eq euler)
open KleinTrialWeight (weight weight_smooth laplacian_weight inverse_gradient_weight)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume (areaDensity)
open OctagonResidualTrial (polynomial sideFactor coefficients)
open OctagonTrialColumns (trialZ)

/-- The polynomial part of the literal central branch in unscaled vertex coordinates. -/
def vertexPolynomial (p : Plane) : ℝ :=
  polynomial (Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2))
    ((p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) ^ 2 / 4)

private theorem vertexPolynomial_smooth : ContDiff ℝ 2 vertexPolynomial := by
  let s : Plane → ℝ := fun p => Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2)
  let t : Plane → ℝ := fun p => (p.1 ^ 4 - 6 * p.1 ^ 2 * p.2 ^ 2 + p.2 ^ 4) ^ 2 / 4
  have hs : ContDiff ℝ 2 s := by unfold s; fun_prop
  have ht : ContDiff ℝ 2 t := by unfold t; fun_prop
  have hK : ContDiff ℝ 2 (fun p => sideFactor (s p) (t p) / 4000000000) := by
    unfold sideFactor
    fun_prop
  change ContDiff ℝ 2 (fun p => polynomial (s p) (t p))
  unfold polynomial
  apply hK.mul
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul ((hs.sub contDiff_const).pow i)).mul (ht.pow j)

/-- The weighted product rule expressed only in terms of the polynomial
and its ordinary coordinate derivatives. -/
theorem laplacian_weight_mul {f : Plane → ℝ} {p : Plane}
    (hp : 0 < d p) (q : ℝ) (hf : ContDiffAt ℝ 2 f p) :
    laplacian (weight q * f) p = weight q p *
      (d p * (euler (euler f) p + (1 + 4 * q) * euler f p + flatLaplacian f p) +
        (2 * q * (1 - 2 * q) + 2 * q * (2 * q + 1) * d p) * f p) := by
  rw [show weight q * f = f * weight q from mul_comm _ _,
    KleinTrialProduct.laplacian_mul hp hf (weight_smooth hp _ _),
    laplacian_weight hp, laplacian_eq hp hf, inverse_gradient_weight hp]
  have hshift : weight (q + 1) p = weight q p * d p := by
    unfold weight
    rw [Real.rpow_add hp, Real.rpow_one]
  rw [map_smul, smul_eq_mul, hshift]
  unfold euler
  ring

theorem trialZ_weighted_polynomial : trialZ = weight (3 / 4) * vertexPolynomial := by
  funext p
  rw [OctagonTrialColumns.trialZ_eq_polynomial]
  change _ = d p ^ (3 / 4 : ℝ) * vertexPolynomial p
  have hd : 1 - (p.1 ^ 2 + p.2 ^ 2) = d p := by unfold d; ring
  rw [hd] <;> rfl

/-- The actual central trial branch has the marked polynomial load on the Klein disk. -/
theorem laplacian_trialZ {p : Plane} (hp : 0 < d p) :
    laplacian trialZ p = weight (3 / 4) p *
      (d p * (euler (euler vertexPolynomial) p + 4 * euler vertexPolynomial p +
        flatLaplacian vertexPolynomial p) +
          (-3 / 4 + (15 / 4) * d p) * vertexPolynomial p) := by
  rw [trialZ_weighted_polynomial, laplacian_weight_mul hp _ vertexPolynomial_smooth.contDiffAt]
  ring

/-- The differential polynomial in the shifted central load after removing the radial weight. -/
def shiftedVertexLoad (z : ℝ) (p : Plane) : ℝ :=
  d p * (euler (euler vertexPolynomial) p + 4 * euler vertexPolynomial p +
    flatLaplacian vertexPolynomial p) + (-3 / 4 + (15 / 4) * d p - z) * vertexPolynomial p

theorem shifted_trialZ {p : Plane} (hp : 0 < d p) (z : ℝ) :
    laplacian trialZ p - z * trialZ p = weight (3 / 4) p * shiftedVertexLoad z p := by
  rw [laplacian_trialZ hp, trialZ_weighted_polynomial]
  change _ - z * (weight (3 / 4) p * vertexPolynomial p) = _
  unfold shiftedVertexLoad
  ring

private theorem square_weight_area {p : Plane} (hp : 0 < d p) (a : ℝ) :
    areaDensity p * (weight (3 / 4) p * a) ^ 2 = a ^ 2 := by
  have hweight : weight (3 / 4) p ^ 2 = d p * Real.sqrt (d p) := by
    calc
      _ = d p ^ ((3 / 4 : ℝ) + 3 / 4) := by rw [pow_two, weight, Real.rpow_add hp]
      _ = d p ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = _ := by rw [Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [mul_pow, hweight, ← mul_assoc, areaDensity, one_div,
    inv_mul_cancel₀ (mul_ne_zero hp.ne' (Real.sqrt_pos.mpr hp).ne'), one_mul]

/-- Squaring the central branch cancels its radial weight against the native area density. -/
theorem trialZ_squared_density {p : Plane} (hp : 0 < d p) :
    areaDensity p * trialZ p ^ 2 = vertexPolynomial p ^ 2 := by
  rw [trialZ_weighted_polynomial]
  exact square_weight_area hp _

/-- The shifted squared load has the same weight cancellation in the native area density. -/
theorem shifted_trialZ_squared_density {p : Plane} (hp : 0 < d p) (z : ℝ) :
    areaDensity p * (laplacian trialZ p - z * trialZ p) ^ 2 = shiftedVertexLoad z p ^ 2 := by
  rw [shifted_trialZ hp]
  exact square_weight_area hp _

end Bolza.KYBall.KleinOctagonLoad

#print axioms Bolza.KYBall.KleinOctagonLoad.laplacian_weight_mul
#print axioms Bolza.KYBall.KleinOctagonLoad.laplacian_trialZ
#print axioms Bolza.KYBall.KleinOctagonLoad.trialZ_weighted_polynomial
#print axioms Bolza.KYBall.KleinOctagonLoad.shifted_trialZ
#print axioms Bolza.KYBall.KleinOctagonLoad.trialZ_squared_density
#print axioms Bolza.KYBall.KleinOctagonLoad.shifted_trialZ_squared_density
