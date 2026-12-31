/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonTrialColumns

/-! Native Klein area substitution for the two trial column maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Bolza.KYBall.KleinColumnVolume

open MeasureTheory Set
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi)
open OctagonTrialColumns (swapZX swapXY upsilon swapDenominator swapDenominator_pos
  swapZX_defect swapXY_defect swapZX_involutive_on_disk swapXY_involutive)
open PaperSkeleton.SurfaceTheta.DoubleTrial
open KleinDensity (d)
open KleinNativeVolume (areaDensity)

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

private theorem upsilon_sq : upsilon ^ 2 = 1 - chi ^ 2 := by
  unfold upsilon
  apply Real.sq_sqrt
  have h := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hle := Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ 2 by norm_num)
  unfold chi
  nlinarith

private def zxMatrix (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  let L := swapDenominator p
  !![-(chi ^ 2) / L ^ 2, 0; chi * upsilon * p.2 / L ^ 2, chi / L]

private def zxD (p : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (zxMatrix p)).toContinuousLinearMap

private theorem zx_hasFDerivAt {p : Plane} (hp : 0 < d p) :
    HasFDerivAt swapZX (zxD p) p := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hL := (hx.const_mul upsilon).const_sub (1 : ℝ)
  change HasFDerivAt swapDenominator _ p at hL
  have hne := (swapDenominator_pos hp).ne'
  have hi := (hasDerivAt_inv hne).comp_hasFDerivAt p hL
  convert ((hx.const_sub upsilon).mul hi).prodMk ((hy.const_mul chi).mul hi) using 1
  · funext q
    exact Prod.ext (div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
  · apply ContinuousLinearMap.ext
    intro v
    change (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (zxMatrix p)) v = _
    rw [zxMatrix, Matrix.toLin_finTwoProd_apply]
    apply Prod.ext <;>
      simp [IsAddApply.add_apply, IsSubApply.sub_apply,
        IsNegApply.neg_apply, IsSMulApply.smul_apply, smul_eq_mul,
        Function.comp_def, div_eq_mul_inv, ← inv_pow] <;>
      field_simp [hne] <;> simp only [swapDenominator] <;>
      try ring <;> linear_combination -v.1 * upsilon_sq

private theorem zx_det (p : Plane) :
    LinearMap.det (zxD p).toLinearMap = -(chi ^ 3 / swapDenominator p ^ 3) := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (zxMatrix p)) = _
  rw [LinearMap.det_toLin]
  simp [zxMatrix, Matrix.det_fin_two, div_eq_mul_inv, ← inv_pow] <;> ring

private def xyMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹; (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]

private def xyD : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) xyMatrix).toContinuousLinearMap

private theorem xy_hasFDerivAt (p : Plane) : HasFDerivAt swapXY xyD p := by
  have he (q : Plane) : xyD q = swapXY q := by
    change Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) xyMatrix q = _
    rw [xyMatrix, Matrix.toLin_finTwoProd_apply]
    apply Prod.ext <;> simp [swapXY, div_eq_mul_inv] <;> ring
  exact (funext he) ▸ xyD.hasFDerivAt

private theorem xy_det : LinearMap.det xyD.toLinearMap = -1 := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    xyMatrix) = _
  rw [LinearMap.det_toLin]
  simp [xyMatrix, Matrix.det_fin_two, mul_neg, ← pow_two, inv_pow,
    Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)] <;> norm_num

private theorem zx_area {p : Plane} (hp : 0 < d p) :
    |LinearMap.det (zxD p).toLinearMap| * areaDensity (swapZX p) = areaDensity p := by
  have hL := swapDenominator_pos hp
  have hRoot : Real.sqrt (d (swapZX p)) =
      chi * Real.sqrt (d p) / swapDenominator p := by
    rw [swapZX_defect hL.ne', Real.sqrt_div (mul_nonneg (sq_nonneg _) hp.le),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq chi_pos.le, Real.sqrt_sq hL.le]
  rw [zx_det, abs_neg, abs_of_pos (div_pos (pow_pos chi_pos _) (pow_pos hL _))]
  unfold areaDensity
  rw [hRoot, swapZX_defect hL.ne']
  field_simp [hL.ne', chi_pos.ne', hp.ne', (Real.sqrt_pos.mpr hp).ne'] <;> ring

/-- The projective column swap preserves the native area integral. -/
theorem integral_swapZX {S : Set Plane} (hS : MeasurableSet S)
    (hd : ∀ p ∈ S, 0 < d p) (f : Plane → ℝ) :
    (∫ q in swapZX '' S, areaDensity q * f q) =
      ∫ p in S, areaDensity p * f (swapZX p) := by
  have hinj : InjOn swapZX S := by
    intro p hp q hq heq
    have h := congrArg swapZX heq
    rwa [swapZX_involutive_on_disk (hd p hp), swapZX_involutive_on_disk (hd q hq)] at h
  refine (integral_image_eq_integral_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    hS (fun p hp => (zx_hasFDerivAt (hd p hp)).hasFDerivWithinAt) hinj _).trans
      (setIntegral_congr_fun hS ?_)
  intro p hp
  change |LinearMap.det (zxD p).toLinearMap| * (areaDensity (swapZX p) * f (swapZX p)) = _
  rw [← mul_assoc, zx_area (hd p hp)]

/-- The orthogonal column swap preserves the same native area integral. -/
theorem integral_swapXY {S : Set Plane} (hS : MeasurableSet S) (f : Plane → ℝ) :
    (∫ q in swapXY '' S, areaDensity q * f q) =
      ∫ p in S, areaDensity p * f (swapXY p) := by
  have hinj : InjOn swapXY S := by
    intro p _ q _ heq
    have h := congrArg swapXY heq
    rwa [swapXY_involutive p, swapXY_involutive q] at h
  refine (integral_image_eq_integral_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    hS (fun p _ => (xy_hasFDerivAt p).hasFDerivWithinAt) hinj _).trans
      (setIntegral_congr_fun hS ?_)
  intro p _
  change |LinearMap.det xyD.toLinearMap| * (areaDensity (swapXY p) * f (swapXY p)) = _
  rw [xy_det, abs_neg, abs_one, one_mul, areaDensity, swapXY_defect, ← areaDensity]

end Bolza.KYBall.KleinColumnVolume

#print axioms Bolza.KYBall.KleinColumnVolume.integral_swapZX
#print axioms Bolza.KYBall.KleinColumnVolume.integral_swapXY
