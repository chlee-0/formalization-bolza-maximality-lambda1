/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.TrialCertificate.SquareChart

/-! Reparametrize the established first-sheet area substitution by the
positive square root of the first gnomonic ratio. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSquareChange

open Set MeasureTheory
open TrialCertificate.SquareChart (square point jacobian)
local notation "Plane" => ThinPartFermi.Plane

def parameter (x : Plane) : Plane := (x.1 ^ 2, x.2)

private theorem parameter_bijOn : BijOn parameter square square := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hlt : x.1 ^ 2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ hx.1.1.le zero_le_one).mpr hx.1.2
    exact ⟨⟨sq_pos_of_pos hx.1.1, hlt⟩, hx.2⟩
  · intro x hx y hy hxy
    have hq : x.1 ^ 2 = y.1 ^ 2 := congrArg (fun p : Plane => p.1) hxy
    have ht := congrArg (fun p : Plane => p.2) hxy
    change x.2 = y.2 at ht
    exact Prod.ext ((sq_eq_sq₀ hx.1.1.le hy.1.1.le).mp hq) ht
  · intro x hx
    have h := Real.sqrt_pos.mpr hx.1.1
    have hs := Real.sq_sqrt hx.1.1.le
    have hlt : Real.sqrt x.1 < 1 := (sq_lt_sq₀ h.le zero_le_one).mp (by simpa only [hs, one_pow] using hx.1.2)
    exact ⟨(Real.sqrt x.1, x.2), ⟨⟨h, hlt⟩, hx.2⟩, Prod.ext hs rfl⟩

private def parameterMatrix (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * x.1, 0; 0, 1]

private def differential (x : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (parameterMatrix x)).toContinuousLinearMap

private theorem parameter_hasFDerivAt (x : Plane) :
    HasFDerivAt parameter (differential x) x := by
  have hq := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)
  have h := (hq.mul hq).prodMk ht
  unfold parameter
  simp only [pow_two]
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  change (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (parameterMatrix x)) v = _
  rw [parameterMatrix, Matrix.toLin_finTwoProd_apply]
  apply Prod.ext <;> simp [smul_eq_mul] <;> ring

private theorem determinant (x : Plane) :
    LinearMap.det (differential x).toLinearMap = 2 * x.1 := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) (parameterMatrix x)) = _
  rw [LinearMap.det_toLin]
  simp [parameterMatrix, Matrix.det_fin_two]

private theorem square_open : IsOpen square := isOpen_Ioo.prod isOpen_Ioo

theorem square_substitution (f : Plane → ℝ) :
    (∫ x in square, f x) = ∫ x in square, (2 * x.1) * f (parameter x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul ((volume : Measure ℝ).prod volume)
    square_open.measurableSet
    (fun x _ => (parameter_hasFDerivAt x).hasFDerivWithinAt) parameter_bijOn.injOn f
  rw [parameter_bijOn.image_eq] at h
  refine h.trans (setIntegral_congr_fun square_open.measurableSet ?_)
  intro x hx
  change |LinearMap.det (differential x).toLinearMap| * f (parameter x) = _
  rw [determinant, abs_of_nonneg (mul_nonneg zero_le_two hx.1.1.le)]

/-- The integration weight for `(Z,X,Y)` with `X/Z = q²` and
`Y/Z = q²t`, in planar stereographic measure. -/
theorem first_sheet_substitution (f : Plane → ℝ) :
    (∫ z in ThinPartRealModel.coordinates '' ThinPartChamberTopology.domain, f z) =
      ∫ x in square, (2 * x.1 * jacobian (parameter x)) * f (point (parameter x)) := by
  rw [TrialCertificate.SquareChart.integral_substitution,
    square_substitution (fun x => jacobian x * f (point x))]
  simp only [mul_assoc]

end Bolza.KYBall.KYNativeZSquareChange

#print axioms Bolza.KYBall.KYNativeZSquareChange.square_substitution
#print axioms Bolza.KYBall.KYNativeZSquareChange.first_sheet_substitution
