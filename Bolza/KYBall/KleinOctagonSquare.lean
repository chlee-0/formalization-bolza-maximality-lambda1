/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.TrialCertificate.SquareChart
import Bolza.PaperSkeleton.SurfaceTheta.DoubleTrial.KleinNativeVolume

/-! The Klein-coordinate leg of the KY octagon quadrature. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinOctagonSquare

open Set
open PaperSkeleton.SurfaceTheta.DoubleTrial

local notation "Plane" => ThinPartFermi.Plane
local notation "S" => TrialCertificate.SquareChart.square

def chi : ℝ := Real.sqrt 2 - 1

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

def point (x : Plane) : Plane :=
  (Real.sqrt chi * x.1, chi * Real.sqrt chi * (x.1 * x.2))

def triangle : Set Plane :=
  {p | 0 < p.1 ∧ p.1 < Real.sqrt chi ∧ 0 < p.2 ∧ p.2 < chi * p.1}

theorem point_bijOn : BijOn point S triangle := by
  let a := Real.sqrt chi
  have ha : 0 < a := Real.sqrt_pos.mpr chi_pos
  have hb : 0 < chi * a := mul_pos chi_pos ha
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change 0 < a * x.1 ∧ a * x.1 < a ∧
      0 < (chi * a) * (x.1 * x.2) ∧ (chi * a) * (x.1 * x.2) < chi * (a * x.1)
    refine ⟨mul_pos ha hx.1.1, ?_, mul_pos hb (mul_pos hx.1.1 hx.2.1), ?_⟩
    · simpa only [mul_one] using mul_lt_mul_of_pos_left hx.1.2 ha
    · rw [← mul_assoc chi a x.1]
      exact mul_lt_mul_of_pos_left
        (by simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2.2 hx.1.1) hb
  · intro x hx y _ hxy
    have h₁ : a * x.1 = a * y.1 := congrArg Prod.fst hxy
    have h₂ : (chi * a) * (x.1 * x.2) = (chi * a) * (y.1 * y.2) := congrArg Prod.snd hxy
    have he : x.1 = y.1 := mul_left_cancel₀ ha.ne' h₁
    have hp := mul_left_cancel₀ hb.ne' h₂
    rw [← he] at hp
    exact Prod.ext he (mul_left_cancel₀ hx.1.1.ne' hp)
  · intro p hp
    change 0 < p.1 ∧ p.1 < a ∧ 0 < p.2 ∧ p.2 < chi * p.1 at hp
    have hd : 0 < chi * p.1 := mul_pos chi_pos hp.1
    refine ⟨(p.1 / a, p.2 / (chi * p.1)), ⟨⟨div_pos hp.1 ha,
      (div_lt_one ha).mpr hp.2.1⟩, ⟨div_pos hp.2.2.1 hd, (div_lt_one hd).mpr hp.2.2.2⟩⟩, ?_⟩
    apply Prod.ext
    · change a * (p.1 / a) = p.1
      field_simp [ha.ne']
    · change (chi * a) * ((p.1 / a) * (p.2 / (chi * p.1))) = p.2
      field_simp [ha.ne', chi_pos.ne', hp.1.ne']
      <;> ring

private def matrix (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt chi, 0; chi * Real.sqrt chi * x.2, chi * Real.sqrt chi * x.1]

def differential (x : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (matrix x)).toContinuousLinearMap

theorem point_hasFDerivAt (x : Plane) : HasFDerivAt point (differential x) x := by
  have hr := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)
  have h := (hr.const_mul (Real.sqrt chi)).prodMk ((hr.mul ht).const_mul (chi * Real.sqrt chi))
  change HasFDerivAt point _ x at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  change (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) (matrix x)) v = _
  rw [matrix, Matrix.toLin_finTwoProd_apply]
  apply Prod.ext <;> simp [smul_eq_mul] <;> ring

theorem determinant (x : Plane) : LinearMap.det (differential x).toLinearMap = chi ^ 2 * x.1 := by
  change LinearMap.det (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (matrix x)) = _
  rw [LinearMap.det_toLin]
  simp [matrix, Matrix.det_fin_two]
  have ha : Real.sqrt chi ^ 2 = chi := Real.sq_sqrt chi_pos.le
  linear_combination chi * x.1 * ha

/-- The geometric weight used in the square integrals before
multiplication by the orbit cardinality. -/
theorem area_weight (x : Plane) :
    LinearMap.det (differential x).toLinearMap * KleinNativeVolume.areaDensity (point x) =
      chi ^ 2 * x.1 / (KleinDensity.d (point x) * Real.sqrt (KleinDensity.d (point x))) := by
  simp only [determinant, KleinNativeVolume.areaDensity, div_eq_mul_inv, one_mul]

end Bolza.KYBall.KleinOctagonSquare

#print axioms Bolza.KYBall.KleinOctagonSquare.point_bijOn
#print axioms Bolza.KYBall.KleinOctagonSquare.point_hasFDerivAt
#print axioms Bolza.KYBall.KleinOctagonSquare.determinant
#print axioms Bolza.KYBall.KleinOctagonSquare.area_weight
