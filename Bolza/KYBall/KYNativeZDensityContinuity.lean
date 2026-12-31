/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZArea
import Bolza.KYBall.KYNativeZDiskUniform

/-! Continuity of the forward disk coordinate and density on the closed
integration square. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDensityContinuity

open Complex Set
open ThinPartFermi (Plane)
open KYNativeZChart (branch branch_eq disk length)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open KYNativeZArea (density)

local notation "unitSquare" => Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)

private theorem length_continuous : Continuous (fun p : Plane => length p.1 p.2) := by
  unfold length
  fun_prop

private theorem length_pos (p : Plane) : 0 < length p.1 p.2 :=
  Real.sqrt_pos.mpr (by positivity)

private theorem branch_continuous : Continuous (fun p : Plane => branch p.1 p.2) := by
  simp_rw [branch_eq]
  apply continuous_iff_continuousAt.mpr
  intro p
  have hDen : 1 + length p.1 p.2 ≠ 0 := (by linarith only [length_pos p] :
    (0 : ℝ) < 1 + length p.1 p.2).ne'
  have hFrac : ContinuousAt (fun x : Plane => x.1 ^ 2 / (1 + length x.1 x.2)) p :=
    (continuous_fst.continuousAt.pow 2).div
      (continuousAt_const.add length_continuous.continuousAt) hDen
  exact (Complex.continuous_ofReal.continuousAt.comp hFrac).mul
    (continuousAt_const.add
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt)))

private theorem lower_continuous {p : Plane} (hp : p ∈ unitSquare) :
    ContinuousAt (fun x : Plane => lowerEuler (branch x.1 x.2 ^ 4)) p := by
  have h := KYNativeZShortDensity.branch_fourth_re_lt_one hp.1 hp.2
  have ha := ThinPartVertexEulerIntegral.euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) _ h
  have hEuler : ContinuousAt lowerEuler (branch p.1 p.2 ^ 4) := ha.continuousAt
  exact ContinuousAt.comp (g := lowerEuler) (f := fun x : Plane => branch x.1 x.2 ^ 4)
    (x := p) hEuler (branch_continuous.continuousAt.pow 4)

private theorem upper_continuous {p : Plane} (hp : p ∈ unitSquare) :
    ContinuousAt (fun x : Plane => upperEuler (branch x.1 x.2 ^ 4)) p := by
  have h := KYNativeZShortDensity.branch_fourth_re_lt_one hp.1 hp.2
  have ha := ThinPartVertexEulerIntegral.euler_analytic_halfplane (1 / 4) (3 / 8) (9 / 8)
    (by norm_num) (by norm_num) (by norm_num) _ h
  have hEuler : ContinuousAt upperEuler (branch p.1 p.2 ^ 4) := ha.continuousAt
  exact ContinuousAt.comp (g := upperEuler) (f := fun x : Plane => branch x.1 x.2 ^ 4)
    (x := p) hEuler (branch_continuous.continuousAt.pow 4)

theorem disk_continuousAt {c : ℝ} (hc : 3 ≤ c) {p : Plane} (hp : p ∈ unitSquare) :
    ContinuousAt (fun x : Plane => disk c x.1 x.2) p := by
  have hC : 0 < c := by linarith only [hc]
  have hDen : 0 < c * (1 + length p.1 p.2) :=
    mul_pos hC (by linarith only [length_pos p])
  have hSq : ContinuousAt (fun x : Plane => Real.sqrt (c * (1 + length x.1 x.2))) p :=
    Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.mul (continuousAt_const.add length_continuous.continuousAt))
  have hArg : ContinuousAt (fun x : Plane => (1 + I * (x.2 : ℂ))) p := by fun_prop
  have hArgRe : 0 < (1 + I * (p.2 : ℂ)).re := by simp
  have hPower : ContinuousAt (fun z : ℂ => z ^ (2⁻¹ : ℂ)) (1 + I * (p.2 : ℂ)) :=
    continuousAt_cpow_const (mem_slitPlane_iff.mpr (Or.inl hArgRe))
  have hRoot : ContinuousAt (fun x : Plane => (1 + I * (x.2 : ℂ)) ^ (2⁻¹ : ℂ)) p :=
    ContinuousAt.comp (g := fun z : ℂ => z ^ (2⁻¹ : ℂ))
      (f := fun x : Plane => 1 + I * (x.2 : ℂ)) (x := p) hPower hArg
  have hH : lowerEuler (branch p.1 p.2 ^ 4) ≠ 0 := by
    have h := KYNativeZDiskUniform.lower_norm (KYNativeZGaussGeometry.argument_norm_le hp.1 hp.2)
    exact norm_ne_zero_iff.mp (by linarith only [h])
  unfold disk
  exact ((Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt).mul hRoot |>.div
    (Complex.continuous_ofReal.continuousAt.comp hSq)
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hDen).ne')).mul
      ((upper_continuous hp).div (lower_continuous hp) hH)

theorem density_continuousOn {c : ℝ} (hc : 3 ≤ c) :
    ContinuousOn (fun x : Plane => density c x.1 x.2) unitSquare := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have hW : ‖branch p.1 p.2 ^ 4‖ ≤ (9 / 125 : ℝ) :=
    KYNativeZGaussGeometry.argument_norm_le hp.1 hp.2
  have hH := KYNativeZDiskUniform.lower_norm hW
  have hDisk := KYNativeZDiskUniform.disk_norm_le hc hp.1 hp.2
  have hB : ‖1 - branch p.1 p.2 ^ 4‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have he' := (sub_eq_zero.mp he).symm
    rw [he', norm_one] at hW
    norm_num at hW
  have hGap : 0 < 1 - ‖disk c p.1 p.2‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hDisk 2
    linarith only [hsq]
  have hM : ContinuousAt (fun x : Plane => Real.sqrt (1 + x.2 ^ 2)) p := by fun_prop
  have hN := length_continuous.continuousAt (x := p)
  have hBCont : ContinuousAt (fun x : Plane => ‖1 - branch x.1 x.2 ^ 4‖) p :=
    (continuousAt_const.sub (branch_continuous.continuousAt.pow 4)).norm
  have hHCont := (lower_continuous hp).norm.pow 4
  have hDCont : ContinuousAt (fun x : Plane => (1 - ‖disk c x.1 x.2‖ ^ 2) ^ 2) p :=
    (continuousAt_const.sub ((disk_continuousAt hc hp).norm.pow 2)).pow 2
  have hm : Real.sqrt (1 + p.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hn := (length_pos p).ne'
  have hn' : 1 + length p.1 p.2 ≠ 0 := (by linarith only [length_pos p] :
    (0 : ℝ) < 1 + length p.1 p.2).ne'
  have hc' : c ≠ 0 := by linarith only [hc]
  have hh : ‖lowerEuler (branch p.1 p.2 ^ 4)‖ ≠ 0 := by linarith only [hH]
  have hDen :
      Real.sqrt (1 + p.2 ^ 2) * length p.1 p.2 * (1 + length p.1 p.2) *
        (c * ‖1 - branch p.1 p.2 ^ 4‖ * ‖lowerEuler (branch p.1 p.2 ^ 4)‖ ^ 4 *
          (1 - ‖disk c p.1 p.2‖ ^ 2) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hm hn) hn')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hc' hB) (pow_ne_zero 4 hh)) (pow_ne_zero 2 hGap.ne'))
  unfold density
  exact (continuousAt_const.mul continuous_fst.continuousAt).div
    (((hM.mul hN).mul (continuousAt_const.add hN)).mul
      (((continuousAt_const.mul hBCont).mul hHCont).mul hDCont)) hDen

end Bolza.KYBall.KYNativeZDensityContinuity

#print axioms Bolza.KYBall.KYNativeZDensityContinuity.disk_continuousAt
#print axioms Bolza.KYBall.KYNativeZDensityContinuity.density_continuousOn
