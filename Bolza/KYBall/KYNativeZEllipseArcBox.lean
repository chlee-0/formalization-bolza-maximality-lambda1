/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseArc
import Bolza.S33PsiRoundedComplex

/-! Endpoint boxes for the rational arcs used by the KY frontier cover. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseArcBox

open Complex Set
open S33PsiRoundedComplex (ComplexBox point)
open S33PsiDyadicRounding (roundOut contains_roundOut)
open S33PsiIntervalArithmetic (Interval)
open KYNativeZEllipseArc (arc)
open ThinPartEllipseDomain (major minor)

private def cosine (u : ℚ) : ℚ := (1 - u ^ 2) / (1 + u ^ 2)
private def sine (u : ℚ) : ℚ := 2 * u / (1 + u ^ 2)

def arcBox (rho : ℚ) (positive : Bool) (lo hi : ℚ) : ComplexBox :=
  let a := (rho + rho⁻¹) / 4
  let b := (rho - rho⁻¹) / 4
  let xl := if positive then 1 / 2 + a * cosine hi else 1 / 2 - a * cosine lo
  let xu := if positive then 1 / 2 + a * cosine lo else 1 / 2 - a * cosine hi
  ⟨roundOut ⟨xl, xu⟩, roundOut ⟨b * sine lo, b * sine hi⟩⟩

def realBox (lo hi : ℚ) : ComplexBox :=
  ⟨roundOut ⟨lo, hi⟩, point 0⟩

private theorem cosine_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (1 - v ^ 2) / (1 + v ^ 2) ≤ (1 - u ^ 2) / (1 + u ^ 2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hSq := pow_le_pow_left₀ hu huv 2
  nlinarith only [hSq]

private theorem sine_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    2 * u / (1 + u ^ 2) ≤ 2 * v / (1 + v ^ 2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hprod : u * v ≤ 1 := (mul_le_mul huv hv (hu.trans huv) (by linarith)).trans
    (by linarith only [hv] : v * 1 ≤ (1 : ℝ))
  have h := mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hprod)
  nlinarith only [h]

theorem contains_arc {rho lo hi : ℚ} (hrho : 1 < (rho : ℝ))
    (hlo : 0 ≤ (lo : ℝ)) (hhi : (hi : ℝ) ≤ 1) (positive : Bool) {u : ℝ}
    (hu : u ∈ Icc (lo : ℝ) (hi : ℝ)) : (arcBox rho positive lo hi).Contains (arc rho positive u) := by
  have hnonneg := hlo.trans hu.1
  have hMajor := (ThinPartEllipseFrontier.axes_pos 0 1 (rho : ℝ) zero_lt_one hrho).1.le
  have hMinor := (ThinPartEllipseFrontier.axes_pos 0 1 (rho : ℝ) zero_lt_one hrho).2.le
  have hcLo := mul_le_mul_of_nonneg_left (cosine_anti hnonneg hu.2) hMajor
  have hcHi := mul_le_mul_of_nonneg_left (cosine_anti hlo hu.1) hMajor
  have hsLo := mul_le_mul_of_nonneg_left (sine_mono hlo hu.1 (hu.2.trans hhi)) hMinor
  have hsHi := mul_le_mul_of_nonneg_left (sine_mono hnonneg hu.2 hhi) hMinor
  have hAeq : major 0 1 (rho : ℝ) = ((rho : ℝ) + (rho : ℝ)⁻¹) / 4 := by
    unfold major
    ring
  have hBeq : minor 0 1 (rho : ℝ) = ((rho : ℝ) - (rho : ℝ)⁻¹) / 4 := by
    unfold minor
    ring
  refine ⟨contains_roundOut ?_, contains_roundOut ?_⟩
  · cases positive <;>
      simp only [arcBox, arc, Interval.Contains, add_re, ofReal_re, mul_re, I_re, I_im,
        ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Bool.false_eq_true, if_false, if_true]
    all_goals
      unfold cosine
      push_cast
      simp only [hAeq] at hcLo hcHi ⊢
      simp only [one_mul, neg_mul, neg_one_mul] at hcLo hcHi ⊢
      exact ⟨by linarith only [hcLo,hcHi], by linarith only [hcLo,hcHi]⟩
  · simp only [arcBox, arc, Interval.Contains, add_im, ofReal_im, mul_im, I_re, I_im,
      ofReal_re, mul_one, zero_mul, add_zero, zero_add]
    unfold sine
    push_cast
    simp only [hBeq] at hsLo hsHi ⊢
    exact ⟨hsLo, hsHi⟩

theorem contains_real {lo hi : ℚ} {t : ℝ} (ht : t ∈ Icc (lo : ℝ) (hi : ℝ)) :
    (realBox lo hi).Contains (t : ℂ) := by
  have h : (roundOut ⟨lo, hi⟩).Contains t := contains_roundOut (a := ⟨lo, hi⟩) ht
  have hZero : (point 0).Contains (0 : ℝ) := by
    simpa only [Rat.cast_zero] using S33PsiRoundedComplex.contains_point (0 : ℚ)
  exact ⟨by simpa only [realBox, ofReal_re] using h, by simpa only [realBox, ofReal_im] using hZero⟩

end Bolza.KYBall.KYNativeZEllipseArcBox

#print axioms Bolza.KYBall.KYNativeZEllipseArcBox.contains_arc
#print axioms Bolza.KYBall.KYNativeZEllipseArcBox.contains_real
