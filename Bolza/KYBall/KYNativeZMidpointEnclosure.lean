/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMidpointScale
import Bolza.ThinPartVertexDenominator

/-! Seven ordinary Gauss terms enclose the KY midpoint normalization.
The values are the actual Euler integrals at the marked real argument. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMidpointEnclosure

open Finset Set MeasureTheory Polynomial
open ThinPartVertexEulerIntegral (euler euler_eq_series_of_summable_norm weightedTerm
  weightedTerm_norm_integral)
open ThinPartVertexDenominator (coefficient_bounds)
open ThinPartVertexBetaMoments (beta)
open KYInverseSchwarzRows (squareInverse lowerEuler upperEuler)
open KYNativeZMidpointScale (scale_eq_of_midpoint)
open SpectralTrace.BolzaTriangleGeometryBase (edgeMidpoint)
open ThinPartCayleySchwarz (toDisk)

private def gaussPartial (a b c : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, ordinaryHypergeometricCoefficient a b c n * x ^ n

private theorem euler_real_bounds (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hac : a < c) (hbc : b < c) (hb₁ : b ≤ 1)
    (N : ℕ) {l x r : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x) (hxr : x ≤ r) (hr : r < 1) :
    (euler a b c (x : ℂ)).re ∈
      Icc (gaussPartial a b c N l) (gaussPartial a b c N r + r ^ N / (1 - r)) := by
  let k := ordinaryHypergeometricCoefficient a b c
  let f (n : ℕ) := k n * x ^ n
  have hx := hl.trans hlx
  have hr₀ := hx.trans hxr
  have hCoeff (n : ℕ) : 0 ≤ k n ∧ k n ≤ 1 :=
    coefficient_bounds a b c ha hb (ha.trans hac) hac.le hb₁ n
  have hf₀ (n : ℕ) : 0 ≤ f n := mul_nonneg (hCoeff n).1 (pow_nonneg hx n)
  have hfr (n : ℕ) : f n ≤ r ^ n := by
    exact (mul_le_of_le_one_left (pow_nonneg hx n) (hCoeff n).2).trans
      (pow_le_pow_left₀ hx hxr n)
  have hGeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hr₀])
  have hf : Summable f := Summable.of_nonneg_of_le hf₀ hfr hGeom
  have hfTail : Summable (fun n => f (n + N)) := (summable_nat_add_iff N).2 hf
  have hGeomTail : Summable (fun n : ℕ => r ^ (n + N)) := (summable_nat_add_iff N).2 hGeom
  have hGeomSum : (∑' n : ℕ, r ^ (n + N)) = r ^ N / (1 - r) := by
    simp_rw [pow_add]
    rw [_root_.tsum_mul_right, tsum_geometric_of_lt_one hr₀ hr, div_eq_mul_inv, mul_comm]
  have hSeries : (euler a b c (x : ℂ)).re = ∑' n, f n := by
    have hdisk : ‖(x : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using hxr.trans_lt hr
    have hGap := sub_pos.mpr hbc
    have hNorm : Summable (fun n => ∫ t in (0 : ℝ)..1, ‖weightedTerm a b c (x : ℂ) n t‖) := by
      convert hf.mul_left (beta b (c - b)) using 1
      funext n
      rw [weightedTerm_norm_integral a b c ha hb hGap, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx]
      simp only [f, k, mul_assoc]
    rw [euler_eq_series_of_summable_norm a b c hb hGap _ hdisk hNorm]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_tsum,
      Complex.ofReal_re, f, k]
  rw [hSeries, ← hf.sum_add_tsum_nat_add N]
  constructor
  · exact (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hl hlx n) (hCoeff n).1).trans
      (le_add_of_nonneg_right (tsum_nonneg fun n => hf₀ (n + N)))
  · exact add_le_add
      (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx hxr n) (hCoeff n).1)
      ((hfTail.tsum_le_tsum (fun n => hfr (n + N)) hGeomTail).trans_eq hGeomSum)

private theorem sqrt_two_bounds :
    Real.sqrt 2 ∈ Icc (1414213562 / 10^9 : ℝ) (1414213563 / 10^9 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr (by norm_num)⟩

private theorem argument_bounds :
    (Real.sqrt 2 - 1) ^ 4 ∈ Icc (29437251 / 10^9 : ℝ) (29437252 / 10^9 : ℝ) := by
  have hl : (1414213562 / 10^9 : ℝ) - 1 ≤ Real.sqrt 2 - 1 :=
    sub_le_sub_right sqrt_two_bounds.1 _
  have hr : Real.sqrt 2 - 1 ≤ (1414213563 / 10^9 : ℝ) - 1 :=
    sub_le_sub_right sqrt_two_bounds.2 _
  exact ⟨(by norm_num : (29437251 / 10^9 : ℝ) ≤ (1414213562 / 10^9 - 1) ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) hl _),
    (pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1414213562 / 10^9 - 1).trans hl) hr _).trans
      (by norm_num)⟩

private theorem root_bounds :
    Real.sqrt (2 - Real.sqrt 2) ∈ Icc (765366864 / 10^9 : ℝ) (765366865 / 10^9 : ℝ) := by
  have hl := sub_le_sub_left sqrt_two_bounds.2 (2 : ℝ)
  have hr := sub_le_sub_left sqrt_two_bounds.1 (2 : ℝ)
  exact ⟨Real.le_sqrt_of_sq_le ((by norm_num : (765366864 / 10^9 : ℝ) ^ 2 ≤
      2 - 1414213563 / 10^9).trans hl),
    Real.sqrt_le_iff.mpr ⟨by norm_num, hr.trans (by norm_num)⟩⟩

set_option maxHeartbeats 800000 in
private theorem lower_row :
    (lowerEuler (((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 4)).re ∈
      Icc (1001063129114421 / 10^15 : ℝ) (1001063129170681 / 10^15 : ℝ) := by
  rw [← Complex.ofReal_pow, lowerEuler]
  have h := euler_real_bounds (1 / 8) (1 / 4) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    7 (by norm_num) argument_bounds.1 argument_bounds.2 (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [gaussPartial, sum_range_succ, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval]
  · refine h.2.trans ?_
    norm_num [gaussPartial, sum_range_succ, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval]

set_option maxHeartbeats 800000 in
private theorem upper_row :
    (upperEuler (((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 4)).re ∈
      Icc (1002482807706746 / 10^15 : ℝ) (1002482807811852 / 10^15 : ℝ) := by
  rw [← Complex.ofReal_pow, upperEuler]
  have h := euler_real_bounds (1 / 4) (3 / 8) (9 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    7 (by norm_num) argument_bounds.1 argument_bounds.2 (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [gaussPartial, sum_range_succ, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval]
  · refine h.2.trans ?_
    norm_num [gaussPartial, sum_range_succ, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval]

/-- The seven-term interval for the scale, with the marked midpoint
inverse identity as its physical premise. -/
theorem scale_bounds {C : ℝ} (hC : 0 < C)
    (hMid : squareInverse C (((Real.sqrt 2 - 1 : ℝ) : ℂ)) =
      toDisk UpperHalfPlane.I edgeMidpoint ^ 2) :
    C ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ) := by
  rw [scale_eq_of_midpoint hC hMid]
  let H := (lowerEuler (((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 4)).re
  let U := (upperEuler (((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 4)).re
  have hH : 0 < H := (by norm_num : (0 : ℝ) < 1001063129114421 / 10^15).trans_le lower_row.1
  have hU : 0 < U := (by norm_num : (0 : ℝ) < 1002482807706746 / 10^15).trans_le upper_row.1
  have hRatioLo : (1002482807706746 / 10^15 : ℝ) / (1001063129170681 / 10^15) ≤ U / H :=
    (div_le_div_iff₀ (by norm_num) hH).mpr
      (mul_le_mul upper_row.1 lower_row.2 hH.le hU.le)
  have hRatioHi : U / H ≤ (1002482807811852 / 10^15 : ℝ) / (1001063129114421 / 10^15) :=
    (div_le_div_iff₀ hH (by norm_num)).mpr
      (mul_le_mul upper_row.2 lower_row.1 (by norm_num) (by norm_num))
  change (1 + Real.sqrt (2 - Real.sqrt 2)) ^ 2 * (U / H) ^ 2 ∈ _
  constructor
  · calc
      _ ≤ (1 + 765366864 / 10^9 : ℝ) ^ 2 *
          ((1002482807706746 / 10^15 : ℝ) / (1001063129170681 / 10^15)) ^ 2 := by norm_num
      _ ≤ _ := mul_le_mul
        (pow_le_pow_left₀ (by norm_num) (add_le_add_right root_bounds.1 1) 2)
        (pow_le_pow_left₀ (by norm_num) hRatioLo 2) (sq_nonneg _) (sq_nonneg _)
  · calc
      _ ≤ (1 + 765366865 / 10^9 : ℝ) ^ 2 *
          ((1002482807811852 / 10^15 : ℝ) / (1001063129114421 / 10^15)) ^ 2 := mul_le_mul
        (pow_le_pow_left₀ (by positivity) (add_le_add_right root_bounds.2 1) 2)
        (pow_le_pow_left₀ (div_nonneg hU.le hH.le) hRatioHi 2) (sq_nonneg _) (sq_nonneg _)
      _ ≤ _ := by norm_num

end Bolza.KYBall.KYNativeZMidpointEnclosure

#print axioms Bolza.KYBall.KYNativeZMidpointEnclosure.scale_bounds
