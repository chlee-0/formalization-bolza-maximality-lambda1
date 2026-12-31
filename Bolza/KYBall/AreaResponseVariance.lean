/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.AreaResponseVarianceMoments
import Bolza.KYBall.FinalAlgebraArea
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace Bolza.KYBall.AreaResponseVariance

open MeasureTheory AreaResponseVarianceAlgebra AreaResponseVarianceMoments
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {S w wPlus wMinus : X → ℝ} {n : X → Triple} {x y : Triple}

/-- The even and odd decomposition of the uncentered density defect in KY. -/
structure Parts (μ : Measure X) (S w wPlus wMinus : X → ℝ) (n : X → Triple)
    (x y : Triple) : Prop where
  unit : ∀ᵐ p ∂μ, AreaResponseVarianceAlgebra.sq (n p) = 1
  decompose : ∀ᵐ p ∂μ, w p = wPlus p + wMinus p
  even_eq : ∀ᵐ p ∂μ, wPlus p = S p / 2 * dot (n p) (kernelApply x y (n p))
  odd_sq : ∀ᵐ p ∂μ, wMinus p ^ 2 = S p ^ 2 * dot (n p) (cross x y) ^ 2
  even_sq_integrable : Integrable (fun p => wPlus p ^ 2) μ
  odd_sq_integrable : Integrable (fun p => wMinus p ^ 2) μ
  mixed_integrable : Integrable (fun p => wPlus p * wMinus p) μ
  parity : (∫ p, wPlus p * wMinus p ∂μ) = 0

private theorem kernel_sum_integrable (hm : Moments μ S n) :
    Integrable (fun p => ∑ i, S p ^ 2 * kernelApply x y (n p) i ^ 2) μ :=
  integrable_finsetSum Finset.univ fun i _ => integrable_weighted_dot hm (kernel x y i)

private theorem weighted_majorant_integrable (hm : Moments μ S n) :
    Integrable (fun p => (1 / 4 : ℝ) * (∑ i, S p ^ 2 * kernelApply x y (n p) i ^ 2) +
      S p ^ 2 * dot (cross x y) (n p) ^ 2) μ :=
  ((kernel_sum_integrable (x := x) (y := y) hm).const_mul (1 / 4 : ℝ)).add
    (integrable_weighted_dot hm (cross x y))

private theorem uncentered_bound (hm : Moments μ S n)
    (hp : Parts μ S w wPlus wMinus n x y) :
    (∫ p, w p ^ 2 ∂μ) ≤
      ((AreaResponseVarianceAlgebra.sq x + AreaResponseVarianceAlgebra.sq y) ^ 2 +
        AreaResponseVarianceAlgebra.sq (cross x y)) / 6 * ∫ p, S p ^ 2 ∂μ := by
  have hmajor : ∀ᵐ p ∂μ, wPlus p ^ 2 + wMinus p ^ 2 ≤
      (1 / 4 : ℝ) * (∑ i, S p ^ 2 * kernelApply x y (n p) i ^ 2) +
        S p ^ 2 * dot (cross x y) (n p) ^ 2 := by
    filter_upwards [hp.unit, hp.even_eq, hp.odd_sq] with p hn he ho
    have hcs := dot_sq_le (n p) (kernelApply x y (n p))
    rw [hn, one_mul] at hcs
    have hscaled := mul_le_mul_of_nonneg_left hcs (_root_.sq_nonneg (S p / 2))
    rw [he, ho, show dot (n p) (cross x y) = dot (cross x y) (n p) by
      simp only [dot, mul_comm]]
    simp only [← Finset.mul_sum]
    unfold AreaResponseVarianceAlgebra.sq at hscaled
    nlinarith only [hscaled]
  calc
    _ = ∫ p, (wPlus p ^ 2 + wMinus p ^ 2) + 2 * (wPlus p * wMinus p) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp.decompose] with p hw
      rw [hw]
      ring
    _ = ∫ p, wPlus p ^ 2 + wMinus p ^ 2 ∂μ := by
      have hadd := integral_add (hp.even_sq_integrable.add hp.odd_sq_integrable)
        (hp.mixed_integrable.const_mul 2)
      simp only [Pi.add_apply] at hadd
      rw [hadd, integral_const_mul, hp.parity, mul_zero, add_zero]
    _ ≤ ∫ p, (1 / 4 : ℝ) * (∑ i, S p ^ 2 * kernelApply x y (n p) i ^ 2) +
        S p ^ 2 * dot (cross x y) (n p) ^ 2 ∂μ :=
      integral_mono_ae (hp.even_sq_integrable.add hp.odd_sq_integrable)
        (weighted_majorant_integrable hm) hmajor
    _ = _ := by
      have hadd := integral_add
        ((kernel_sum_integrable (x := x) (y := y) hm).const_mul (1 / 4 : ℝ))
        (integrable_weighted_dot hm (cross x y))
      rw [hadd, integral_const_mul, integral_weighted_kernel hm, integral_weighted_dot hm]
      ring

private theorem centered_eq [IsFiniteMeasure μ] (r : ℝ)
    (hArea : (∫ _ : X, (1 : ℝ) ∂μ) = 4 * Real.pi)
    (hw : Integrable w μ) (hwSq : Integrable (fun p => w p ^ 2) μ)
    (hMean : (∫ p, w p ∂μ) = r) :
    (∫ p, (w p - r / (4 * Real.pi)) ^ 2 ∂μ) =
      (∫ p, w p ^ 2 ∂μ) - r ^ 2 / (4 * Real.pi) := by
  let q : ℝ := r / (4 * Real.pi)
  have hc : μ.real Set.univ = 4 * Real.pi := by
    simpa only [integral_const, smul_eq_mul, mul_one] using hArea
  calc
    _ = ∫ p, (w p ^ 2 - (2 * q) * w p) + q ^ 2 ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by change (w p - q) ^ 2 = _; ring
    _ = _ := by
      have hadd := integral_add (hwSq.sub (hw.const_mul (2 * q)))
        (integrable_const (q ^ 2))
      simp only [Pi.sub_apply] at hadd
      rw [hadd, integral_sub hwSq (hw.const_mul (2 * q)), integral_const_mul, integral_const,
        smul_eq_mul, hc, hMean]
      dsimp only [q]
      field_simp [Real.pi_ne_zero] <;> ring

/-- The KY strict variance bound with the exact Bolza area and the input σ = .378. -/
theorem strict_of_moments [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (hRadius : AreaResponseVarianceAlgebra.sq x + AreaResponseVarianceAlgebra.sq y = r)
    (hArea : (∫ _ : X, (1 : ℝ) ∂μ) = 4 * Real.pi)
    (hMean : (∫ p, w p ∂μ) = r)
    (hw : Integrable w μ) (hwSq : Integrable (fun p => w p ^ 2) μ)
    (hS0 : ∀ᵐ p ∂μ, 0 ≤ S p) (hS : ∀ᵐ p ∂μ, S p ≤ 2 * (0.378 : ℝ) ^ 2)
    (hSInt : Integrable S μ) (hSSq : Integrable (fun p => S p ^ 2) μ)
    (hSMean : (∫ p, S p ∂μ) = 3)
    (hm : Moments μ S n) (hp : Parts μ S w wPlus wMinus n x y) :
    Real.sqrt (∫ p, (w p - r / (4 * Real.pi)) ^ 2 ∂μ) < 0.315 * r := by
  have hSsq : (∫ p, S p ^ 2 ∂μ) ≤ 6 * (0.378 : ℝ) ^ 2 := by
    calc
      _ ≤ ∫ p, (2 * (0.378 : ℝ) ^ 2) * S p ∂μ := by
        apply integral_mono_ae hSSq (hSInt.const_mul _)
        filter_upwards [hS0, hS] with p hp0 hpS
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hpS hp0
      _ = _ := by rw [integral_const_mul, hSMean]; ring
  have hBound := uncentered_bound hm hp
  rw [hRadius] at hBound
  have hProd := mul_le_mul_of_nonneg_left hSsq
    (show 0 ≤ (r ^ 2 + AreaResponseVarianceAlgebra.sq (cross x y)) / 6 by
      exact div_nonneg (add_nonneg (_root_.sq_nonneg _) (AreaResponseVarianceAlgebra.sq_nonneg _))
        (by norm_num))
  have hCross := cross_sq_le x y
  rw [hRadius] at hCross
  have hVar : (∫ p, (w p - r / (4 * Real.pi)) ^ 2 ∂μ) ≤
      (5 * (0.378 : ℝ) ^ 2 / 4 - 1 / (4 * Real.pi)) * r ^ 2 := by
    rw [centered_eq r hArea hw hwSq hMean]
    calc
      _ ≤ (r ^ 2 + AreaResponseVarianceAlgebra.sq (cross x y)) / 6 * (6 * (0.378 : ℝ) ^ 2) -
          r ^ 2 / (4 * Real.pi) := sub_le_sub_right (hBound.trans hProd) _
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left hCross (_root_.sq_nonneg (0.378 : ℝ))
        simp only [div_eq_mul_inv] at he ⊢
        nlinarith only [he]
  have hMargin : 5 * (0.378 : ℝ) ^ 2 / 4 - 1 / (4 * Real.pi) < (0.315 : ℝ) ^ 2 := by
    linarith only [FinalAlgebraArea.inv_area_lower]
  have hLt := hVar.trans_lt (mul_lt_mul_of_pos_right hMargin (pow_pos hr 2))
  apply (Real.sqrt_lt' (mul_pos (by norm_num : (0 : ℝ) < 0.315) hr)).2
  simpa only [mul_pow] using hLt

end Bolza.KYBall.AreaResponseVariance
