/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassComplex
import Bolza.KYBall.KYNativeZMassAxisFormula
import Bolza.KYBall.KYNativeZEllipseDensitySlice

/-! A holomorphic mass integrand on a filled ellipse from the disk and shift caps. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassAnalytic

open Complex Set
open scoped ComplexConjugate
open ThinPartEllipseDomain (ellipse)
open ThinPartEllipseCorrection (frontier_bound)
open KYNativeZMassComplexTrial (klein squareTrial squareTrial_analytic)
open KYNativeZMassAxisFormula (denominator one_add_product)
open KYNativeZMassComplex (massC turnPartner turn_partner)
open KYNativeZEllipseDisk (diskC)
open KYNativeZEllipseDensity (densityC)
open private translate turn from Bolza.KYBall.KYNativeZMassSum

private def axisParameter : ℂ := (Real.sqrt (Real.sqrt 2 - 1) : ℝ)

def shift (z w : ℂ) : ℂ := (Real.sqrt 2 : ℂ) * axisParameter * (z + w)

private theorem parameter_norm_lt_one : ‖axisParameter‖ < 1 := by
  have h : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [axisParameter, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_lt' zero_lt_one).mpr (by norm_num; linarith only [h])

private theorem one_add_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have hz' : z = -1 := by linear_combination h
  rw [hz', norm_neg, norm_one] at hz
  exact (lt_irrefl _ hz)

private theorem translateDen_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - axisParameter * z ≠ 0 := by
  rw [sub_eq_add_neg]
  apply one_add_ne_zero_of_norm_lt
  rw [norm_neg, norm_mul]
  exact ((mul_le_mul_of_nonneg_right parameter_norm_lt_one.le (norm_nonneg z)).trans_lt
    (by simpa only [one_mul] using hz))

private theorem factor_denominator (z w : ℂ) :
    denominator axisParameter z w = (Real.sqrt 2 : ℂ) * (1 + z * w - shift z w) := by
  have hS : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast (show Real.sqrt 2 * Real.sqrt 2 = 2 by
      rw [← pow_two, Real.sq_sqrt (by norm_num)])
  have hV : 1 + axisParameter ^ 2 = (Real.sqrt 2 : ℂ) := by
    have hs : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hR : 1 + (Real.sqrt (Real.sqrt 2 - 1)) ^ 2 = Real.sqrt 2 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hs)]
      ring
    simpa only [axisParameter, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal hR
  rw [denominator, hV, mul_sub, shift, ← mul_assoc, ← mul_assoc, hS]

theorem disk_norm_le_of_klein {z w : ℂ} {X K : ℝ} (hX₀ : 0 ≤ X) (hX : X < 1)
    (hProduct : ‖z * w‖ ≤ X) (hKlein : ‖klein z w‖ ≤ K) :
    ‖z‖ ≤ K * (1 + X) / 2 := by
  have hDen := one_add_ne_zero_of_norm_lt (hProduct.trans_lt hX)
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hKlein
  have hDenCap : ‖1 + z * w‖ ≤ 1 + X := by
    have hAdd := norm_add_le (1 : ℂ) (z * w)
    rw [norm_one] at hAdd
    exact hAdd.trans (add_le_add le_rfl hProduct)
  rw [klein, norm_div, norm_mul, norm_ofNat] at hKlein
  have hScale := (div_le_iff₀ (norm_pos_iff.mpr hDen)).mp hKlein
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
    rw [mul_comm]
    exact hScale.trans (mul_le_mul_of_nonneg_left hDenCap hK₀))

private theorem translated_trial_analytic {f g : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hfNorm : ‖f p‖ < 1) (hgNorm : ‖g p‖ < 1)
    (hDen : ‖f p * g p‖ + ‖shift (f p) (g p)‖ < 1) :
    AnalyticAt ℂ (fun z => squareTrial (translate (f z)) (translate (g z))) p := by
  have hfD := translateDen_ne_zero hfNorm
  have hgD := translateDen_ne_zero hgNorm
  have hF : AnalyticAt ℂ (fun z => translate (f z)) p :=
    (hf.sub analyticAt_const).div (analyticAt_const.sub (analyticAt_const.mul hf)) hfD
  have hG : AnalyticAt ℂ (fun z => translate (g z)) p :=
    (hg.sub analyticAt_const).div (analyticAt_const.sub (analyticAt_const.mul hg)) hgD
  have hShift : ‖f p * g p - shift (f p) (g p)‖ < 1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le _ _).trans_lt (by simpa only [norm_neg] using hDen)
  have hD : denominator axisParameter (f p) (g p) ≠ 0 := by
    rw [factor_denominator, add_sub_assoc]
    exact mul_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
      (one_add_ne_zero_of_norm_lt hShift)
  apply squareTrial_analytic hF hG
  change 1 + KYNativeZMassAxisFormula.translate axisParameter (f p) *
    KYNativeZMassAxisFormula.translate axisParameter (g p) ≠ 0
  rw [one_add_product hfD hgD]
  exact div_ne_zero hD (mul_ne_zero hfD hgD)

private theorem turnPartner_norm (z : ℂ) : ‖turnPartner z‖ = ‖z‖ := by
  have h := congrArg (fun w : ℂ => ‖w‖) (turn_partner (conj z))
  simpa only [conj_conj, norm_conj, show ∀ w : ℂ, ‖turn w‖ = ‖w‖ from
    fun w => (KYNativeZMassRealGeometry.turned_klein w).1] using h

private theorem turn_product (z w : ℂ) : turn z * turnPartner w = z * w := by
  have hS : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    have hR : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    calc
      _ = (((Real.sqrt 2 / 2) ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ _).symm
      _ = (1 / 2 : ℂ) := by rw [hR]; norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  unfold turn turnPartner
  calc
    _ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 * (1 - Complex.I ^ 2) * (z * w) := by ring
    _ = z * w := by rw [hS, hI]; ring

set_option maxHeartbeats 1200000 in
/-- Frontier caps make each of the three trial columns holomorphic. -/
theorem trial_columns_analyticAt {r c X Y K : ℝ} {Q T : ℂ → ℂ}
    (hr : 1 < r) (hX₀ : 0 ≤ X) (hXY : X + Y < 1)
    (hK : K * (1 + X) / 2 < 1) (hX : X < 1)
    (hf : AnalyticOnNhd ℂ (fun p => diskC c (Q p) (T p)) (ellipse 0 1 r))
    (hg : AnalyticOnNhd ℂ (fun p => diskC c (Q p) (-T p)) (ellipse 0 1 r))
    (hCaps : ∀ p ∈ frontier (ellipse 0 1 r),
      let z := diskC c (Q p) (T p)
      let w := diskC c (Q p) (-T p)
      ‖z * w‖ ≤ X ∧ ‖klein z w‖ ≤ K ∧ ‖klein w z‖ ≤ K ∧
        ‖shift z w‖ ≤ Y ∧ ‖shift (turn z) (turnPartner w)‖ ≤ Y)
    {p : ℂ} (hp : p ∈ ellipse 0 1 r) :
    AnalyticAt ℂ (fun u => squareTrial (translate (diskC c (Q u) (T u)))
      (translate (diskC c (Q u) (-T u)))) p ∧
    AnalyticAt ℂ (fun u => squareTrial (translate (turn (diskC c (Q u) (T u))))
      (translate (turnPartner (diskC c (Q u) (-T u))))) p ∧
    AnalyticAt ℂ (fun u => squareTrial (diskC c (Q u) (T u)) (diskC c (Q u) (-T u))) p := by
  let f := fun p => diskC c (Q p) (T p)
  let g := fun p => diskC c (Q p) (-T p)
  have hfTurn : AnalyticOnNhd ℂ (fun p => turn (f p)) (ellipse 0 1 r) := fun p hp =>
    analyticAt_const.mul (hf p hp)
  have hgTurn : AnalyticOnNhd ℂ (fun p => turnPartner (g p)) (ellipse 0 1 r) := fun p hp =>
    analyticAt_const.mul (hg p hp)
  have hFrontF : ∀ p ∈ frontier (ellipse 0 1 r), ‖f p‖ ≤ K * (1 + X) / 2 := fun p hp =>
    disk_norm_le_of_klein hX₀ hX (hCaps p hp).1 (hCaps p hp).2.1
  have hFrontG : ∀ u ∈ frontier (ellipse 0 1 r), ‖g u‖ ≤ K * (1 + X) / 2 := by
    intro u hu
    have hProd : ‖g u * f u‖ ≤ X := by simpa only [mul_comm (g u) (f u)] using (hCaps u hu).1
    exact disk_norm_le_of_klein hX₀ hX hProd (hCaps u hu).2.2.1
  have hF := (frontier_bound f 0 1 r _ zero_lt_one hr hf hFrontF p hp).trans_lt hK
  have hG := (frontier_bound g 0 1 r _ zero_lt_one hr hg hFrontG p hp).trans_lt hK
  have hProduct := frontier_bound (fun u => f u * g u) 0 1 r X zero_lt_one hr
    (fun u hu => (hf u hu).mul (hg u hu)) (fun u hu => (hCaps u hu).1) p hp
  have hShiftA := frontier_bound (fun u => shift (f u) (g u)) 0 1 r Y zero_lt_one hr
    (fun u hu => analyticAt_const.mul ((hf u hu).add (hg u hu))) (fun u hu => (hCaps u hu).2.2.2.1) p hp
  have hShiftB := frontier_bound (fun u => shift (turn (f u)) (turnPartner (g u))) 0 1 r Y zero_lt_one hr
    (fun u hu => analyticAt_const.mul ((hfTurn u hu).add (hgTurn u hu))) (fun u hu => (hCaps u hu).2.2.2.2) p hp
  have hA := translated_trial_analytic (hf p hp) (hg p hp) hF hG
    ((add_le_add hProduct hShiftA).trans_lt hXY)
  have hB := translated_trial_analytic (hfTurn p hp) (hgTurn p hp)
    ((KYNativeZMassRealGeometry.turned_klein (f p)).1.trans_lt hF) ((turnPartner_norm (g p)).trans_lt hG)
    (by rw [turn_product]; exact (add_le_add hProduct hShiftB).trans_lt hXY)
  have hC := squareTrial_analytic (hf p hp) (hg p hp)
    (one_add_ne_zero_of_norm_lt (hProduct.trans_lt hX))
  exact ⟨hA, hB, hC⟩

set_option maxHeartbeats 1200000 in
-- The frontier transfers use the two marked disks and both translated columns.
theorem mass_analytic {r c X Y K : ℝ} {Q T : ℂ → ℂ}
    (hr : 1 < r) (hX₀ : 0 ≤ X) (hXY : X + Y < 1)
    (hK : K * (1 + X) / 2 < 1) (hX : X < 1)
    (hf : AnalyticOnNhd ℂ (fun p => diskC c (Q p) (T p)) (ellipse 0 1 r))
    (hg : AnalyticOnNhd ℂ (fun p => diskC c (Q p) (-T p)) (ellipse 0 1 r))
    (hDensity : AnalyticOnNhd ℂ (fun p => densityC c (Q p) (T p)) (ellipse 0 1 r))
    (hCaps : ∀ p ∈ frontier (ellipse 0 1 r),
      let z := diskC c (Q p) (T p)
      let w := diskC c (Q p) (-T p)
      ‖z * w‖ ≤ X ∧ ‖klein z w‖ ≤ K ∧ ‖klein w z‖ ≤ K ∧
        ‖shift z w‖ ≤ Y ∧ ‖shift (turn z) (turnPartner w)‖ ≤ Y) :
    AnalyticOnNhd ℂ (fun p => massC c (Q p) (T p)) (ellipse 0 1 r) := by
  intro p hp
  obtain ⟨hA, hB, hC⟩ := trial_columns_analyticAt hr hX₀ hXY hK hX hf hg hCaps hp
  exact ((hDensity p hp).mul ((hA.add hB).add hC)).div_const

end Bolza.KYBall.KYNativeZMassAnalytic

#print axioms Bolza.KYBall.KYNativeZMassAnalytic.disk_norm_le_of_klein
#print axioms Bolza.KYBall.KYNativeZMassAnalytic.trial_columns_analyticAt
#print axioms Bolza.KYBall.KYNativeZMassAnalytic.mass_analytic
