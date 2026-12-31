/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassComplexTrial
import Bolza.KYBall.KYNativeZMassSum
import Bolza.KYBall.KYNativeZEllipseDensity
import Bolza.KYBall.KYNativeZDiskUniform

/-! Complex mass extension with the actual real-square trace. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassComplex

open Complex Set
open scoped ComplexConjugate
open KYNativeZEllipseDensity (densityC)
open KYNativeZEllipseDisk (diskC)
open KYNativeZMassComplexTrial (squareTrial squareTrial_real)
open KYNativeZMassSum (massIntegrand)
open private translate turn diskTrial from Bolza.KYBall.KYNativeZMassSum

def turnPartner (z : ℂ) : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + I) * z

theorem turn_partner (z : ℂ) : turnPartner (conj z) = conj (turn z) := by
  simp only [turnPartner, turn, map_mul, map_sub, map_one, conj_ofReal, conj_I, sub_neg_eq_add]

theorem translate_conj (z : ℂ) : translate (conj z) = conj (translate z) := by
  simp only [translate, map_div₀, map_sub, map_one, map_mul, conj_ofReal]

private theorem translate_in_disk {z : ℂ} (hz : ‖z‖ < 1) : ‖translate z‖ < 1 := by
  let v := Real.sqrt (Real.sqrt 2 - 1)
  let a : ℂ := z - v
  let b : ℂ := 1 - (v : ℂ) * z
  have hv : v ^ 2 < 1 := by
    have h₁ : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h₂ : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp only [v]
    rw [Real.sq_sqrt (sub_nonneg.mpr h₁)]
    linarith only [h₂]
  have hzSq : normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hz
  have hIdentity : normSq b - normSq a = (1 - v ^ 2) * (1 - normSq z) := by
    simp only [a, b, normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      one_re, one_im, mul_zero, zero_mul, sub_zero, add_zero, zero_sub]
    ring
  have hSq : normSq a < normSq b := by
    apply sub_pos.mp
    rw [hIdentity]
    exact mul_pos (sub_pos.mpr hv) (sub_pos.mpr hzSq)
  have hB : 0 < normSq b := (normSq_nonneg a).trans_lt hSq
  have hN : normSq (translate z) < 1 := by
    change normSq (a / b) < 1
    rw [normSq_div]
    exact (div_lt_one hB).mpr hSq
  rw [normSq_eq_norm_sq] at hN
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hN)

def massC (c : ℝ) (q t : ℂ) : ℂ :=
  let z := diskC c q t
  let w := diskC c q (-t)
  densityC c q t *
    (squareTrial (translate z) (translate w) +
      squareTrial (translate (turn z)) (translate (turnPartner w)) + squareTrial z w) / 3

theorem mass_real {c q t : ℝ} (hc : 3 ≤ c) (hq : q ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : massC c q t = (massIntegrand c (q, t) : ℂ) := by
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 3).trans hc
  let z := KYNativeZChart.disk c q t
  have hz : ‖z‖ < 1 := (KYNativeZDiskUniform.disk_norm_le hc hq ht).trans_lt (by norm_num)
  have hTurn : ‖turn z‖ < 1 := (KYNativeZMassRealGeometry.turned_klein z).1.trans_lt hz
  rw [massC, KYNativeZEllipseTrace.disk_real hc₀, KYNativeZEllipseTrace.disk_partner hc₀ hq ht,
    KYNativeZEllipseDensity.density_real hc₀ hq ht]
  change ((96 * KYNativeZArea.density c q t : ℝ) : ℂ) *
    (squareTrial (translate z) (translate (conj z)) +
      squareTrial (translate (turn z)) (translate (turnPartner (conj z))) +
      squareTrial z (conj z)) / 3 =
    ((96 * KYNativeZArea.density c q t *
    (diskTrial (translate z) ^ 2 + diskTrial (translate (turn z)) ^ 2 + diskTrial z ^ 2) / 3 : ℝ) : ℂ)
  rw [turn_partner z, translate_conj z, translate_conj (turn z),
    squareTrial_real _ (translate_in_disk hz), squareTrial_real _ (translate_in_disk hTurn),
    squareTrial_real _ hz]
  push_cast <;> rfl

end Bolza.KYBall.KYNativeZMassComplex

#print axioms Bolza.KYBall.KYNativeZMassComplex.turn_partner
#print axioms Bolza.KYBall.KYNativeZMassComplex.translate_conj
#print axioms Bolza.KYBall.KYNativeZMassComplex.mass_real
