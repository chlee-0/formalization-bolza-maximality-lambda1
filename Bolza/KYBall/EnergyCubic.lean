/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergyIntegral
import Bolza.KYBall.EnergyMargins

noncomputable section

namespace Bolza.KYBall.EnergyCubic

open MeasureTheory EnergyIntegral
open scoped BigOperators ComplexConjugate

theorem pairAt_one (B : ℂ → ℂ → ℝ) (a b : Fin 3 → ℂ) :
    pairAt 1 B a b = ∑ i, B (a i) (b i) := by
  classical
  unfold pairAt
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.one_apply, eq_comm]

theorem diagonal_bound (ν : ℂ) (a : Fin 3 → ℂ) :
    |pairAt 1 (lin ν) a a| ≤ ‖ν‖ * pairAt 1 base a a := by
  simp only [pairAt_one, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => lin_self_bound ν (a i))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Subtract the rotation-invariant zero and integrate the
nonnegative defect in the pointwise harmonic-direction bound. -/
theorem remaining_term (vol : Measure Ω) (νy : Ω → ℂ) (X : Ω → Fin 3 → ℂ)
    (wPlus cap : Ω → ℝ) (s D r : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hD : D < 1.779)
    (hνy : ∀ᵐ p ∂vol, ‖νy p‖ ≤ 0.378 * s)
    (hcap : ∀ᵐ p ∂vol, wPlus p ≤ cap p)
    (hW : Integrable (fun p => wPlus p * pairAt 1 (lin (νy p)) (X p) (X p)) vol)
    (hC : Integrable (fun p => cap p * pairAt 1 (lin (νy p)) (X p) (X p)) vol)
    (hDef : Integrable (fun p => (cap p - wPlus p) * pairAt 1 base (X p) (X p)) vol)
    (hzero : (∫ p, cap p * pairAt 1 (lin (νy p)) (X p) (X p) ∂vol) = 0)
    (hAvg : (∫ p, (cap p - wPlus p) * pairAt 1 base (X p) (X p) ∂vol) = D * r / 4) :
    2 * (∫ p, wPlus p * pairAt 1 (lin (νy p)) (X p) (X p) ∂vol) ≤ 0.35 * s * r := by
  have hp : ∀ᵐ p ∂vol, -((cap p - wPlus p) * pairAt 1 (lin (νy p)) (X p) (X p)) ≤
      (0.378 * s) * ((cap p - wPlus p) * pairAt 1 base (X p) (X p)) := by
    filter_upwards [hνy, hcap] with p hp hcp
    have hg : 0 ≤ pairAt 1 base (X p) (X p) := by
      rw [pairAt_one]
      exact Finset.sum_nonneg fun i _ => by rw [base_self]; positivity
    have hlower := (abs_le.mp ((diagonal_bound (νy p) (X p)).trans
      (mul_le_mul_of_nonneg_right hp hg))).1
    have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hlower) (sub_nonneg.mpr hcp)
    calc
      _ = (cap p - wPlus p) * (-pairAt 1 (lin (νy p)) (X p) (X p)) := by ring
      _ ≤ (cap p - wPlus p) * ((0.378 * s) * pairAt 1 base (X p) (X p)) := hmul
      _ = _ := by ring
  have hWC : Integrable (fun p => wPlus p * pairAt 1 (lin (νy p)) (X p) (X p) -
      cap p * pairAt 1 (lin (νy p)) (X p) (X p)) vol := hW.sub hC
  have hi := integral_mono_ae hWC (hDef.const_mul (0.378 * s)) (by
    filter_upwards [hp] with p hp'
    nlinarith only [hp'])
  rw [integral_sub hW hC, hzero, sub_zero, integral_const_mul, hAvg] at hi
  have hcost := EnergyMargins.cubic_cost hs hr hD
  linarith only [show 2 * (∫ p, wPlus p * pairAt 1 (lin (νy p)) (X p) (X p) ∂vol) ≤
    (1 / 2 : ℝ) * 0.378 * s * D * r by nlinarith only [hi], hcost]

end Bolza.KYBall.EnergyCubic
