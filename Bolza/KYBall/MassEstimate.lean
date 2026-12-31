/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.MassArithmetic
import Bolza.KYBall.MassIntegral

noncomputable section

namespace Bolza.KYBall.MassEstimate

open MeasureTheory MassIntegral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem response_pairing {d w f phi : X → ℝ} (hd : MemLp d 2 μ) (hw : MemLp w 2 μ)
    (hf : MemLp f 2 μ) {c lam r δ : ℝ}
    (hres : size (μ := μ) (fun p => c * lam * d p + 3 * w p) ≤ 0.85 * size (μ := μ) w)
    (hwbound : size (μ := μ) w ≤ 0.315 * r)
    (hfbound : size (μ := μ) f ≤ 0.30 + 0.62 * δ)
    (hcancel : (∫ p, w p * f p ∂μ) = ∫ p, w p * phi p ∂μ) :
    -(c * lam) * (∫ p, d p * f p ∂μ) ≤
      3 * (∫ p, w p * phi p ∂μ) + 0.85 * 0.315 * (0.30 + 0.62 * δ) * r := by
  have h := neg_le_abs (∫ p, (c * lam * d p + 3 * w p) * f p ∂μ)
  have hresLp : MemLp (fun p => c * lam * d p + 3 * w p) 2 μ :=
    (hd.const_mul (c * lam)).add (hw.const_mul 3)
  have hcs := abs_integral_mul_le hresLp hf
  have hbound : size (μ := μ) (fun p => c * lam * d p + 3 * w p) * size (μ := μ) f ≤
      0.85 * (0.315 * r) * (0.30 + 0.62 * δ) :=
    mul_le_mul (hres.trans (mul_le_mul_of_nonneg_left hwbound (by norm_num))) hfbound
      (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans
        (hres.trans (mul_le_mul_of_nonneg_left hwbound (by norm_num))))
  have hdf : Integrable (fun p => (c * lam) * (d p * f p)) μ :=
    (hd.integrable_mul hf).const_mul (c * lam)
  have hwf : Integrable (fun p => 3 * (w p * f p)) μ :=
    (hw.integrable_mul hf).const_mul 3
  have heq : (∫ p, (c * lam * d p + 3 * w p) * f p ∂μ) =
      c * lam * (∫ p, d p * f p ∂μ) + 3 * (∫ p, w p * phi p ∂μ) := by
    rw [integral_congr_ae (ae_of_all _ fun p => show
      (c * lam * d p + 3 * w p) * f p = (c * lam) * (d p * f p) + 3 * (w p * f p)
      by ring), integral_add hdf hwf, integral_const_mul, integral_const_mul, hcancel]
  have hcost := h.trans (hcs.trans (hbound.trans_eq (show
    0.85 * (0.315 * r) * (0.30 + 0.62 * δ) =
      0.85 * 0.315 * (0.30 + 0.62 * δ) * r by ring)))
  rw [heq] at hcost
  calc
    _ = 3 * (∫ p, w p * phi p ∂μ) +
        -(c * lam * (∫ p, d p * f p ∂μ) + 3 * (∫ p, w p * phi p ∂μ)) := by ring
    _ ≤ _ := add_le_add (le_refl _) hcost

theorem cross_pairing {d g : X → ℝ} (hd : MemLp d 2 μ) (hg : MemLp g 2 μ)
    {c lam r K : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (hd_bound : c * size (μ := μ) d ≤ 0.315 * r) (hg_bound : size (μ := μ) g ≤ K) :
    -(c * lam) * (∫ p, d p * g p ∂μ) ≤ lam * (0.315 * r) * K := by
  have hn := (neg_le_abs (∫ p, d p * g p ∂μ)).trans (abs_integral_mul_le hd hg)
  calc
    _ ≤ c * lam * (size (μ := μ) d * size (μ := μ) g) := by
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hn (mul_nonneg hc hlam)
    _ = lam * ((c * size (μ := μ) d) * size (μ := μ) g) := by ring
    _ ≤ lam * ((0.315 * r) * K) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hd_bound hg_bound (Real.sqrt_nonneg _)
          ((mul_nonneg hc (Real.sqrt_nonneg _)).trans hd_bound)) hlam
    _ = _ := (mul_assoc _ _ _).symm

/-- Combine the density-corrector and centring costs of KY. -/
theorem quartic_budget {c lam area N r h q j D : ℝ}
    (hc : 0.974 ≤ c) (hc1 : c ≤ 1) (hlam : 0 ≤ lam)
    (hUpper : lam ≤ 3838887282 / 1000000000) (harea : 12.56 ≤ area)
    (hN0 : 0 ≤ N) (hN : N ≤ 0.337) (hr : 0 ≤ r)
    (hh : h ≤ 3 * r / 2) (hj : j ≤ 0.378 ^ 2 * r * N * h)
    (hD0 : 0 ≤ D) (hD : c * D ≤ 0.315 * r) (hq : q ≤ D ^ 2 * 3.05) :
    c * lam * (j + q / area) ≤ 0.38 * r ^ 2 := by
  have ha : 0 < area := lt_of_lt_of_le (by norm_num) harea
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hj' : j ≤ (3 / 2 * 0.378 ^ 2 * N) * r ^ 2 := by
    refine hj.trans ?_
    calc
      _ ≤ (0.378 : ℝ) ^ 2 * r * N * (3 * r / 2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have hJ : c * j ≤ (3 / 2 * 0.378 ^ 2 * N) * r ^ 2 :=
    (mul_le_mul_of_nonneg_left hj' hc0.le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (by positivity :
        0 ≤ (3 / 2 * 0.378 ^ 2 * N) * r ^ 2))
  have hDs : c ^ 2 * D ^ 2 ≤ (0.315 * r) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc0.le hD0) hD 2
  have hQ : c * (q / area) ≤ (3.05 * 0.315 ^ 2 / (area * c)) * r ^ 2 := by
    apply (mul_le_mul_iff_of_pos_left (mul_pos ha hc0)).mp
    calc
      _ = c ^ 2 * q := by field_simp [ha.ne', hc0.ne'] <;> ring
      _ ≤ c ^ 2 * (D ^ 2 * 3.05) := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ ≤ (0.315 * r) ^ 2 * 3.05 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hDs (by norm_num)
      _ = _ := by field_simp [ha.ne', hc0.ne'] <;> ring
  calc
    _ = lam * (c * j + c * (q / area)) := by ring
    _ ≤ lam * (((3 / 2 * 0.378 ^ 2 * N) * r ^ 2) +
        (3.05 * 0.315 ^ 2 / (area * c)) * r ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hJ hQ) hlam
    _ = (lam * (3 / 2 * 0.378 ^ 2 * N + 3.05 * 0.315 ^ 2 / (area * c))) * r ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (MassArithmetic.quartic_coefficient hlam hUpper hN harea hc).le (sq_nonneg _)

theorem combine_budget {factor f g u center leading first second linear quartic : ℝ}
    (hf : -factor * f ≤ leading + first) (hg : -factor * g ≤ second)
    (hlinear : first + second ≤ linear)
    (hquartic : factor * (-u + center) ≤ quartic) :
    factor * (-f - g - u + center) ≤ leading + linear + quartic := by
  calc
    _ = (-factor * f + -factor * g) + factor * (-u + center) := by ring
    _ ≤ ((leading + first) + second) + quartic :=
      add_le_add (add_le_add hf hg) hquartic
    _ = (leading + (first + second)) + quartic := by ring
    _ ≤ _ := add_le_add (add_le_add (le_refl leading) hlinear) (le_refl quartic)

end Bolza.KYBall.MassEstimate
