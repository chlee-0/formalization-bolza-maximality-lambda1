/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberSchwarzGerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Right half-plane positivity for the normalized Euler lower rows. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeChamberSchwarzEulerNonzero

open Complex MeasureTheory Set
open NativeChamberSchwarzGerms (Chart)
open ThinPartVertexEulerIntegral (base_pos base_slit integrand integrand_integrable kernel_nonneg euler)
open ThinPartVertexBetaMoments (beta beta_pos kernel kernel_integrable)

private theorem negative_power_re_pos (w : ℂ) (hw : 0 < w.re)
    (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) : 0 < (w^(-(a:ℂ))).re := by
  have hNe : w ≠ 0 := by intro h; simpa [h] using hw
  have hl : -(Real.pi/2) < w.arg := by
    apply lt_of_le_of_ne (neg_pi_div_two_le_arg_iff.2 (Or.inl hw.le))
    intro h
    exact hw.ne' (arg_eq_neg_pi_div_two_iff.1 h.symm).1
  have hu : w.arg < Real.pi/2 := by
    apply lt_of_le_of_ne (arg_le_pi_div_two_iff.2 (Or.inl hw.le))
    intro h
    exact hw.ne' (arg_eq_pi_div_two_iff.1 h).1
  have hAbs : |w.arg| < Real.pi/2 := abs_lt.mpr ⟨hl, hu⟩
  have hBound : |w.arg * (-a)| < Real.pi/2 := calc
    _ = a * |w.arg| := by rw [abs_mul, abs_neg, abs_of_nonneg ha, mul_comm]
    _ ≤ |w.arg| := mul_le_of_le_one_left (abs_nonneg _) ha₁
    _ < _ := hAbs
  rw [cpow_def_of_ne_zero hNe, exp_re]
  apply mul_pos (Real.exp_pos _)
  simp only [mul_im, neg_im, neg_re, ofReal_im, ofReal_re, neg_zero, mul_zero, zero_add, log_im]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hBound)

/-- The normalized Euler integral has strictly positive real part on its
half-plane for real top parameter between zero and one. -/
theorem euler_re_pos (a b c : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb : 0 < b) (hcb : 0 < c-b) (w : ℂ) (hw : w.re < 1) :
    0 < (euler a b c w).re := by
  let F : ℝ → ℝ := fun t => ((1-(t:ℂ)*w)^(-(a:ℂ))).re
  have hFpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < F t := by
    apply negative_power_re_pos _ _ a ha ha₁
    simpa only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      using base_pos w.re hw t ht
  have hc : ContinuousOn F (Icc (0 : ℝ) 1) := by
    intro t ht
    have hBase : Continuous (fun u : ℝ => (1:ℂ)-(u:ℂ)*w) := by fun_prop
    have hPow : ContinuousAt (fun z : ℂ => z^(-(a:ℂ))) (1-(t:ℂ)*w) :=
      continuousAt_cpow_const (base_slit w hw t ht)
    exact continuous_re.continuousAt.comp_continuousWithinAt
      (hPow.comp_continuousWithinAt (f := fun u : ℝ => (1:ℂ)-(u:ℂ)*w)
        (hBase.continuousOn t ht))
  obtain ⟨m, hm, hMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hc
  have hk := kernel_integrable b (c-b) hb hcb
  have hKF : IntervalIntegrable (fun t => kernel b (c-b) t * F t) volume 0 1 := by
    apply hk.mul_continuousOn
    rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hI := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hk.const_mul (F m)) hKF (fun t ht => by
      rw [mul_comm (F m)]
      exact mul_le_mul_of_nonneg_left (hMin ht) (kernel_nonneg b c t ht))
  rw [intervalIntegral.integral_const_mul] at hI
  have hBeta := beta_pos b (c-b) hb hcb
  have hPos : 0 < ∫ t in (0:ℝ)..1, kernel b (c-b) t * F t :=
    (mul_pos (hFpos m hm) hBeta).trans_le hI
  have hRe := Complex.reCLM.intervalIntegral_comp_comm
    (integrand_integrable a b c hb hcb w hw)
  simp only [Complex.reCLM_apply] at hRe
  unfold euler
  rw [Complex.div_ofReal_re, ← hRe]
  apply div_pos _ hBeta
  simpa only [integrand, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, F] using hPos

/-- In particular, none of the three actual lower rows vanishes anywhere
in its Euler half-plane. -/
theorem lower_ne_zero (q : Chart) (w : ℂ) (hw : w.re < 1) : q.lowerEuler w ≠ 0 := by
  have h : 0 ≤ q.a ∧ q.a ≤ 1 ∧ 0 < q.b ∧ 0 < q.c-q.b := by
    cases q <;> norm_num [Chart.a, Chart.b, Chart.c, Chart.alpha₂, Chart.alpha₃,
      Chart.order, Chart.secondOrder, Chart.thirdOrder]
  have hp := euler_re_pos q.a q.b q.c h.1 h.2.1 h.2.2.1 h.2.2.2 w hw
  change 0 < (q.lowerEuler w).re at hp
  intro hZero
  simpa [hZero] using hp

end Bolza.NativeChamberSchwarzEulerNonzero

#print axioms Bolza.NativeChamberSchwarzEulerNonzero.euler_re_pos
#print axioms Bolza.NativeChamberSchwarzEulerNonzero.lower_ne_zero
