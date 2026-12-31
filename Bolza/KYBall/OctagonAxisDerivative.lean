/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! A real readout increasing along the upward axis gives an inward
imaginary sign on a left horizontal segment. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.OctagonAxisDerivative

open Set Filter Topology Complex

def axis (t : ℝ) : ℂ := (Real.exp t : ℂ) * I

theorem vertical_derivative {F : ℂ → ℂ} {D : ℂ} {t : ℝ}
    (hF : HasDerivAt F D (axis t)) :
    HasDerivAt (fun s : ℝ => (F (axis s)).re) (-(Real.exp t) * D.im) t := by
  have he := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_exp t)).mul_const I
  have hg := (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t he
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hval : Complex.reCLM
      ((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ D))
        (Complex.ofRealCLM (Real.exp t) * I)) = -(Real.exp t) * D.im := by
    change (((Real.exp t : ℂ) * I) * D).re = _
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
    ring
  rw [hval] at hr
  exact hr

/-- Mean value selects an axis point where the complex derivative points
toward positive imaginary part on moving left. -/
theorem exists_inward_derivative {F : ℂ → ℂ} {r : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hr : ContinuousOn r (Icc 0 τ)) (hmon : StrictMonoOn r (Icc 0 τ))
    (hF : ∀ t ∈ Ioo 0 τ, DifferentiableAt ℂ F (axis t))
    (haxis : ∀ t ∈ Icc 0 τ, F (axis t) = (r t : ℂ)) :
    ∃ t ∈ Ioo 0 τ, ∃ D : ℂ, HasDerivAt F D (axis t) ∧ D.im < 0 := by
  have hD (t : ℝ) (ht : t ∈ Ioo 0 τ) :
      HasDerivAt r (-(Real.exp t) * (deriv F (axis t)).im) t := by
    apply (vertical_derivative (hF t ht).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [haxis s (Ioo_subset_Icc_self hs), Complex.ofReal_re]
  have hdiff : DifferentiableOn ℝ r (Ioo 0 τ) :=
    fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hd⟩ := exists_deriv_eq_slope r hτ hr hdiff
  have hlt := hmon (left_mem_Icc.mpr hτ.le) (right_mem_Icc.mpr hτ.le) hτ
  have hp : 0 < deriv r t := by
    rw [hd, sub_zero]
    exact div_pos (sub_pos.mpr hlt) hτ
  rw [(hD t ht).deriv] at hp
  have hn := Real.exp_pos t
  have him : (deriv F (axis t)).im < 0 := by
    by_contra! hc
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hc)) hp
  exact ⟨t, ht, _, (hF t ht).hasDerivAt, him⟩

theorem eventually_im_pos_left {F : ℂ → ℂ} {D z : ℂ}
    (hF : HasDerivAt F D z) (hD : D.im < 0) (hz : (F z).im = 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < (F (z - (s : ℂ))).im := by
  let L (s : ℝ) := z - (s : ℂ)
  have hL : HasDerivAt L (-1 : ℂ) 0 := by
    simpa only [L, sub_eq_add_neg, Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).neg.const_add z)
  have hzero : L 0 = z := by simp [L]
  have hC : HasDerivAt (fun s => F (L s)) (-D) 0 := by
    have h := (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hL hzero.symm
    simpa [Function.comp_def, smul_eq_mul] using h
  let g (s : ℝ) := (F (L s)).im
  have hg : HasDerivAt g (-D.im) 0 := by
    simpa [g, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hC
  have hlim := hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hp := hlim.eventually (eventually_gt_nhds (neg_pos.mpr hD))
  have hg0 : g 0 = 0 := by simp [g, hzero, hz]
  filter_upwards [hp, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs hspos
  simp only [slope_def_field, hg0, sub_zero] at hs
  exact (div_pos_iff_of_pos_right hspos).mp hs

end Bolza.KYBall.OctagonAxisDerivative

#print axioms Bolza.KYBall.OctagonAxisDerivative.exists_inward_derivative
#print axioms Bolza.KYBall.OctagonAxisDerivative.eventually_im_pos_left
