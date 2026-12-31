/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCollar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCollarIntegrals
open Real MeasureTheory intervalIntegral

def frequency (w : ℝ) : ℝ := Real.pi/(2*w)
def v (w r : ℝ) : ℝ := Real.cos (frequency w*r)
def vPrime (w r : ℝ) : ℝ := -Real.sin (frequency w*r)*frequency w
def psi (w r : ℝ) : ℝ := v w r/Real.sqrt (Real.cosh r)

theorem frequency_mul_width (w : ℝ) (hw : 0 < w) : frequency w*w = Real.pi/2 := by
  dsimp [frequency]
  field_simp [ne_of_gt hw,Real.pi_ne_zero] <;> ring

theorem endpoint_zero (w : ℝ) (hw : 0 < w) : v w (-w) = 0 ∧ v w w = 0 := by
  simp [v,mul_neg,frequency_mul_width w hw]

theorem v_derivative (w r : ℝ) : HasDerivAt (v w) (vPrime w r) r := by
  convert (Real.hasDerivAt_cos (frequency w*r)).comp r
    ((hasDerivAt_id r).const_mul (frequency w)) using 1 <;>
    first | rfl | simp [vPrime,Function.comp_def]

theorem psi_derivative (w r : ℝ) :
    HasDerivAt (psi w) ((vPrime w r-(1/2)*v w r*Real.tanh r)/Real.sqrt (Real.cosh r)) r := by
  have hc := (Real.hasDerivAt_cosh r).sqrt (ne_of_gt (Real.cosh_pos r))
  have hs : Real.sqrt (Real.cosh r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Real.cosh_pos r))
  convert (v_derivative w r).div hc hs using 1
  · rfl
  · rw [Real.tanh_eq_sinh_div_cosh]
    have hsq := Real.sq_sqrt (Real.cosh_pos r).le
    field_simp [hs,ne_of_gt (Real.cosh_pos r)]
    rw [hsq] <;> ring

theorem weighted_square (w r : ℝ) : psi w r^2*Real.cosh r = v w r^2 := by
  dsimp [psi]
  rw [div_pow,Real.sq_sqrt (Real.cosh_pos r).le,div_mul_cancel₀ _ (ne_of_gt (Real.cosh_pos r))]

theorem integral_v_square (w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, v w r^2) = w := by
  have hk : frequency w ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hw))
  have h := intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x^2)
    (a := -w) (b := w) hk
  rw [mul_neg,frequency_mul_width w hw,_root_.integral_cos_sq] at h
  simp only [Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_neg,Real.sin_neg] at h
  change (∫ r in -w..w, v w r^2) = w
  dsimp [v] at *
  rw [h]
  dsimp [frequency]
  field_simp [ne_of_gt hw,Real.pi_ne_zero] <;> ring

theorem integral_v (w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, v w r) = 4*w/Real.pi := by
  have hk : frequency w ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hw))
  have h := intervalIntegral.integral_comp_mul_left Real.cos (a := -w) (b := w) hk
  rw [mul_neg,frequency_mul_width w hw,_root_.integral_cos] at h
  simp only [Real.sin_pi_div_two,Real.sin_neg] at h
  change (∫ r in -w..w, Real.cos (frequency w*r)) = _
  rw [h]
  dsimp [frequency]
  field_simp [ne_of_gt hw,Real.pi_ne_zero] <;> ring

/-- The collar area density cancels exactly, before any surface change of variables. -/
theorem mass_integral (ell w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, ell*(psi w r^2*Real.cosh r)) = ell*w := by
  simp only [weighted_square]
  rw [intervalIntegral.integral_const_mul,integral_v_square w hw]

theorem v_nonnegative (w r : ℝ) (hw : 0 < w) (hr : r ∈ Set.Icc (-w) w) : 0 ≤ v w r := by
  apply Real.cos_nonneg_of_mem_Icc
  have hk : 0 ≤ frequency w := div_nonneg Real.pi_pos.le (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hr.1 hk
  have h2 := mul_le_mul_of_nonneg_left hr.2 hk
  rw [mul_neg,frequency_mul_width w hw] at h1
  rw [frequency_mul_width w hw] at h2
  exact ⟨h1,h2⟩

theorem integral_vPrime_square (w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, vPrime w r^2) = Real.pi^2/(4*w) := by
  have hk : frequency w ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hw))
  have h := intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x^2)
    (a := -w) (b := w) hk
  rw [mul_neg,frequency_mul_width w hw,_root_.integral_sin_sq] at h
  simp only [Real.cos_pi_div_two,Real.sin_pi_div_two,Real.cos_neg,Real.sin_neg] at h
  have he : (fun r => vPrime w r^2) = (fun r => Real.sin (frequency w*r)^2 * frequency w^2) := by
    funext r
    simp [vPrime,mul_pow]
  rw [he,intervalIntegral.integral_mul_const,h]
  dsimp [frequency]
  field_simp [ne_of_gt hw,Real.pi_ne_zero] <;> ring

/-- Primitive for the exact first-moment auxiliary integral. -/
def momentPrimitive (w r : ℝ) : ℝ :=
  (frequency w*Real.sin (frequency w*r)*Real.cosh r + v w r*Real.sinh r)/(1+frequency w^2)

theorem moment_derivative (w r : ℝ) :
    HasDerivAt (momentPrimitive w) (v w r*Real.cosh r) r := by
  have hs := (Real.hasDerivAt_sin (frequency w*r)).comp r ((hasDerivAt_id r).const_mul (frequency w))
  have h := (((hs.const_mul (frequency w)).mul (Real.hasDerivAt_cosh r)).add
    ((v_derivative w r).mul (Real.hasDerivAt_sinh r))).div_const (1+frequency w^2)
  have hn : 1+frequency w^2 ≠ 0 := ne_of_gt (by positivity)
  convert h using 1
  · rfl
  · dsimp [v,vPrime]
    field_simp [hn]
    <;> ring

theorem integral_v_cosh (w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, v w r*Real.cosh r) = 4*Real.pi*w*Real.cosh w/(4*w^2+Real.pi^2) := by
  have hv : Continuous (v w) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => moment_derivative w r) ((hv.mul Real.continuous_cosh).intervalIntegrable (μ := volume) (-w) w)
  change (∫ r in -w..w, v w r*Real.cosh r) = _
  rw [h]
  simp only [momentPrimitive,v,mul_neg,frequency_mul_width w hw,Real.sin_pi_div_two,
    Real.sin_neg,Real.cos_pi_div_two,Real.cos_neg,Real.cosh_neg,mul_zero,zero_mul,add_zero]
  dsimp [frequency]
  field_simp
  <;> ring


theorem v_continuous (w : ℝ) : Continuous (v w) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
theorem vPrime_continuous (w : ℝ) : Continuous (vPrime w) :=
  ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg).mul continuous_const

theorem tanh_derivative (r : ℝ) : HasDerivAt Real.tanh (1/(Real.cosh r)^2) r := by
  have h := (Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r) (ne_of_gt (Real.cosh_pos r))
  convert h using 1
  · funext x; exact Real.tanh_eq_sinh_div_cosh x
  · have he := Real.cosh_sq_sub_sinh_sq r
    field_simp [ne_of_gt (Real.cosh_pos r)]
    nlinarith [he]

theorem sech_continuous : Continuous (fun r : ℝ => 1/(Real.cosh r)^2) :=
  continuous_const.div (Real.continuous_cosh.pow 2) (fun r => pow_ne_zero 2 (ne_of_gt (Real.cosh_pos r)))

theorem tanh_square (r : ℝ) : Real.tanh r^2+1/(Real.cosh r)^2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have he := Real.cosh_sq_sub_sinh_sq r
  field_simp [ne_of_gt (Real.cosh_pos r)]
  nlinarith [he]

/-- The actual boundary zeros remove the integration-by-parts boundary term. -/
theorem cross_integral_zero (w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, 2*v w r*vPrime w r*Real.tanh r + v w r^2*(1/(Real.cosh r)^2)) = 0 := by
  have hu : Continuous (fun r => 2*v w r*vPrime w r) :=
    (continuous_const.mul (v_continuous w)).mul (vPrime_continuous w)
  have h := intervalIntegral.integral_deriv_mul_eq_sub
    (a := -w) (b := w) (u := fun r => v w r^2) (u' := fun r => 2*v w r*vPrime w r)
    (v := Real.tanh) (v' := fun r => 1/(Real.cosh r)^2)
    (fun r _ => by
      convert (v_derivative w r).pow 2 using 1 <;> first | rfl | simp)
    (fun r _ => tanh_derivative r) (hu.intervalIntegrable (μ := volume) (-w) w)
    (sech_continuous.intervalIntegrable (μ := volume) (-w) w)
  simpa [endpoint_zero w hw,mul_assoc] using h

/-- Algebra of the conjugated gradient keeps the exact sech² potential. -/
theorem energy_pointwise (w r : ℝ) :
    (vPrime w r-(1/2)*v w r*Real.tanh r)^2 =
      vPrime w r^2+(1/4+(1/4)*(1/(Real.cosh r)^2))*v w r^2 -
      (1/2)*(2*v w r*vPrime w r*Real.tanh r+v w r^2*(1/(Real.cosh r)^2)) := by
  have h := congrArg (fun t : ℝ => t*v w r^2) (tanh_square r)
  nlinarith [h]

/-- The actual derivative and collar area density give the source integration-by-parts identity. -/
theorem energy_integral (w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, (deriv (psi w) r)^2*Real.cosh r) =
      ∫ r in -w..w, vPrime w r^2+(1/4+(1/4)*(1/(Real.cosh r)^2))*v w r^2 := by
  have hpoint (r : ℝ) : (deriv (psi w) r)^2*Real.cosh r =
      (vPrime w r-(1/2)*v w r*Real.tanh r)^2 := by
    rw [(psi_derivative w r).deriv,div_pow,Real.sq_sqrt (Real.cosh_pos r).le,
      div_mul_cancel₀ _ (ne_of_gt (Real.cosh_pos r))]
  simp_rw [hpoint,energy_pointwise]
  have hmain : Continuous (fun r => vPrime w r^2+(1/4+(1/4)*(1/(Real.cosh r)^2))*v w r^2) := ((vPrime_continuous w).pow 2).add
    ((continuous_const.add (continuous_const.mul sech_continuous)).mul ((v_continuous w).pow 2))
  have ht : Continuous Real.tanh := continuous_iff_continuousAt.mpr (fun r => (tanh_derivative r).continuousAt)
  have hcross : Continuous (fun r => 2*v w r*vPrime w r*Real.tanh r+v w r^2*(1/(Real.cosh r)^2)) := (((continuous_const.mul (v_continuous w)).mul (vPrime_continuous w)).mul
    ht).add (((v_continuous w).pow 2).mul sech_continuous)
  rw [intervalIntegral.integral_sub (hmain.intervalIntegrable (μ := volume) (-w) w) ((hcross.const_mul (1/2)).intervalIntegrable (μ := volume) (-w) w),
    intervalIntegral.integral_const_mul,cross_integral_zero w hw,mul_zero,sub_zero]

theorem potential_bound (r : ℝ) : 1/4+(1/4)*(1/(Real.cosh r)^2) ≤ (1/2 : ℝ) := by
  have he := Real.cosh_sq_sub_sinh_sq r
  have hn : 0 < Real.cosh r^2 := sq_pos_of_pos (Real.cosh_pos r)
  have hle : 1/(Real.cosh r)^2 ≤ 1 := (div_le_iff₀ hn).mpr (by nlinarith [sq_nonneg (Real.sinh r)])
  linarith

theorem energy_upper (w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, (deriv (psi w) r)^2*Real.cosh r) ≤ w*(1/2+Real.pi^2/(4*w^2)) := by
  rw [energy_integral w hw]
  have hm : Continuous (fun r => vPrime w r^2+(1/4+(1/4)*(1/(Real.cosh r)^2))*v w r^2) := ((vPrime_continuous w).pow 2).add
    ((continuous_const.add (continuous_const.mul sech_continuous)).mul ((v_continuous w).pow 2))
  have hu : Continuous (fun r => vPrime w r^2+(1/2)*v w r^2) := ((vPrime_continuous w).pow 2).add (continuous_const.mul ((v_continuous w).pow 2))
  have h := intervalIntegral.integral_mono_on (by linarith : -w ≤ w) (hm.intervalIntegrable (μ := volume) (-w) w) (hu.intervalIntegrable (μ := volume) (-w) w)
    (fun r _ => by
      have hp := mul_le_mul_of_nonneg_right (potential_bound r) (sq_nonneg (v w r))
      linarith)
  have he : (∫ r in -w..w, vPrime w r^2+(1/2)*v w r^2) = w*(1/2+Real.pi^2/(4*w^2)) := by
    have ha : IntervalIntegrable (fun r => vPrime w r^2) volume (-w) w :=
      ((vPrime_continuous w).pow 2).intervalIntegrable (-w) w
    have hb : IntervalIntegrable (fun r => (1/2:ℝ)*v w r^2) volume (-w) w :=
      (continuous_const.mul ((v_continuous w).pow 2)).intervalIntegrable (-w) w
    rw [intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul,integral_vPrime_square w hw,integral_v_square w hw]
    field_simp [ne_of_gt hw]
    <;> ring
  exact h.trans_eq he


/-- Existing L2 Hölder supplies Cauchy--Schwarz on a genuine bounded real interval. -/
theorem interval_cauchy (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ r in a..b, f r*g r)^2 ≤ (∫ r in a..b, f r^2)*(∫ r in a..b, g r^2) := by
  let mu := volume.restrict (Set.Ioc a b)
  have hf2 : MemLp f (ENNReal.ofReal (2:ℝ)) mu := by
    simpa using (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ((hf.pow 2).intervalIntegrable (μ := volume) a b).1
  have hg2 : MemLp g (ENNReal.ofReal (2:ℝ)) mu := by
    simpa using (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr ((hg.pow 2).intervalIntegrable (μ := volume) a b).1
  have hcs : |∫ r, f r*g r ∂mu| ≤ Real.sqrt (∫ r, f r^2 ∂mu)*Real.sqrt (∫ r, g r^2 ∂mu) := by
    have hnorm := MeasureTheory.norm_integral_le_integral_norm (f := fun r => f r*g r) (μ := mu)
    have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf2 hg2
    have hholder' : (∫ r, ‖f r‖*‖g r‖ ∂mu) ≤ Real.sqrt (∫ r, f r^2 ∂mu)*Real.sqrt (∫ r, g r^2 ∂mu) := by
      simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs] using hholder
    exact (show |∫ r, f r*g r ∂mu| ≤ ∫ r, ‖f r‖*‖g r‖ ∂mu by
      simpa only [Real.norm_eq_abs,norm_mul] using hnorm).trans hholder'
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hcs
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg (fun r => sq_nonneg (f r))),
    Real.sq_sqrt (integral_nonneg (fun r => sq_nonneg (g r)))] at hsq
  simpa only [intervalIntegral.integral_of_le hab,mu] using hsq

/-- The source's weighted first-moment estimate, with no surface integral assumed. -/
theorem moment_bound (w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, v w r*Real.sqrt (Real.cosh r))^2 ≤
      16*w^2*Real.cosh w/(4*w^2+Real.pi^2) := by
  let f := fun r => Real.sqrt (v w r)
  let g := fun r => Real.sqrt (v w r)*Real.sqrt (Real.cosh r)
  have hab : -w ≤ w := by linarith
  have h := interval_cauchy f g (v_continuous w).sqrt
    ((v_continuous w).sqrt.mul Real.continuous_cosh.sqrt) (-w) w hab
  have ha : (∫ r in -w..w, f r^2) = ∫ r in -w..w, v w r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact Real.sq_sqrt (v_nonnegative w r hw hr)
  have hb : (∫ r in -w..w, g r^2) = ∫ r in -w..w, v w r*Real.cosh r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (v_nonnegative w r hw hr),Real.sq_sqrt (Real.cosh_pos r).le]
  have hc : (∫ r in -w..w, f r*g r) = ∫ r in -w..w, v w r*Real.sqrt (Real.cosh r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    dsimp [f,g]
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (v_nonnegative w r hw hr)]
  rw [ha,hb,hc,integral_v w hw,integral_v_cosh w hw] at h
  have hp : (4*w/Real.pi)*(4*Real.pi*w*Real.cosh w/(4*w^2+Real.pi^2)) =
      16*w^2*Real.cosh w/(4*w^2+Real.pi^2) := by field_simp [Real.pi_ne_zero] <;> ring
  rwa [hp] at h

/-- Actual weighted psi first moment, including the unnormalized circumference ell. -/
theorem collar_moment_bound (ell w : ℝ) (hw : 0 < w) :
    (∫ r in -w..w, ell*psi w r*Real.cosh r)^2 ≤
      ell^2*16*w^2*Real.cosh w/(4*w^2+Real.pi^2) := by
  have hp (r : ℝ) : ell*psi w r*Real.cosh r = ell*(v w r*Real.sqrt (Real.cosh r)) := by
    have hs : Real.sqrt (Real.cosh r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Real.cosh_pos r))
    dsimp [psi]
    field_simp [hs]
    rw [Real.sq_sqrt (Real.cosh_pos r).le]
  simp_rw [hp]
  rw [intervalIntegral.integral_const_mul,mul_pow]
  have h := mul_le_mul_of_nonneg_left (moment_bound w hw) (sq_nonneg ell)
  convert h using 1 <;> ring


/-- All 1D budgets feed the actual strict endpoint; only the surface variational adapter remains external. -/
theorem one_dimensional_rayleigh (lambda ell : ℝ) (hlambda : 0 ≤ lambda) (hell : 0 < ell)
    (hmax : ell ≤ 31/20)
    (hvar : lambda*((∫ r in -ThinPartCollar.width..ThinPartCollar.width,
        ell*(psi ThinPartCollar.width r^2*Real.cosh r)) -
        (∫ r in -ThinPartCollar.width..ThinPartCollar.width,
          ell*psi ThinPartCollar.width r*Real.cosh r)^2/(4*Real.pi)) ≤
      ∫ r in -ThinPartCollar.width..ThinPartCollar.width,
        ell*((deriv (psi ThinPartCollar.width) r)^2*Real.cosh r)) :
    0 < (∫ r in -ThinPartCollar.width..ThinPartCollar.width,
        ell*(psi ThinPartCollar.width r^2*Real.cosh r)) -
        (∫ r in -ThinPartCollar.width..ThinPartCollar.width,
          ell*psi ThinPartCollar.width r*Real.cosh r)^2/(4*Real.pi) ∧
      lambda < 3823719/1000000 := by
  have hw : 0 < ThinPartCollar.width := by norm_num [ThinPartCollar.width]
  apply ThinPartCollar.collar_budget_rayleigh lambda ell (4*Real.pi) _ _ _ hlambda hell hmax rfl
    (mass_integral ell ThinPartCollar.width hw) (collar_moment_bound ell ThinPartCollar.width hw) ?_ hvar
  rw [intervalIntegral.integral_const_mul,mass_integral ell ThinPartCollar.width hw]
  simpa only [ThinPartCollar.numerator,mul_assoc] using
    mul_le_mul_of_nonneg_left (energy_upper ThinPartCollar.width hw) hell.le


end Bolza.ThinPartCollarIntegrals
