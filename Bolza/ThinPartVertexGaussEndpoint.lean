/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexBetaMoments
public import Mathlib.Analysis.Analytic.Binomial

/-! Actual Gauss endpoint Gamma identities, derived from the retained convergent
coefficient sums and their justified Beta moments. No global continuation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexGaussEndpoint
open Set MeasureTheory Complex Finset
open ThinPartVertexBetaMoments (kernel beta term)

theorem choose_asc (a : ℝ) (n : ℕ) :
    Ring.choose (a+n-1) n=(ascPochhammer ℝ n).eval a/(n.factorial:ℝ) := by
  rw [Ring.choose_eq_smul,Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  rw [show a+(n:ℝ)-1-n+1=a by ring]
  simp only [smul_eq_mul]
  ring

/-- The actual scalar binomial series is used only in its open convergence disk. -/
theorem binomial_hasSum (a t : ℝ) (ht : |t|<1) :
    HasSum (fun n => ((ascPochhammer ℝ n).eval a/(n.factorial:ℝ))*t^n)
      ((1-t)^(-a)) := by
  have hm : t∈Metric.eball (0:ℝ) (1:ENNReal) := by
    simpa only [←ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,Metric.mem_ball,
      Real.dist_eq,sub_zero] using ht
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum_sub hm
  have ht1 : 0≤1-t := by linarith [le_abs_self t]
  simpa only [sub_zero,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,choose_asc,
    Real.rpow_neg ht1,one_div] using hs

/-- The pointwise Euler integrand identification is restricted to0<t<1. -/
theorem summed_term (a b c t : ℝ) (ht : t∈Set.Ioo 0 1) :
    (∑' n,term a b c n t)=kernel b (c-a-b) t := by
  have hb := (binomial_hasSum a t (by rw [abs_of_pos ht.1];exact ht.2)).tsum_eq
  calc
    _ = kernel b (c-b) t*(∑' n,((ascPochhammer ℝ n).eval a/(n.factorial:ℝ))*t^n) := by
      rw [←tsum_mul_left]
      apply tsum_congr
      intro n
      unfold term
      ring
    _ = kernel b (c-b) t*(1-t)^(-a) := by rw [hb]
    _ = _ := by
      unfold kernel
      rw [mul_assoc,←Real.rpow_add (sub_pos.mpr ht.2)]
      congr 1
      congr 1
      ring

/-- Equality of totalized integrals by the beta-kernel identification;
actual integrability under positive parameters is proved separately below. -/
theorem summed_term_integral (a b c : ℝ) :
    (∫ t in (0:ℝ)..1,∑' n,term a b c n t)=beta b (c-a-b) := by
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro t ht
  exact summed_term a b c t ht

/-- The summed integrand is genuinely integrable under the positive Beta conditions. -/
theorem summed_term_integrable (a b c : ℝ) (hb : 0<b) (hd : 0<c-a-b) :
    IntervalIntegrable (fun t => ∑' n,term a b c n t) volume 0 1 := by
  apply (ThinPartVertexBetaMoments.kernel_integrable b (c-a-b) hb hd).congr_uIoo
  intro t ht
  rw [uIoo_of_le (by norm_num : (0:ℝ)≤1)] at ht
  exact (summed_term a b c t ht).symm

/-- The existing coefficient convergence and moment interchange suffice at1;
no endpoint limit or analytic continuation theorem is used. -/
theorem coefficient_sum_gamma (a b c : ℝ) (ha : 0<a) (hb : 0<b)
    (hcb : 0<c-b) (hd : 0<c-a-b)
    (hs : Summable (fun n => ordinaryHypergeometricCoefficient a b c n)) :
    (∑' n,ordinaryHypergeometricCoefficient a b c n)=
      Real.Gamma c*Real.Gamma (c-a-b)/(Real.Gamma (c-a)*Real.Gamma (c-b)) := by
  have hm := ThinPartVertexBetaMoments.endpoint_moment_of_summable a b c ha hb hcb hs
  rw [summed_term_integral] at hm
  have he : (∑' n,ordinaryHypergeometricCoefficient a b c n)=beta b (c-a-b)/beta b (c-b) := by
    apply (eq_div_iff (ThinPartVertexBetaMoments.beta_pos b (c-b) hb hcb).ne').2
    rw [hm]
    ring
  rw [he,ThinPartVertexBetaMoments.beta_eq_gamma _ _ hb hd,
    ThinPartVertexBetaMoments.beta_eq_gamma _ _ hb hcb]
  rw [show b+(c-a-b)=c-a by ring,show b+(c-b)=c by ring]
  have hg := (Real.Gamma_pos_of_pos hb).ne'
  field_simp

/-- The endpoint Gamma formula is attached to the actual retained h coefficients. -/
theorem h_coefficient_sum :
    (∑' n,ThinPartVertexCoefficientTail.coefficient n)=
      Real.Gamma (7/8)*Real.Gamma (1/2)/(Real.Gamma (25/48)*Real.Gamma (41/48)) := by
  have hs : Summable ThinPartVertexCoefficientTail.coefficient :=
    ThinPartVertexCoefficientTail.coefficient_tail_summable.comp_nat_add
  have hc : (fun n => ordinaryHypergeometricCoefficient (17/48:ℝ) (1/48) (7/8) n)=
      ThinPartVertexCoefficientTail.coefficient := by
    funext n
    norm_num [ThinPartVertexCoefficientTail.coefficient,ThinPartVertexChartConstants.a,
      ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c]
  have h := coefficient_sum_gamma (17/48) (1/48) (7/8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa only [hc] using hs)
  norm_num only at h
  simpa only [hc] using h

theorem H_coefficient_sum :
    (∑' n,ThinPartVertexHTail.coefficient n)=
      Real.Gamma (9/8)*Real.Gamma (1/2)/(Real.Gamma (47/48)*Real.Gamma (31/48)) := by
  have hs : Summable ThinPartVertexHTail.coefficient :=
    ThinPartVertexHTail.coefficient_tail_summable.comp_nat_add
  have hc : (fun n => ordinaryHypergeometricCoefficient (7/48:ℝ) (23/48) (9/8) n)=
      ThinPartVertexHTail.coefficient := by
    funext n
    norm_num [ThinPartVertexHTail.coefficient,ThinPartVertexChartConstants.a,
      ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2]
  have h := coefficient_sum_gamma (7/48) (23/48) (9/8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa only [hc] using hs)
  norm_num only at h
  simpa only [hc] using h

theorem h_endpoint_gamma : ThinPartVertexHypergeometric.h 1=
    ((Real.Gamma (7/8)*Real.Gamma (1/2)/(Real.Gamma (25/48)*Real.Gamma (41/48)):ℝ):ℂ) := by
  rw [ThinPartVertexCoefficientTail.endpoint_sum]
  have hs : Summable ThinPartVertexCoefficientTail.coefficient :=
    ThinPartVertexCoefficientTail.coefficient_tail_summable.comp_nat_add
  have he := h_coefficient_sum
  rw [hs.tsum_eq_zero_add,ThinPartVertexCoefficientTail.coefficient_zero] at he
  exact congrArg Complex.ofReal he

theorem H_endpoint_gamma : ThinPartVertexHypergeometric.H 1=
    ((Real.Gamma (9/8)*Real.Gamma (1/2)/(Real.Gamma (47/48)*Real.Gamma (31/48)):ℝ):ℂ) := by
  rw [ThinPartVertexHTail.endpoint_sum]
  have hs : Summable ThinPartVertexHTail.coefficient :=
    ThinPartVertexHTail.coefficient_tail_summable.comp_nat_add
  have he := H_coefficient_sum
  rw [hs.tsum_eq_zero_add,ThinPartVertexHTail.coefficient_zero] at he
  exact congrArg Complex.ofReal he

/-- Actual endpoint enclosures now bound the identified Gamma quotients. -/
theorem H_gamma_enclosure :
    1≤Real.Gamma (9/8)*Real.Gamma (1/2)/(Real.Gamma (47/48)*Real.Gamma (31/48)) ∧
    Real.Gamma (9/8)*Real.Gamma (1/2)/(Real.Gamma (47/48)*Real.Gamma (31/48))≤809/648 := by
  have h := ThinPartVertexHTail.endpoint_bounds
  rw [H_endpoint_gamma] at h
  simpa only [Complex.ofReal_re] using h.2


open ThinPartVertexChartConstants (a b c c2 k1 connectionA connectionB)

/-- Actual endpoint normalization of the source k1 constant. -/
theorem h_re_k1 : (-k1)*(ThinPartVertexHypergeometric.h 1).re=1 := by
  rw [h_endpoint_gamma,Complex.ofReal_re]
  norm_num [k1,a,b,c]
  have h1 := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<25/48)).ne'
  have h2 := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<41/48)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<7/8)).ne'
  have h4 := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2)).ne'
  field_simp

theorem connectionA_h : connectionA*(ThinPartVertexHypergeometric.h 1).re=
    (1+2*Real.sin (Real.pi/8))/(4*Real.sin (Real.pi/8)) := by
  have hp := ThinPartVertexChartConstants.connectionA_pos
  have hs : 0<Real.sin (Real.pi/8) := by
    simpa only [mul_one_div] using ThinPartVertexChartConstants.sine_positive (1/8) (by norm_num) (by norm_num)
  have hr := ThinPartVertexChartConstants.reflection_ratio
  rw [ThinPartVertexChartConstants.sine_product] at hr
  have he := (div_eq_div_iff hp.ne' (by positivity : (1/4+Real.sin (Real.pi/8)/2:ℝ)≠0)).mp hr
  have hm := congrArg (fun x : ℝ => x*(ThinPartVertexHypergeometric.h 1).re) he
  have hu := h_re_k1
  apply (eq_div_iff (by positivity : (4*Real.sin (Real.pi/8):ℝ)≠0)).2
  nlinarith [hu]

theorem second_sine_product :
    Real.sin (Real.pi*(17/48))*Real.sin (Real.pi*(1/48))=1/4-Real.sin (Real.pi/8)/2 := by
  have h := Real.cos_sub (Real.pi*(17/48)) (Real.pi*(1/48))
  have j := Real.cos_add (Real.pi*(17/48)) (Real.pi*(1/48))
  have hd : Real.pi*(17/48)-Real.pi*(1/48)=Real.pi/3 := by ring
  have hs : Real.pi*(17/48)+Real.pi*(1/48)=Real.pi/2-Real.pi/8 := by ring
  have hc := Real.cos_sub (Real.pi/2) (Real.pi/8)
  simp only [Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,zero_add] at hc
  rw [hd,Real.cos_pi_div_three] at h
  rw [hs,hc] at j
  nlinarith

/-- Reflection and recurrence normalize the same actual H endpoint. -/
theorem connectionB_H_ratio : connectionB*(ThinPartVertexHypergeometric.H 1).re=
    -(Real.sin (Real.pi*(17/48))*Real.sin (Real.pi*(1/48)))/Real.sin (Real.pi/8) := by
  have h17 := ThinPartVertexChartConstants.reflection_product (17/48) (by norm_num) (by norm_num)
  have h1 := ThinPartVertexChartConstants.reflection_product (1/48) (by norm_num) (by norm_num)
  have h8 := ThinPartVertexChartConstants.reflection_product (1/8) (by norm_num) (by norm_num)
  have h2 := Real.Gamma_mul_Gamma_one_sub (1/2:ℝ)
  norm_num at h17 h1 h8 h2
  have hsin : Real.sin (Real.pi*(1/2))=1 := by
    convert Real.sin_pi_div_two using 1 <;> congr 1 <;> ring
  rw [hsin] at h2
  norm_num at h2
  have hn := Real.Gamma_add_one (s:=(-1/8:ℝ)) (by norm_num)
  have hp := Real.Gamma_add_one (s:=(1/8:ℝ)) (by norm_num)
  norm_num at hn hp
  have hn' : Real.Gamma (-(1/8):ℝ)= -8*Real.Gamma (7/8:ℝ) := by linarith
  have hp' : Real.Gamma (9/8:ℝ)=Real.Gamma (1/8:ℝ)/8 := by linarith
  have hBexpr : connectionB=Real.Gamma (1/2)*Real.Gamma (-(1/8):ℝ)/
      (Real.Gamma (17/48)*Real.Gamma (1/48)) := by
    norm_num [connectionB,c2,a,b,c]
  rw [hBexpr,H_endpoint_gamma,Complex.ofReal_re,hn',hp']
  have gs := (ThinPartVertexChartConstants.sine_positive (1/8) (by norm_num) (by norm_num)).ne'
  have ga := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<17/48)).ne'
  have gb := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/48)).ne'
  have gc := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<47/48)).ne'
  have gd := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<31/48)).ne'
  have hab : (Real.Gamma (17/48)*Real.Gamma (31/48)*Real.sin (Real.pi*(17/48)))*
      (Real.Gamma (1/48)*Real.Gamma (47/48)*Real.sin (Real.pi*(1/48)))=
      (Real.Gamma (1/8)*Real.Gamma (7/8)*Real.sin (Real.pi*(1/8)))*
      (Real.Gamma (1/2)*Real.Gamma (1/2)) := by rw [h17,h1,h8,h2]
  have hs : Real.sin (Real.pi/8)≠0 := by simpa only [mul_one_div] using gs
  rw [show Real.pi*(17/48)=17*Real.pi/48 by ring] at hab
  simp only [mul_one_div] at hab
  field_simp
  nlinarith only [hab]

theorem connectionB_H : connectionB*(ThinPartVertexHypergeometric.H 1).re=
    (2*Real.sin (Real.pi/8)-1)/(4*Real.sin (Real.pi/8)) := by
  rw [connectionB_H_ratio,second_sine_product]
  ring

theorem endpoint_connection_sum :
    connectionA*(ThinPartVertexHypergeometric.h 1).re+
      connectionB*(ThinPartVertexHypergeometric.H 1).re=1 := by
  rw [connectionA_h,connectionB_H]
  have hs : Real.sin (Real.pi/8)≠0 := by
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
  field_simp
  ring

end Bolza.ThinPartVertexGaussEndpoint
