/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexContinuationObstruction

/-! A separate Euler integral with genuine integrability on Re(w)<1.
Half-plane holomorphy and local overlap are derived; full cut-plane and
physical/runtime branch matching remain separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexEulerIntegral
open Set MeasureTheory Complex Filter Topology
open ThinPartVertexBetaMoments (kernel beta term)

def integrand (a b c : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (kernel b (c-b) t:ℂ)*(1-(t:ℂ)*w)^(-(a:ℂ))

def euler (a b c : ℝ) (w : ℂ) : ℂ :=
  (∫ t in (0:ℝ)..1,integrand a b c w t)/(beta b (c-b):ℂ)

def realEuler (a b c x : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1,kernel b (c-b) t*(1-t*x)^(-a))/beta b (c-b)

def hEuler : ℂ → ℂ := euler (17/48) (1/48) (7/8)
def HEuler : ℂ → ℂ := euler (7/48) (23/48) (9/8)

theorem base_pos (x : ℝ) (hx : x<1) (t : ℝ) (ht : t∈Icc 0 1) : 0<1-t*x := by
  by_cases h : x≤0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 h]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (le_of_not_ge h)]

theorem base_slit (w : ℂ) (hw : w.re<1) (t : ℝ) (ht : t∈Icc 0 1) :
    1-(t:ℂ)*w∈slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  simpa using base_pos w.re hw t ht

theorem kernel_cast_integrable (b c : ℝ) (hb : 0<b) (hcb : 0<c-b) :
    IntervalIntegrable (fun t => (kernel b (c-b) t:ℂ)) volume 0 1 := by
  rw [intervalIntegrable_iff]
  exact IntegrableOn.iff_ofReal.mp ((intervalIntegrable_iff).mp
    (ThinPartVertexBetaMoments.kernel_integrable b (c-b) hb hcb))

theorem integrand_integrable (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b)
    (w : ℂ) (hw : w.re<1) : IntervalIntegrable (integrand a b c w) volume 0 1 := by
  apply (kernel_cast_integrable b c hb hcb).mul_continuousOn
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
  intro t ht
  have hbase : Continuous (fun u : ℝ => (1:ℂ)-(u:ℂ)*w) := by fun_prop
  have hpow : ContinuousAt (fun v : ℂ => v^(-(a:ℂ))) (1-(t:ℂ)*w) :=
    continuousAt_cpow_const (base_slit w hw t ht)
  exact hpow.comp_continuousWithinAt (f:=fun u : ℝ => (1:ℂ)-(u:ℂ)*w) (hbase.continuousOn t ht)

theorem real_integrand_integrable (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b)
    (x : ℝ) (hx : x<1) :
    IntervalIntegrable (fun t => kernel b (c-b) t*(1-t*x)^(-a)) volume 0 1 := by
  apply (ThinPartVertexBetaMoments.kernel_integrable b (c-b) hb hcb).mul_continuousOn
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
  apply ContinuousOn.rpow_const (by fun_prop)
  intro t ht
  exact Or.inl (base_pos x hx t ht).ne'

theorem integrand_ofReal (a b c x : ℝ) (hx : x<1) (t : ℝ) (ht : t∈Icc 0 1) :
    integrand a b c (x:ℂ) t=((kernel b (c-b) t*(1-t*x)^(-a):ℝ):ℂ) := by
  have hb := (base_pos x hx t ht).le
  simp only [integrand,Complex.ofReal_mul,Complex.ofReal_cpow hb,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg]

theorem euler_ofReal (a b c x : ℝ) (hx : x<1) :
    euler a b c (x:ℂ)=(realEuler a b c x:ℂ) := by
  unfold euler realEuler
  rw [Complex.ofReal_div,←intervalIntegral.integral_ofReal]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
  exact integrand_ofReal a b c x hx t ht

theorem kernel_nonneg (b c t : ℝ) (ht : t∈Icc 0 1) : 0≤kernel b (c-b) t := by
  unfold kernel
  exact mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)

/-- A positive quantitative lower bound, including the negative real arguments beyond the series disk. -/
theorem realEuler_lower (a b c x : ℝ) (ha : 0≤a) (hb : 0<b) (hcb : 0<c-b) (hx : x<1) :
    (1+|x|)^(-a)≤realEuler a b c x := by
  have hk := ThinPartVertexBetaMoments.kernel_integrable b (c-b) hb hcb
  have hi := real_integrand_integrable a b c hb hcb x hx
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (hk.const_mul ((1+|x|)^(-a))) hi (fun t ht => ?_)
  · rw [intervalIntegral.integral_const_mul] at hm
    unfold realEuler
    exact (le_div_iff₀ (ThinPartVertexBetaMoments.beta_pos b (c-b) hb hcb)).2 hm
  · have ht1 : |t*x|≤|x| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have hbase : 1-t*x≤1+|x| := by linarith [neg_abs_le (t*x)]
    have hp := Real.rpow_le_rpow_of_nonpos (base_pos x hx t ht) hbase (neg_nonpos.mpr ha)
    nlinarith [mul_le_mul_of_nonneg_right hp (kernel_nonneg b c t ht)]

theorem realEuler_pos (a b c x : ℝ) (ha : 0≤a) (hb : 0<b) (hcb : 0<c-b) (hx : x<1) :
    0<realEuler a b c x :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (realEuler_lower a b c x ha hb hcb hx)

theorem euler_zero (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b) : euler a b c 0=1 := by
  have he : (∫ t in (0:ℝ)..1,integrand a b c 0 t)=(beta b (c-b):ℂ) := by
    simp only [integrand,mul_zero,sub_zero,one_cpow,mul_one]
    exact intervalIntegral.integral_ofReal
  rw [euler,he,div_self (Complex.ofReal_ne_zero.mpr (ThinPartVertexBetaMoments.beta_pos b (c-b) hb hcb).ne')]

/-- The same actual obstruction argument receives positive Euler values, in place of raw junk zeros. -/
theorem obstruction_model :
    0<(hEuler (-(4569760000/1214767763:ℂ))).re ∧
    0<(HEuler (-(4569760000/1214767763:ℂ))).re := by
  have hx : (-(4569760000/1214767763:ℝ))<1 := by norm_num
  have hh := realEuler_pos (17/48) (1/48) (7/8) (-(4569760000/1214767763:ℝ))
    (by norm_num) (by norm_num) (by norm_num) hx
  have hH := realEuler_pos (7/48) (23/48) (9/8) (-(4569760000/1214767763:ℝ))
    (by norm_num) (by norm_num) (by norm_num) hx
  have heh := congrArg Complex.re (euler_ofReal (17/48) (1/48) (7/8) (-(4569760000/1214767763:ℝ)) hx)
  have heH := congrArg Complex.re (euler_ofReal (7/48) (23/48) (9/8) (-(4569760000/1214767763:ℝ)) hx)
  simp only [Complex.ofReal_re,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat] at heh heH
  exact ⟨by rw [hEuler,heh];exact hh,by rw [HEuler,heH];exact hH⟩

/-- Real binomial coefficients cast into the complex series without a coefficient correctness premise. -/
theorem choose_cast (a : ℝ) (n : ℕ) :
    Ring.choose ((a:ℂ)+n-1) n=(((ascPochhammer ℝ n).eval a/(n.factorial:ℝ):ℝ):ℂ) := by
  rw [Ring.choose_eq_smul,Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  rw [show (a:ℂ)+(n:ℂ)-1-n+1=(a:ℂ) by ring,ThinPartVertexDenominator.pochhammer_ofReal]
  simp only [smul_eq_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem complex_binomial_hasSum (a : ℝ) (w : ℂ) (hw : ‖w‖<1) :
    HasSum (fun n => (((ascPochhammer ℝ n).eval a/(n.factorial:ℝ):ℝ):ℂ)*w^n)
      ((1-w)^(-(a:ℂ))) := by
  have hm : w∈Metric.eball (0:ℂ) (1:ENNReal) := by
    simpa only [←ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,Metric.mem_ball,dist_zero_right] using hw
  have hs := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a:ℂ)).hasSum_sub hm
  simpa only [sub_zero,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,
    choose_cast,Complex.cpow_neg,one_div] using hs

def weightedTerm (a b c : ℝ) (w : ℂ) (n : ℕ) (t : ℝ) : ℂ := (term a b c n t:ℂ)*w^n

theorem weightedTerm_integrable (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b) (w : ℂ) (n : ℕ) :
    IntervalIntegrable (weightedTerm a b c w n) volume 0 1 := by
  have h : IntervalIntegrable (fun t => (term a b c n t:ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.iff_ofReal.mp ((intervalIntegrable_iff).mp
      (ThinPartVertexBetaMoments.term_integrable a b c hb hcb n))
  exact h.mul_const (w^n)

theorem weightedTerm_integral (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b) (w : ℂ) (n : ℕ) :
    (∫ t in (0:ℝ)..1,weightedTerm a b c w n t)=
      (beta b (c-b):ℂ)*((ordinaryHypergeometricCoefficient a b c n:ℝ):ℂ)*w^n := by
  simp only [weightedTerm]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,
    ThinPartVertexBetaMoments.term_integral a b c hb hcb n,Complex.ofReal_mul]

theorem weightedTerm_norm_integral (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hcb : 0<c-b)
    (w : ℂ) (n : ℕ) :
    (∫ t in (0:ℝ)..1,‖weightedTerm a b c w n t‖)=
      (beta b (c-b)*ordinaryHypergeometricCoefficient a b c n)*‖w‖^n := by
  simp only [weightedTerm,norm_mul,norm_pow,Complex.norm_real]
  rw [intervalIntegral.integral_mul_const,ThinPartVertexBetaMoments.norm_term_integral_eq a b c ha n,
    ThinPartVertexBetaMoments.term_integral a b c hb hcb n]

theorem weightedTerm_norm_summable (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hcb : 0<c-b)
    (hs : Summable (fun n => ordinaryHypergeometricCoefficient a b c n)) (w : ℂ) (hw : ‖w‖≤1) :
    Summable (fun n => ∫ t in (0:ℝ)..1,‖weightedTerm a b c w n t‖) := by
  have hc : ∀ n,0≤ordinaryHypergeometricCoefficient a b c n := by
    intro n
    have h1 := (ascPochhammer_pos n a ha).le
    have h2 := (ascPochhammer_pos n b hb).le
    have h3 := (ascPochhammer_pos n c (by linarith)).le
    unfold ordinaryHypergeometricCoefficient
    positivity
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hs.mul_left (beta b (c-b)))
  · rw [weightedTerm_norm_integral a b c ha hb hcb w n]
    exact mul_nonneg (mul_nonneg (ThinPartVertexBetaMoments.beta_pos b (c-b) hb hcb).le (hc n))
      (pow_nonneg (norm_nonneg w) n)
  · rw [weightedTerm_norm_integral a b c ha hb hcb w n]
    exact mul_le_of_le_one_right (mul_nonneg (ThinPartVertexBetaMoments.beta_pos b (c-b) hb hcb).le (hc n))
      (pow_le_one₀ (norm_nonneg w) hw)

/-- The pointwise binomial identity is only used on the integration interior and open unit disk. -/
theorem weightedTerm_sum (a b c : ℝ) (w : ℂ) (hw : ‖w‖<1) (t : ℝ) (ht : t∈Ioo 0 1) :
    (∑' n,weightedTerm a b c w n t)=integrand a b c w t := by
  have hz : ‖(t:ℂ)*w‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2.le).trans_lt hw
  have hs := complex_binomial_hasSum a ((t:ℂ)*w) hz
  calc
    _ = ∑' n,(kernel b (c-b) t:ℂ)*
        ((((ascPochhammer ℝ n).eval a/(n.factorial:ℝ):ℝ):ℂ)*((t:ℂ)*w)^n) := by
      apply tsum_congr
      intro n
      simp only [weightedTerm,term,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
      ring
    _ = _ := by rw [tsum_mul_left,hs.tsum_eq];rfl

/-- Genuine norm-integral summability justifies the complex sum/integral interchange. -/
theorem euler_eq_series_of_summable_norm (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b)
    (w : ℂ) (hw : ‖w‖<1)
    (hs : Summable (fun n => ∫ t in (0:ℝ)..1, ‖weightedTerm a b c w n t‖)) :
    euler a b c w=∑' n,((ordinaryHypergeometricCoefficient a b c n:ℝ):ℂ)*w^n := by
  have hint : ∀ n,IntegrableOn (weightedTerm a b c w n) (Ioc 0 1) volume := fun n =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1)).mp
      (weightedTerm_integrable a b c hb hcb w n)
  have hsum : Summable (fun n => ∫ t in Ioc (0:ℝ) 1,‖weightedTerm a b c w n t‖) := by
    simp_rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    exact hs
  have hi := MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum
  have he : (∫ t in (0:ℝ)..1,integrand a b c w t)=
      (beta b (c-b):ℂ)*(∑' n,((ordinaryHypergeometricCoefficient a b c n:ℝ):ℂ)*w^n) := by
    calc
      _ = ∫ t in (0:ℝ)..1,∑' n,weightedTerm a b c w n t := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro t ht
        exact (weightedTerm_sum a b c w hw t ht).symm
      _ = ∑' n,∫ t in (0:ℝ)..1,weightedTerm a b c w n t := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←hi]
        simp_rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
      _ = _ := by
        simp_rw [weightedTerm_integral a b c hb hcb,mul_assoc]
        exact tsum_mul_left
  unfold euler
  rw [he]
  have hn := Complex.ofReal_ne_zero.mpr (ThinPartVertexBetaMoments.beta_pos b (c-b) hb hcb).ne'
  field_simp

/-- The coefficient-summability version of the Euler series identity. -/
theorem euler_eq_series (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hcb : 0<c-b)
    (hs : Summable (fun n => ordinaryHypergeometricCoefficient a b c n)) (w : ℂ) (hw : ‖w‖<1) :
    euler a b c w=∑' n,((ordinaryHypergeometricCoefficient a b c n:ℝ):ℂ)*w^n :=
  euler_eq_series_of_summable_norm a b c hb hcb w hw
    (weightedTerm_norm_summable a b c ha hb hcb hs w hw.le)

theorem hEuler_overlap (w : ℂ) (hw : ‖w‖<1) : hEuler w=ThinPartVertexHypergeometric.h w := by
  have hs0 : Summable ThinPartVertexCoefficientTail.coefficient :=
    ThinPartVertexCoefficientTail.coefficient_tail_summable.comp_nat_add
  change Summable (fun n => ordinaryHypergeometricCoefficient ThinPartVertexChartConstants.a
    ThinPartVertexChartConstants.b ThinPartVertexChartConstants.c n) at hs0
  norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c] at hs0
  have hs := hs0
  rw [hEuler,euler_eq_series _ _ _ (by norm_num) (by norm_num) (by norm_num) hs w hw,
    ThinPartVertexCoefficientTail.h_eq_tsum]
  apply tsum_congr
  intro n
  norm_num [ThinPartVertexCoefficientTail.coefficient,ThinPartVertexChartConstants.a,
    ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c]

theorem HEuler_overlap (w : ℂ) (hw : ‖w‖<1) : HEuler w=ThinPartVertexHypergeometric.H w := by
  have hs0 : Summable ThinPartVertexHTail.coefficient :=
    ThinPartVertexHTail.coefficient_tail_summable.comp_nat_add
  change Summable (fun n => ordinaryHypergeometricCoefficient
    (ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.a)
    (ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.b)
    (ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.a-ThinPartVertexChartConstants.b+1) n) at hs0
  norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,
    ThinPartVertexChartConstants.c2] at hs0
  have hs := hs0
  rw [HEuler,euler_eq_series _ _ _ (by norm_num) (by norm_num) (by norm_num) hs w hw,
    ThinPartVertexHTail.H_eq_tsum]
  apply tsum_congr
  intro n
  norm_num [ThinPartVertexHTail.coefficient,ThinPartVertexChartConstants.a,
    ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2]

theorem hEuler_analytic_unit (w : ℂ) (hw : ‖w‖<1) : AnalyticAt ℂ hEuler w := by
  apply (ThinPartVertexHypergeometric.h_analytic w hw).congr
  have he : ∀ᶠ z in 𝓝 w,‖z‖<1 := (continuous_norm.continuousAt).eventually (Iio_mem_nhds hw)
  exact he.mono (fun z hz => (hEuler_overlap z hz).symm)

theorem HEuler_analytic_unit (w : ℂ) (hw : ‖w‖<1) : AnalyticAt ℂ HEuler w := by
  apply (ThinPartVertexHypergeometric.H_analytic w hw).congr
  have he : ∀ᶠ z in 𝓝 w,‖z‖<1 := (continuous_norm.continuousAt).eventually (Iio_mem_nhds hw)
  exact he.mono (fun z hz => (HEuler_overlap z hz).symm)

/-- A genuinely nonreal overlap point tests both integrals against the actual retained series. -/
theorem nonreal_overlap_model :
    hEuler (I/2)=ThinPartVertexHypergeometric.h (I/2) ∧
    HEuler (I/2)=ThinPartVertexHypergeometric.H (I/2) ∧ hEuler (I/2)≠0 := by
  have hw : ‖(I/2:ℂ)‖<1 := by norm_num [norm_div]
  refine ⟨hEuler_overlap _ hw,HEuler_overlap _ hw,?_⟩
  rw [hEuler_overlap _ hw]
  exact ThinPartVertexCoefficientTail.h_ne _ hw.le

/-- Actual complex parameter derivative of the Euler integrand. -/
def dIntegrand (a b c : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (a:ℂ)*(t:ℂ)*integrand (a+1) b c w t

theorem integrand_derivative (a b c : ℝ) (w : ℂ) (hw : w.re<1) (t : ℝ) (ht : t∈Icc 0 1) :
    HasDerivAt (fun z => integrand a b c z t) (dIntegrand a b c w t) w := by
  have hd : HasDerivAt (fun z : ℂ => 1-(t:ℂ)*z) (-(t:ℂ)) w := by
    simpa using ((hasDerivAt_id w).const_mul (t:ℂ)).const_sub 1
  have hp := (hd.cpow_const (c:=-(a:ℂ)) (base_slit w hw t ht)).const_mul (kernel b (c-b) t:ℂ)
  convert hp using 1
  · rfl
  · simp only [dIntegrand,integrand,Complex.ofReal_add,Complex.ofReal_one]
    rw [show -(a:ℂ)-1= -((a:ℂ)+1) by ring]
    ring

theorem dIntegrand_integrable (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b) (w : ℂ) (hw : w.re<1) :
    IntervalIntegrable (dIntegrand a b c w) volume 0 1 := by
  have hi := (integrand_integrable (a+1) b c hb hcb w hw).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => (a:ℂ)*(t:ℂ)) (uIcc 0 1) by fun_prop)
  exact hi

def margin (w : ℂ) : ℝ := min 1 ((1-w.re)/2)

theorem margin_bounds (w : ℂ) (hw : w.re<1) :
    0<margin w ∧ margin w≤1 ∧ 2*margin w≤1-w.re := by
  unfold margin
  refine ⟨lt_min (by norm_num) (by linarith),min_le_left _ _,?_⟩
  linarith [min_le_right (1:ℝ) ((1-w.re)/2)]

theorem margin_ball (w : ℂ) (hw : w.re<1) (z : ℂ) (hz : z∈Metric.ball w (margin w)) :
    z.re≤1-margin w := by
  have hn : ‖z-w‖<margin w := by simpa [dist_eq_norm] using hz
  have hr := Complex.re_le_norm (z-w)
  simp only [sub_re] at hr
  linarith [(margin_bounds w hw).2.2]

theorem base_norm_lower (delta : ℝ) (hd : 0<delta) (hd1 : delta≤1)
    (w : ℂ) (hw : w.re≤1-delta) (t : ℝ) (ht : t∈Icc 0 1) :
    delta≤‖1-(t:ℂ)*w‖ := by
  have hb : delta≤1-t*w.re := by
    nlinarith [mul_nonneg ht.1 (by linarith : 0≤1-delta-w.re),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hd1)]
  have hr := Complex.re_le_norm (1-(t:ℂ)*w)
  norm_num at hr
  linarith

theorem integrand_norm_bound (a b c : ℝ) (ha : 0≤a) (delta : ℝ) (hd : 0<delta) (hd1 : delta≤1)
    (w : ℂ) (hw : w.re≤1-delta) (t : ℝ) (ht : t∈Icc 0 1) :
    ‖integrand a b c w t‖≤kernel b (c-b) t*delta^(-a) := by
  have hp := Real.rpow_le_rpow_of_nonpos hd (base_norm_lower delta hd hd1 w hw t ht) (neg_nonpos.mpr ha)
  simp only [integrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (kernel_nonneg b c t ht)]
  rw [show -(a:ℂ)=((-a:ℝ):ℂ) by simp,Complex.norm_cpow_real]
  exact mul_le_mul_of_nonneg_left hp (kernel_nonneg b c t ht)

theorem dIntegrand_norm_bound (a b c : ℝ) (ha : 0≤a) (delta : ℝ) (hd : 0<delta) (hd1 : delta≤1)
    (w : ℂ) (hw : w.re≤1-delta) (t : ℝ) (ht : t∈Icc 0 1) :
    ‖dIntegrand a b c w t‖≤kernel b (c-b) t*(a*delta^(-(a+1))) := by
  have hp := integrand_norm_bound (a+1) b c (by linarith) delta hd hd1 w hw t ht
  simp only [dIntegrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg ht.1]
  calc
    a*t*‖integrand (a+1) b c w t‖≤a*1*(kernel b (c-b) t*delta^(-(a+1))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2 ha) hp (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Dominated complex differentiation on a concrete ball strictly inside Re(w)<1. -/
theorem euler_hasDerivAt_integral (a b c : ℝ) (ha : 0≤a) (hb : 0<b) (hcb : 0<c-b)
    (w : ℂ) (hw : w.re<1) : HasDerivAt (euler a b c)
      ((∫ t in (0:ℝ)..1, dIntegrand a b c w t) / (beta b (c-b):ℂ)) w := by
  let mu : Measure ℝ := volume.restrict (Ioc 0 1)
  have hd := margin_bounds w hw
  have hRe : ∀ z∈Metric.ball w (margin w),z.re<1 := fun z hz => by
    linarith [margin_ball w hw z hz]
  have hint (z : ℂ) (hz : z.re<1) : Integrable (integrand a b c z) mu :=
    (integrand_integrable a b c hb hcb z hz).1
  have hmeas : ∀ᶠ z in 𝓝 w,AEStronglyMeasurable (integrand a b c z) mu := by
    filter_upwards [Metric.ball_mem_nhds w hd.1] with z hz
    exact (hint z (hRe z hz)).aestronglyMeasurable
  have hdmeas : AEStronglyMeasurable (dIntegrand a b c w) mu :=
    (dIntegrand_integrable a b c hb hcb w hw).1.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂mu,∀ z∈Metric.ball w (margin w),
      ‖dIntegrand a b c z t‖≤kernel b (c-b) t*(a*(margin w)^(-(a+1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro z hz
    exact dIntegrand_norm_bound a b c ha (margin w) hd.1 hd.2.1 z (margin_ball w hw z hz) t ⟨ht.1.le,ht.2⟩
  have hbint : Integrable (fun t => kernel b (c-b) t*(a*(margin w)^(-(a+1)))) mu :=
    ((ThinPartVertexBetaMoments.kernel_integrable b (c-b) hb hcb).mul_const _).1
  have hdiff : ∀ᵐ t ∂mu,∀ z∈Metric.ball w (margin w),
      HasDerivAt (fun u => integrand a b c u t) (dIntegrand a b c z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro z hz
    exact integrand_derivative a b c z (hRe z hz) t ⟨ht.1.le,ht.2⟩
  have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=mu) (F:=integrand a b c) (F':=dIntegrand a b c)
    (Metric.ball_mem_nhds w hd.1) hmeas (hint w hw) hdmeas hbound hbint hdiff).2
  have he : euler a b c=(fun z => (∫ t,integrand a b c z t ∂mu)/(beta b (c-b):ℂ)) := by
    funext z
    unfold euler
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rw [he, intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  exact hi.div_const (beta b (c-b):ℂ)

theorem euler_differentiable (a b c : ℝ) (ha : 0≤a) (hb : 0<b) (hcb : 0<c-b)
    (w : ℂ) (hw : w.re<1) : DifferentiableAt ℂ (euler a b c) w :=
  (euler_hasDerivAt_integral a b c ha hb hcb w hw).differentiableAt

/-- Differentiating the actual Euler integral shifts all three parameters by one. -/
theorem euler_hasDerivAt_shift (a b c : ℝ) (ha : 0≤a) (hb : 0<b) (hcb : 0<c-b)
    (w : ℂ) (hw : w.re<1) : HasDerivAt (euler a b c)
      ((↑(a*b/c) : ℂ) * euler (a+1) (b+1) (c+1) w) w := by
  have hs : c+1-(b+1)=c-b := by ring
  have hint : (∫ t in (0:ℝ)..1, dIntegrand a b c w t) =
      ∫ t in (0:ℝ)..1, (a:ℂ) * integrand (a+1) (b+1) (c+1) w t := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    have hk := ThinPartVertexBetaMoments.kernel_mul_pow b (c-b) t 1 ht.1
    simp only [pow_one, Nat.cast_one] at hk
    simp only [dIntegrand, integrand, hs]
    rw [← hk, Complex.ofReal_mul]
    ring
  have hbeta : beta (b+1) (c-b)=beta b (c-b)*b/c := by
    simpa [ascPochhammer_succ_eval, show b+(c-b)=c by ring] using
      ThinPartVertexBetaMoments.beta_nat_shift b (c-b) hb hcb 1
  have hn : (beta b (c-b):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ThinPartVertexBetaMoments.beta_pos _ _ hb hcb).ne'
  have hb' : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hc' : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0<c by linarith).ne'
  have he : (∫ t in (0:ℝ)..1, dIntegrand a b c w t)/(beta b (c-b):ℂ) =
      (↑(a*b/c) : ℂ) * euler (a+1) (b+1) (c+1) w := by
    rw [hint, intervalIntegral.integral_const_mul, euler, hs, hbeta]
    push_cast
    field_simp [hn, hb', hc'] <;> ring
  rw [← he]
  exact euler_hasDerivAt_integral a b c ha hb hcb w hw

/-- The once-shifted Euler formula gives the second derivative on the same half-plane. -/
theorem euler_hasDerivAt_deriv (a b c : ℝ) (ha : 0≤a) (hb : 0<b) (hcb : 0<c-b)
    (w : ℂ) (hw : w.re<1) : HasDerivAt (deriv (euler a b c))
      ((↑(a*b/c) : ℂ) * ((↑((a+1)*(b+1)/(c+1)) : ℂ) *
        euler (a+1+1) (b+1+1) (c+1+1) w)) w := by
  have hloc : deriv (euler a b c) =ᶠ[𝓝 w] fun z =>
      (↑(a*b/c) : ℂ) * euler (a+1) (b+1) (c+1) z := by
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hw] with z hz
    exact (euler_hasDerivAt_shift a b c ha hb hcb z hz).deriv
  exact ((euler_hasDerivAt_shift (a+1) (b+1) (c+1) (by linarith) (by linarith)
    (by linarith) w hw).const_mul (↑(a*b/c) : ℂ)).congr_of_eventuallyEq hloc

theorem euler_analytic_halfplane (a b c : ℝ) (ha : 0≤a) (hb : 0<b) (hcb : 0<c-b) :
    AnalyticOnNhd ℂ (euler a b c) {w | w.re<1} := by
  have hd : DifferentiableOn ℂ (euler a b c) {w | w.re<1} :=
    fun w hw => (euler_differentiable a b c ha hb hcb w hw).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt Complex.continuous_re continuous_const)

theorem hEuler_analytic : AnalyticOnNhd ℂ hEuler {w | w.re<1} :=
  euler_analytic_halfplane (17/48) (1/48) (7/8) (by norm_num) (by norm_num) (by norm_num)

theorem HEuler_analytic : AnalyticOnNhd ℂ HEuler {w | w.re<1} :=
  euler_analytic_halfplane (7/48) (23/48) (9/8) (by norm_num) (by norm_num) (by norm_num)

/-- The same actual offending source arguments now have analytic positive component values. -/
theorem actual_obstruction_bridge :
    let p := ThinPartVertexContinuationObstruction.point
    AnalyticAt ℂ hEuler (ThinPartVertexDensityFactor.zeta p) ∧
    AnalyticAt ℂ HEuler (ThinPartVertexDensityFactor.zeta p) ∧
    hEuler (ThinPartVertexDensityFactor.zeta p)≠ThinPartVertexHypergeometric.h (ThinPartVertexDensityFactor.zeta p) ∧
    HEuler (ThinPartVertexDensityFactor.zeta p)≠ThinPartVertexHypergeometric.H (ThinPartVertexDensityFactor.zeta p) := by
  dsimp only
  have hr := ThinPartVertexContinuationObstruction.raw_components_zero
  rw [ThinPartVertexContinuationObstruction.argument_values.1] at hr ⊢
  refine ⟨hEuler_analytic _ (by norm_num),HEuler_analytic _ (by norm_num),?_,?_⟩
  · rw [hr.1]
    intro he
    have hh := obstruction_model.1
    simp only [neg_div] at he
    rw [he,zero_re] at hh
    exact (lt_irrefl 0) hh
  · rw [hr.2.2.1]
    intro he
    have hH := obstruction_model.2
    simp only [neg_div] at he
    rw [he,zero_re] at hH
    exact (lt_irrefl 0) hH

/-- The retained literal density formula, now using the separate Euler components. -/
def density : (ℂ × ℂ) → ℂ := ThinPartVertexChartConstants.density hEuler HEuler

theorem density_overlap (p : ℂ × ℂ)
    (hz : ‖ThinPartVertexDensityFactor.zeta p‖<1) (hs : ‖ThinPartVertexDensityFactor.zetas p‖<1) :
    density p=ThinPartVertexHypergeometric.density p := by
  simp only [density,ThinPartVertexHypergeometric.density,ThinPartVertexChartConstants.density,
    ThinPartVertexDensityFactor.density,ThinPartVertexDensityFactor.denominator,
    hEuler_overlap _ hz,hEuler_overlap _ hs,HEuler_overlap _ hz,HEuler_overlap _ hs]

theorem density_ellipse_overlap (p : ℂ × ℂ) (hp : p∈ThinPartVertexEffectiveEllipse.productDomain) :
    density p=ThinPartVertexHypergeometric.density p := by
  have ha := ThinPartVertexEffectiveEllipse.product_admission p hp
  have hz : ‖ThinPartVertexDensityFactor.zeta p‖≤1/4 := ThinPartVertexSmallDisk.argument_bound _ ha.2.1
  have hs : ‖ThinPartVertexDensityFactor.zetas p‖≤1/4 := ThinPartVertexSmallDisk.argument_bound _ ha.2.2
  exact density_overlap p (by linarith [hz]) (by linarith [hs])

theorem residual_ellipse_overlap (sigma : ℂ) (F : ((Fin 3 → ℂ) × (Fin 3 → ℂ)) → ℂ)
    (p : ℂ × ℂ) (hp : p∈ThinPartVertexEffectiveEllipse.productDomain) :
    ThinPartVertexResidualDensity.residual density sigma F p=
      ThinPartVertexResidualDensity.residual ThinPartVertexHypergeometric.density sigma F p := by
  simp only [ThinPartVertexResidualDensity.residual,density_ellipse_overlap p hp]

theorem named_residual_bound (i j k : Fin 3) (p : ℂ × ℂ) (hp : p∈ThinPartVertexEffectiveEllipse.productDomain) :
    ‖ThinPartVertexResidualDensity.residual density ThinPartVertexNamedTrial.sigma
      (ThinPartVertexNamedTrial.trial i j k) p‖≤(2:ℝ)^175 := by
  rw [residual_ellipse_overlap _ _ p hp]
  exact ThinPartVertexNamedTrial.residual_bound i j k p hp

/-- The Euler numerator has a rigorous tangent lower bound beyond the series disk. -/
theorem power_tangent_lower (a u : ℝ) (ha : 0≤a) (hu : 0≤u) :
    1-a*u≤(1+u)^(-a) := by
  have hp : 0<1+u := by linarith
  have hl := Real.log_le_sub_one_of_pos hp
  have he := Real.add_one_le_exp (-a*Real.log (1+u))
  rw [Real.rpow_def_of_pos hp,mul_comm (Real.log (1+u)) (-a)]
  nlinarith [mul_le_mul_of_nonneg_left hl ha]

theorem realEuler_linear_lower (a b c x : ℝ) (ha : 0≤a) (hb : 0<b) (hcb : 0<c-b) (hx : x≤0) :
    1+(a*b/c)*x≤realEuler a b c x := by
  have hk := ThinPartVertexBetaMoments.kernel_integrable b (c-b) hb hcb
  have ht := ThinPartVertexBetaMoments.term_integrable a b c hb hcb 1
  have hi := real_integrand_integrable a b c hb hcb x (by linarith)
  have he (t : ℝ) : kernel b (c-b) t+x*term a b c 1 t=kernel b (c-b) t*(1+a*t*x) := by
    norm_num [term,ascPochhammer_succ_eval]
    ring
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) (hk.add (ht.const_mul x)) hi
    (fun t h => by
      rw [he]
      have hp := power_tangent_lower a (-t*x) ha (by nlinarith [mul_nonpos_of_nonneg_of_nonpos h.1 hx])
      have he1 : 1+(-t*x)=1-t*x := by ring
      rw [he1] at hp
      nlinarith [mul_le_mul_of_nonneg_left hp (kernel_nonneg b c t h)])
  rw [intervalIntegral.integral_add hk (ht.const_mul x),intervalIntegral.integral_const_mul,
    ThinPartVertexBetaMoments.term_integral a b c hb hcb 1] at hm
  have hcoef : ordinaryHypergeometricCoefficient a b c 1=a*b/c := by
    norm_num [ordinaryHypergeometricCoefficient,ascPochhammer_succ_eval]
    ring
  rw [hcoef] at hm
  unfold realEuler
  apply (le_div_iff₀ (ThinPartVertexBetaMoments.beta_pos b (c-b) hb hcb)).2
  change beta b (c-b)+x*(beta b (c-b)*(a*b/c))≤_ at hm
  nlinarith

theorem realEuler_upper_nonpos (a b c x : ℝ) (ha : 0≤a) (hb : 0<b) (hcb : 0<c-b) (hx : x≤0) :
    realEuler a b c x≤1 := by
  have hk := ThinPartVertexBetaMoments.kernel_integrable b (c-b) hb hcb
  have hi := real_integrand_integrable a b c hb hcb x (by linarith)
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) hi hk (fun t ht => by
    have hbase : 1≤1-t*x := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hx]
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.mpr ha)
    exact mul_le_of_le_one_right (kernel_nonneg b c t ht) hp)
  unfold realEuler
  apply (div_le_iff₀ (ThinPartVertexBetaMoments.beta_pos b (c-b) hb hcb)).2
  simpa [beta] using hm

theorem obstruction_component_bounds :
    (15/16:ℝ)≤‖hEuler (-(4569760000/1214767763:ℂ))‖ ∧
      ‖HEuler (-(4569760000/1214767763:ℂ))‖≤1 := by
  let x : ℝ := -(4569760000/1214767763)
  have hx : x<1 := by norm_num [x]
  have hh := realEuler_linear_lower (17/48) (1/48) (7/8) x (by norm_num) (by norm_num) (by norm_num) (by norm_num [x])
  have hH := realEuler_upper_nonpos (7/48) (23/48) (9/8) x (by norm_num) (by norm_num) (by norm_num) (by norm_num [x])
  have hHp := realEuler_pos (7/48) (23/48) (9/8) x (by norm_num) (by norm_num) (by norm_num) hx
  have heh := euler_ofReal (17/48) (1/48) (7/8) x hx
  have heH := euler_ofReal (7/48) (23/48) (9/8) x hx
  simp only [x,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat] at heh heH
  rw [hEuler,HEuler,heh,heH,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hHp]
  exact ⟨by dsimp [x] at hh;exact le_trans (by norm_num) (hh.trans (le_abs_self _)),hH⟩

theorem obstruction_root_bound :
    ‖ThinPartVertexDensityFactor.pairedRoot ThinPartVertexContinuationObstruction.point‖≤(3/2:ℝ) := by
  have hg := ThinPartVertexDensityFactor.g_ne _ ThinPartVertexContinuationObstruction.rational_guards.1
    ThinPartVertexContinuationObstruction.rational_guards.2.2.2.2.1
  have hp := ThinPartVertexRootCoupling.pairedRoot_fourth (4/7,Real.pi/4)
    ThinPartVertexContinuationObstruction.cosine_ne hg
  change ‖ThinPartVertexDensityFactor.pairedRoot ThinPartVertexContinuationObstruction.point‖^4=
    ‖ThinPartVertexDensityFactor.zeta ThinPartVertexContinuationObstruction.point‖ at hp
  rw [ThinPartVertexContinuationObstruction.argument_values.1] at hp
  have ht : ‖ThinPartVertexDensityFactor.pairedRoot ThinPartVertexContinuationObstruction.point‖^4<4 := by
    rw [hp]
    norm_num [norm_div]
  by_contra hn
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2) (le_of_lt (lt_of_not_ge hn)) 4
  norm_num at hh
  linarith

theorem obstruction_denominator :
    ThinPartVertexChartConstants.cA/8<
    ‖ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA ThinPartVertexChartConstants.cB
      hEuler HEuler ThinPartVertexContinuationObstruction.point‖ := by
  let p := ThinPartVertexContinuationObstruction.point
  let w : ℂ := -(4569760000/1214767763)
  have ha := ThinPartVertexChartConstants.cA_pos
  have hc := ThinPartVertexComplexDisk.coefficient_bound
  have hh := obstruction_component_bounds.1
  have hH := obstruction_component_bounds.2
  have hr := obstruction_root_bound
  have hlo : ThinPartVertexChartConstants.cA*(15/16:ℝ)^2≤
      ‖(ThinPartVertexChartConstants.cA:ℂ)*hEuler w*hEuler w‖ := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    calc
      ThinPartVertexChartConstants.cA*(15/16:ℝ)^2=(ThinPartVertexChartConstants.cA*(15/16:ℝ))*(15/16:ℝ) := by ring
      _ ≤(ThinPartVertexChartConstants.cA*‖hEuler w‖)*‖hEuler w‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hh ha.le) hh (by norm_num) (by positivity)
  have hhi : ‖(ThinPartVertexChartConstants.cB:ℂ)*ThinPartVertexDensityFactor.pairedRoot p*HEuler w*HEuler w‖<
      ThinPartVertexChartConstants.cA*(81/128:ℝ) := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hb : |ThinPartVertexChartConstants.cB| *‖ThinPartVertexDensityFactor.pairedRoot p‖*‖HEuler w‖*‖HEuler w‖≤
        |ThinPartVertexChartConstants.cB| *(3/2:ℝ)*1*1 := by gcongr
    have hs := mul_lt_mul_of_pos_right hc (by norm_num : (0:ℝ)<3/2)
    nlinarith
  have he : (ThinPartVertexChartConstants.cA:ℂ)*hEuler w*hEuler w=
      ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA ThinPartVertexChartConstants.cB hEuler HEuler p-
      (ThinPartVertexChartConstants.cB:ℂ)*ThinPartVertexDensityFactor.pairedRoot p*HEuler w*HEuler w := by
    simp only [ThinPartVertexDensityFactor.denominator,p,ThinPartVertexContinuationObstruction.argument_values.1,
      ThinPartVertexContinuationObstruction.argument_values.2]
    dsimp [w]
    simp only [neg_div]
    ring
  have ht := norm_sub_le (ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
    ThinPartVertexChartConstants.cB hEuler HEuler p)
    ((ThinPartVertexChartConstants.cB:ℂ)*ThinPartVertexDensityFactor.pairedRoot p*HEuler w*HEuler w)
  rw [←he] at ht
  change _<‖ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA ThinPartVertexChartConstants.cB hEuler HEuler p‖
  nlinarith

/-- At the actual source where the raw density vanishes, the continued density is analytic and nonzero. -/
theorem obstruction_density_bridge :
    AnalyticAt ℂ density ThinPartVertexContinuationObstruction.point ∧
      density ThinPartVertexContinuationObstruction.point≠0 := by
  let p := ThinPartVertexContinuationObstruction.point
  have hd : ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA ThinPartVertexChartConstants.cB
      hEuler HEuler p≠0 := norm_pos_iff.mp (lt_trans
        (div_pos ThinPartVertexChartConstants.cA_pos (by norm_num)) obstruction_denominator)
  have hh : (ThinPartVertexDensityFactor.zeta p).re<1 := by
    rw [ThinPartVertexContinuationObstruction.argument_values.1]
    norm_num
  have hs : (ThinPartVertexDensityFactor.zetas p).re<1 := by
    rw [ThinPartVertexContinuationObstruction.argument_values.2]
    norm_num
  have guards := ThinPartVertexContinuationObstruction.rational_guards
  have cuts := ThinPartVertexContinuationObstruction.product_cuts
  refine ⟨?_,?_⟩
  · exact ThinPartVertexDensityFactor.density_analytic _ _ _ hEuler HEuler p
      ThinPartVertexContinuationObstruction.point_safe guards.1 guards.2.1 cuts.1 cuts.2
      (hEuler_analytic _ hh) (hEuler_analytic _ hs) (HEuler_analytic _ hh) (HEuler_analytic _ hs) hd
  · exact ThinPartVertexDensityFactor.density_ne _ _ _ hEuler HEuler p
      (Complex.ofReal_ne_zero.mpr ThinPartVertexChartConstants.k3_pos.ne')
      guards.1 guards.2.1 guards.2.2.2.2.1 guards.2.2.2.2.2 guards.2.2.1 guards.2.2.2.1 hd

theorem denominator_overlap (p : ℂ × ℂ)
    (hz : ‖ThinPartVertexDensityFactor.zeta p‖<1) (hs : ‖ThinPartVertexDensityFactor.zetas p‖<1) :
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA ThinPartVertexChartConstants.cB hEuler HEuler p=
    ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA ThinPartVertexChartConstants.cB
      ThinPartVertexHypergeometric.h ThinPartVertexHypergeometric.H p := by
  simp only [ThinPartVertexDensityFactor.denominator,hEuler_overlap _ hz,hEuler_overlap _ hs,
    HEuler_overlap _ hz,HEuler_overlap _ hs]

theorem density_ellipse_regular (p : ℂ × ℂ) (hp : p∈ThinPartVertexEffectiveEllipse.productDomain) :
    AnalyticAt ℂ density p ∧ density p≠0 := by
  have ha := ThinPartVertexEffectiveEllipse.product_admission p hp
  have hz : ‖ThinPartVertexDensityFactor.zeta p‖<1 :=
    lt_of_le_of_lt (ThinPartVertexSmallDisk.argument_bound _ ha.2.1) (by norm_num)
  have hs : ‖ThinPartVertexDensityFactor.zetas p‖<1 :=
    lt_of_le_of_lt (ThinPartVertexSmallDisk.argument_bound _ ha.2.2) (by norm_num)
  have hr : (ThinPartVertexDensityFactor.zeta p).re<1 := (Complex.re_le_norm _).trans_lt hz
  have hrs : (ThinPartVertexDensityFactor.zetas p).re<1 := (Complex.re_le_norm _).trans_lt hs
  have hd : ThinPartVertexDensityFactor.denominator ThinPartVertexChartConstants.cA
      ThinPartVertexChartConstants.cB hEuler HEuler p≠0 := by
    rw [denominator_overlap p hz hs]
    exact ThinPartVertexComplexDisk.denominator_ne p ha.1 ha.2.1 ha.2.2
  refine ⟨?_,?_⟩
  · exact ThinPartVertexDensityFactor.density_analytic _ _ _ hEuler HEuler p ha.1
      (ThinPartVertexSmallDisk.exclusions _ ha.2.1).1 (ThinPartVertexSmallDisk.exclusions _ ha.2.2).1
      (ThinPartVertexComplexDisk.gg_slit p ha.2.1 ha.2.2)
      (ThinPartVertexComplexDisk.cutProduct_slit p ha.2.1 ha.2.2)
      (hEuler_analytic _ hr) (hEuler_analytic _ hrs) (HEuler_analytic _ hr) (HEuler_analytic _ hrs) hd
  · rw [density_ellipse_overlap p hp]
    exact ThinPartVertexEffectiveEllipse.density_ne p hp

theorem finite_residual_analytic {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (a b : ι → ℕ) (c d : ι → Fin 2) (i j k : Fin 3) (sigma : ℂ) :
    AnalyticOnNhd ℂ (ThinPartVertexResidualDensity.residual density sigma
      (ThinPartComplexResidual.finiteTrial s coef a b c d i j k)) ThinPartVertexEffectiveEllipse.productDomain := by
  intro p hp
  exact ThinPartVertexResidualDensity.finite_residual_analytic s coef a b c d i j k density sigma p
    (ThinPartVertexEffectiveEllipse.product_admission p hp).1
    (density_ellipse_regular p hp).1 (density_ellipse_regular p hp).2

/-- The true integrable endpoint correction is preserved for the actual continued density and frozen trial. -/
theorem named_endpoint_correction (i j k : Fin 3) (t : ℝ) (ht : |t-Real.pi/4|≤Real.pi/1760) :
    let F := ThinPartVertexResidualDensity.residual density ThinPartVertexNamedTrial.sigma (ThinPartVertexNamedTrial.trial i j k)
    ‖(∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..t,F (x,y))-
      (∫ x in (-(1/1000:ℝ))..(1/1000:ℝ),∫ y in (0:ℝ)..(Real.pi/4),F (x,y))‖≤
      |t-Real.pi/4| *(1/500:ℝ)*(2:ℝ)^175 := by
  have hd : -(1/1000:ℝ)<(1/1000:ℝ) := by norm_num
  have hp : (0:ℝ)<Real.pi/4 := by positivity
  have hmix : (Complex.ofReal '' Icc (-(1/1000:ℝ)) (1/1000)) ×ˢ
      ThinPartEllipseDomain.ellipse 0 (Real.pi/4) (11/10)⊆ThinPartVertexEffectiveEllipse.productDomain := by
    rintro p ⟨⟨x,hx,he⟩,hy⟩
    exact ⟨he ▸ ThinPartEllipseDomain.real_segment _ _ 2 x hd (by norm_num) hx,hy⟩
  have hmargin : |t-Real.pi/4|≤ThinPartEllipseEndpoint.margin 0 (Real.pi/4) (11/10) := by
    rw [ThinPartVertexEffectiveEllipse.endpoint_margin]
    exact ht
  have he := ThinPartVertexResidualDensity.finite_residual_correction Finset.univ
    ThinPartVertexNamedTrial.coef ThinPartVertexNamedTrial.a ThinPartVertexNamedTrial.b
    ThinPartVertexNamedTrial.c ThinPartVertexNamedTrial.d i j k density ThinPartVertexNamedTrial.sigma
    _ _ _ _ (11/10) t ((2:ℝ)^175) hd hp (by norm_num)
    (fun p h => (ThinPartVertexEffectiveEllipse.product_admission p (hmix h)).1)
    (fun p h => (density_ellipse_regular p (hmix h)).1)
    (fun p h => (density_ellipse_regular p (hmix h)).2)
    (fun x hx z hz => named_residual_bound i j k (x,z)
      ⟨ThinPartEllipseDomain.real_segment _ _ 2 x hd (by norm_num) hx,
       (ThinPartEllipseCorrection.ellipse_closed _ _ (11/10) hp (by norm_num)).frontier_subset hz⟩) hmargin
  simpa only [ThinPartVertexNamedTrial.trial,
    show (1/1000:ℝ)-(-(1/1000:ℝ))=(1/500:ℝ) by norm_num] using he

end Bolza.ThinPartVertexEulerIntegral

#print axioms Bolza.ThinPartVertexEulerIntegral.euler_hasDerivAt_integral
#print axioms Bolza.ThinPartVertexEulerIntegral.euler_differentiable
#print axioms Bolza.ThinPartVertexEulerIntegral.euler_hasDerivAt_shift
#print axioms Bolza.ThinPartVertexEulerIntegral.euler_hasDerivAt_deriv

#print axioms Bolza.ThinPartVertexEulerIntegral.euler_eq_series_of_summable_norm
#print axioms Bolza.ThinPartVertexEulerIntegral.euler_eq_series
