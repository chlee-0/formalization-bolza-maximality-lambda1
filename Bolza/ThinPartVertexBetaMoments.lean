/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexUnitDenominator

/-! Positive real Beta moments for the actual retained Gauss coefficients.
No Gauss endpoint identity, binomial sum or infinite integral interchange is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexBetaMoments
open Set MeasureTheory Complex Finset

def kernel (r s t : ℝ) : ℝ := t^(r-1)*(1-t)^(s-1)
def beta (r s : ℝ) : ℝ := ∫ t in (0:ℝ)..1,kernel r s t

theorem kernel_cast (r s t : ℝ) (ht : t∈Set.Icc 0 1) :
    ((kernel r s t:ℝ):ℂ)=(t:ℂ)^((r:ℂ)-1)*(1-(t:ℂ))^((s:ℂ)-1) := by
  simp only [kernel,Complex.ofReal_mul,Complex.ofReal_cpow ht.1,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2),Complex.ofReal_sub,Complex.ofReal_one]

theorem kernel_integrable (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    IntervalIntegrable (kernel r s) volume 0 1 := by
  have h := Complex.betaIntegral_convergent (u:=(r:ℂ)) (v:=(s:ℂ)) hr hs
  have he : IntervalIntegrable (fun t => ((kernel r s t:ℝ):ℂ)) volume 0 1 := by
    apply h.congr
    intro t ht
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    exact (kernel_cast r s t ⟨ht.1.le,ht.2⟩).symm
  rw [intervalIntegrable_iff] at he ⊢
  exact IntegrableOn.iff_ofReal.mpr he

theorem beta_eq_gamma (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    beta r s=Real.Gamma r*Real.Gamma s/Real.Gamma (r+s) := by
  apply Complex.ofReal_injective
  rw [beta,←intervalIntegral.integral_ofReal]
  calc
    _ = Complex.betaIntegral (r:ℂ) (s:ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      exact kernel_cast r s t ht
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hr hs]
      simp only [Complex.Gamma_ofReal,←Complex.ofReal_add,Complex.Gamma_ofReal,
        Complex.ofReal_div,Complex.ofReal_mul]

theorem beta_pos (r s : ℝ) (hr : 0<r) (hs : 0<s) : 0<beta r s := by
  rw [beta_eq_gamma r s hr hs]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hr) (Real.Gamma_pos_of_pos hs))
    (Real.Gamma_pos_of_pos (by linarith))

/-- A real Gamma shift, proved from its existing recurrence. -/
theorem gamma_nat_add (r : ℝ) (hr : 0<r) (n : ℕ) :
    Real.Gamma (r+n)=Real.Gamma r*(ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show r+((n:ℝ)+1)=r+n+1 by ring,Real.Gamma_add_one (by positivity),ih,
      ascPochhammer_succ_eval]
    ring

theorem beta_nat_shift (r s : ℝ) (hr : 0<r) (hs : 0<s) (n : ℕ) :
    beta (r+n) s=beta r s*(ascPochhammer ℝ n).eval r/(ascPochhammer ℝ n).eval (r+s) := by
  rw [beta_eq_gamma _ _ (by positivity) hs,beta_eq_gamma _ _ hr hs]
  rw [show r+n+s=(r+s)+n by ring,gamma_nat_add r hr n,gamma_nat_add (r+s) (by linarith) n]
  ring

/-- The Euler term with its literal binomial coefficient and real Beta weight. -/
def term (a b c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((ascPochhammer ℝ n).eval a/(n.factorial:ℝ))*kernel b (c-b) t*t^n

theorem kernel_mul_pow (r s t : ℝ) (n : ℕ) (ht : 0<t) :
    kernel r s t*t^n=kernel (r+n) s t := by
  unfold kernel
  rw [show r+(n:ℝ)-1=(r-1)+(n:ℝ) by ring,Real.rpow_add ht,Real.rpow_natCast]
  ring

theorem term_as_shift (a b c t : ℝ) (n : ℕ) (ht : 0<t) :
    term a b c n t=((ascPochhammer ℝ n).eval a/(n.factorial:ℝ))*kernel (b+n) (c-b) t := by
  rw [term,mul_assoc,kernel_mul_pow b (c-b) t n ht]

theorem term_integrable (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b) (n : ℕ) :
    IntervalIntegrable (term a b c n) volume 0 1 := by
  apply ((kernel_integrable (b+n) (c-b) (by positivity) hcb).const_mul
    ((ascPochhammer ℝ n).eval a/(n.factorial:ℝ))).congr_uIoo
  intro t ht
  rw [uIoo_of_le (by norm_num : (0:ℝ)≤1)] at ht
  exact (term_as_shift a b c t n ht.1).symm

/-- The integral uses the exact ordinary Gauss coefficient definition. -/
theorem term_integral (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b) (n : ℕ) :
    (∫ t in (0:ℝ)..1,term a b c n t)=
      beta b (c-b)*ordinaryHypergeometricCoefficient a b c n := by
  calc
    _ = ∫ t in (0:ℝ)..1,((ascPochhammer ℝ n).eval a/(n.factorial:ℝ))*kernel (b+n) (c-b) t := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      exact term_as_shift a b c t n ht.1
    _ = ((ascPochhammer ℝ n).eval a/(n.factorial:ℝ))*beta (b+n) (c-b) := by
      rw [intervalIntegral.integral_const_mul,beta]
    _ = _ := by
      rw [beta_nat_shift b (c-b) hb hcb n,show b+(c-b)=c by ring]
      unfold ordinaryHypergeometricCoefficient
      ring

theorem finite_integrable (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b) (N : ℕ) :
    IntervalIntegrable (fun t => ∑ n∈range N,term a b c n t) volume 0 1 := by
  convert IntervalIntegrable.sum (range N) (fun n _ => term_integrable a b c hb hcb n) using 1
  funext t
  simp only [Finset.sum_apply]

theorem finite_integral (a b c : ℝ) (hb : 0<b) (hcb : 0<c-b) (N : ℕ) :
    (∫ t in (0:ℝ)..1,∑ n∈range N,term a b c n t)=
      beta b (c-b)*∑ n∈range N,ordinaryHypergeometricCoefficient a b c n := by
  rw [intervalIntegral.integral_finsetSum (fun n _ => term_integrable a b c hb hcb n)]
  simp_rw [term_integral a b c hb hcb]
  rw [mul_sum]

/-- Actual H moments, not a separate hypergeometric function. -/
theorem H_term_integral (n : ℕ) :
    (∫ t in (0:ℝ)..1,term (7/48) (23/48) (9/8) n t)=
      (Real.Gamma (23/48)*Real.Gamma (31/48)/Real.Gamma (9/8))*ThinPartVertexHTail.coefficient n := by
  rw [term_integral _ _ _ (by norm_num) (by norm_num)]
  congr 1
  · rw [beta_eq_gamma _ _ (by norm_num) (by norm_num)]
    norm_num
  · unfold ThinPartVertexHTail.coefficient
    norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,
      ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2]

theorem h_term_integral (n : ℕ) :
    (∫ t in (0:ℝ)..1,term (17/48) (1/48) (7/8) n t)=
      (Real.Gamma (1/48)*Real.Gamma (41/48)/Real.Gamma (7/8))*ThinPartVertexCoefficientTail.coefficient n := by
  rw [term_integral _ _ _ (by norm_num) (by norm_num)]
  congr 1
  · rw [beta_eq_gamma _ _ (by norm_num) (by norm_num)]
    norm_num
  · unfold ThinPartVertexCoefficientTail.coefficient
    norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c]

theorem H_finite_integral (N : ℕ) :
    (∫ t in (0:ℝ)..1,∑ n∈range N,term (7/48) (23/48) (9/8) n t)=
      (Real.Gamma (23/48)*Real.Gamma (31/48)/Real.Gamma (9/8))*∑ n∈range N,ThinPartVertexHTail.coefficient n := by
  rw [intervalIntegral.integral_finsetSum (fun n _ => term_integrable _ _ _ (by norm_num) (by norm_num) n)]
  simp_rw [H_term_integral]
  rw [mul_sum]

theorem h_finite_integral (N : ℕ) :
    (∫ t in (0:ℝ)..1,∑ n∈range N,term (17/48) (1/48) (7/8) n t)=
      (Real.Gamma (1/48)*Real.Gamma (41/48)/Real.Gamma (7/8))*∑ n∈range N,ThinPartVertexCoefficientTail.coefficient n := by
  rw [intervalIntegral.integral_finsetSum (fun n _ => term_integrable _ _ _ (by norm_num) (by norm_num) n)]
  simp_rw [h_term_integral]
  rw [mul_sum]


theorem term_nonneg (a b c t : ℝ) (ha : 0<a) (n : ℕ) (ht : t∈Set.Icc 0 1) :
    0≤term a b c n t := by
  have hp := ascPochhammer_pos n a ha
  have ht0 := ht.1
  have ht1 : 0≤1-t := sub_nonneg.mpr ht.2
  unfold term kernel
  positivity

/-- The norm integral is an actual integral of a nonnegative term. -/
theorem norm_term_integral_eq (a b c : ℝ) (ha : 0<a) (n : ℕ) :
    (∫ t in (0:ℝ)..1,‖term a b c n t‖)=∫ t in (0:ℝ)..1,term a b c n t := by
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro t ht
  change ‖term a b c n t‖=term a b c n t
  rw [Real.norm_eq_abs,abs_of_nonneg (term_nonneg a b c t ha n ⟨ht.1.le,ht.2.le⟩)]

theorem H_norm_integrals_summable :
    Summable (fun n => ∫ t in (0:ℝ)..1,‖term (7/48) (23/48) (9/8) n t‖) := by
  simp_rw [norm_term_integral_eq (7/48) (23/48) (9/8) (by norm_num),H_term_integral]
  exact ThinPartVertexHTail.coefficient_tail_summable.comp_nat_add.mul_left _

theorem h_norm_integrals_summable :
    Summable (fun n => ∫ t in (0:ℝ)..1,‖term (17/48) (1/48) (7/8) n t‖) := by
  simp_rw [norm_term_integral_eq (17/48) (1/48) (7/8) (by norm_num),h_term_integral]
  exact ThinPartVertexCoefficientTail.coefficient_tail_summable.comp_nat_add.mul_left _

/-- The literal H Euler polynomial weight, including its endpoint singular exponents. -/
theorem H_finite_weighted (N : ℕ) :
    (∫ t in (0:ℝ)..1,t^(-25/48:ℝ)*(1-t)^(-17/48:ℝ)*
      ∑ n∈range N,((ascPochhammer ℝ n).eval (7/48)/(n.factorial:ℝ))*t^n)=
      (Real.Gamma (23/48)*Real.Gamma (31/48)/Real.Gamma (9/8))*
        ∑ n∈range N,ThinPartVertexHTail.coefficient n := by
  rw [←H_finite_integral]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [mul_sum,term,kernel]
  apply Finset.sum_congr rfl
  intro n hn
  norm_num
  ring

theorem H_finite_weighted_integrable (N : ℕ) :
    IntervalIntegrable (fun t : ℝ => t^(-25/48:ℝ)*(1-t)^(-17/48:ℝ)*
      ∑ n∈range N,((ascPochhammer ℝ n).eval (7/48)/(n.factorial:ℝ))*t^n) volume 0 1 := by
  convert finite_integrable (7/48) (23/48) (9/8) (by norm_num) (by norm_num) N using 1
  funext t
  simp only [mul_sum,term,kernel]
  apply Finset.sum_congr rfl
  intro n hn
  norm_num
  ring

/-- A positive nonconstant actual H term; the Gamma moment is nonvacuous. -/
theorem H_first_moment :
    (∫ t in (0:ℝ)..1,term (7/48) (23/48) (9/8) 1 t)=
      (Real.Gamma (23/48)*Real.Gamma (31/48)/Real.Gamma (9/8))*(161/2592) ∧
    0<(∫ t in (0:ℝ)..1,term (7/48) (23/48) (9/8) 1 t) := by
  have he : ThinPartVertexHTail.coefficient 1=161/2592 := by
    norm_num [ThinPartVertexHTail.coefficient,ThinPartVertexChartConstants.a,
      ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2,
      ordinaryHypergeometricCoefficient,ascPochhammer_succ_eval]
  rw [H_term_integral,he]
  exact ⟨rfl,by positivity⟩


/-- Infinite interchange is justified by integrable positive terms and the
already proved coefficient convergence, not a totalized-sum convention. -/
theorem endpoint_moment_of_summable (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hcb : 0<c-b)
    (hs : Summable (fun n => ordinaryHypergeometricCoefficient a b c n)) :
    (∫ t in (0:ℝ)..1,∑' n,term a b c n t)=
      beta b (c-b)*∑' n,ordinaryHypergeometricCoefficient a b c n := by
  have hint : ∀ n,IntegrableOn (term a b c n) (Set.Ioc 0 1) volume := fun n =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1)).mp
      (term_integrable a b c hb hcb n)
  have hsum : Summable (fun n => ∫ t in (Set.Ioc (0:ℝ) 1),‖term a b c n t‖) := by
    simp_rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      norm_term_integral_eq a b c ha,term_integral a b c hb hcb]
    exact hs.mul_left _
  have hi := MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←hi]
  simp_rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),term_integral a b c hb hcb]
  exact tsum_mul_left

/-- The actual H endpoint is attached to this convergent moment integral. -/
theorem H_endpoint_moment :
    (∫ t in (0:ℝ)..1,∑' n,term (7/48) (23/48) (9/8) n t)=
      (Real.Gamma (23/48)*Real.Gamma (31/48)/Real.Gamma (9/8))*
        (ThinPartVertexHypergeometric.H 1).re := by
  have hs : Summable ThinPartVertexHTail.coefficient :=
    ThinPartVertexHTail.coefficient_tail_summable.comp_nat_add
  have he : (ThinPartVertexHypergeometric.H 1).re=∑' n,ThinPartVertexHTail.coefficient n := by
    rw [ThinPartVertexHTail.endpoint_sum,Complex.ofReal_re,hs.tsum_eq_zero_add,
      ThinPartVertexHTail.coefficient_zero]
  have hc : (fun n => ordinaryHypergeometricCoefficient (7/48:ℝ) (23/48) (9/8) n)=
      ThinPartVertexHTail.coefficient := by
    funext n
    norm_num [ThinPartVertexHTail.coefficient,ThinPartVertexChartConstants.a,
      ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2]
  rw [endpoint_moment_of_summable _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hc] using hs),hc,←he,beta_eq_gamma _ _ (by norm_num) (by norm_num)]
  norm_num

theorem h_endpoint_moment :
    (∫ t in (0:ℝ)..1,∑' n,term (17/48) (1/48) (7/8) n t)=
      (Real.Gamma (1/48)*Real.Gamma (41/48)/Real.Gamma (7/8))*
        (ThinPartVertexHypergeometric.h 1).re := by
  have hs : Summable ThinPartVertexCoefficientTail.coefficient :=
    ThinPartVertexCoefficientTail.coefficient_tail_summable.comp_nat_add
  have he : (ThinPartVertexHypergeometric.h 1).re=∑' n,ThinPartVertexCoefficientTail.coefficient n := by
    rw [ThinPartVertexCoefficientTail.endpoint_sum,Complex.ofReal_re,hs.tsum_eq_zero_add,
      ThinPartVertexCoefficientTail.coefficient_zero]
  have hc : (fun n => ordinaryHypergeometricCoefficient (17/48:ℝ) (1/48) (7/8) n)=
      ThinPartVertexCoefficientTail.coefficient := by
    funext n
    norm_num [ThinPartVertexCoefficientTail.coefficient,ThinPartVertexChartConstants.a,
      ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c]
  rw [endpoint_moment_of_summable _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [hc] using hs),hc,←he,beta_eq_gamma _ _ (by norm_num) (by norm_num)]
  norm_num

end Bolza.ThinPartVertexBetaMoments
