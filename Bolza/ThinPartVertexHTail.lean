/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexCoefficientTail

/-! A telescoping coefficient majorant for the actual vertex H series.
No endpoint Gamma identity or whole-unit denominator conclusion is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexHTail
open Complex Finset
open ThinPartVertexCoefficientTail (companion tail companion_pos tail_pos tail_recurrence tail_partial_sum)

/-- Actual real coefficients of the retained local H series. -/
def coefficient (n : ℕ) : ℝ := ordinaryHypergeometricCoefficient
  (ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.a) (ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.b) (ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.a-ThinPartVertexChartConstants.b+1) n
theorem coefficient_nonneg (n : ℕ) : 0≤coefficient n :=
  (ThinPartVertexDenominator.coefficient_bounds _ _ _
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2]) (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2])
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2])
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2])
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2]) n).1

theorem coefficient_recurrence (n : ℕ) :
    coefficient (n+1)=coefficient n*((n+7/48:ℝ)*(n+23/48))/((n+9/8:ℝ)*(n+1)) := by
  have hc := (ascPochhammer_pos n (9/8:ℝ) (by norm_num)).ne'
  have hn : (n:ℝ)+9/8≠0 := by positivity
  have hn1 : (n:ℝ)+1≠0 := by positivity
  have hf : (n.factorial:ℝ)≠0 := by positivity
  norm_num [coefficient,ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,
    ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2,ordinaryHypergeometricCoefficient,
    ascPochhammer_succ_eval,Nat.factorial_succ]
  field_simp
  ring

/-- Exact polynomial comparison, proved independently. -/
theorem ratio_comparison (x : ℝ) (hx : 1≤x) :
    ((x+7/48)*(x+23/48))/((x+9/8)*(x+1))≤(x+1/2)/(x+2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have he : (x+9/8)*(x+1)*(x+1/2)-(x+7/48)*(x+23/48)*(x+2)=
      (1999*x+974)/2304 := by ring
  nlinarith

theorem coefficient_majorant (n : ℕ) : coefficient (n+1)≤(161/324)*tail (n+1) := by
  induction n with
  | zero =>
    norm_num [coefficient,companion,tail,ordinaryHypergeometricCoefficient,
      ascPochhammer_succ_eval,ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c,ThinPartVertexChartConstants.c2]
  | succ n ih =>
    rw [coefficient_recurrence,tail_recurrence]
    have hr := ratio_comparison (n+1) (by norm_num)
    push_cast at hr ⊢
    have hm := mul_le_mul ih hr (by positivity : (0:ℝ)≤((n+1:ℝ)+7/48)*((n+1:ℝ)+23/48)/
      (((n+1:ℝ)+9/8)*((n+1:ℝ)+1))) (mul_nonneg (by norm_num) (tail_pos (n+1)).le)
    convert hm using 1 <;> ring

theorem coefficient_tail_partial_bound (N : ℕ) : ∑ n∈range N,coefficient (n+1)≤161/648 := by
  calc
    _ ≤ ∑ n∈range N,(161/324)*tail (n+1) := sum_le_sum (fun n _ => coefficient_majorant n)
    _ = (161/324)*(1/2-companion (N+1)) := by rw [←mul_sum,tail_partial_sum]
    _ ≤ _ := by nlinarith [companion_pos (N+1)]

theorem coefficient_tail_summable : Summable (fun n => coefficient (n+1)) :=
  summable_of_sum_range_le (fun n => coefficient_nonneg (n+1)) coefficient_tail_partial_bound

theorem coefficient_tail_tsum_bound : (∑' n,coefficient (n+1))≤161/648 :=
  Real.tsum_le_of_sum_range_le (fun n => coefficient_nonneg (n+1)) coefficient_tail_partial_bound

/-- Exact coefficient interpretation of the same actual H function. -/
theorem H_eq_tsum (w : ℂ) : ThinPartVertexHypergeometric.H w=∑' n,(coefficient n:ℂ)*w^n := by
  rw [ThinPartVertexHypergeometric.H,ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  rw [smul_eq_mul]
  change ordinaryHypergeometricCoefficient ((ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.a:ℝ):ℂ)
    ((ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.b:ℝ):ℂ) ((ThinPartVertexChartConstants.c2-ThinPartVertexChartConstants.a-ThinPartVertexChartConstants.b+1:ℝ):ℂ) n*w^n=_
  rw [ThinPartVertexDenominator.coefficient_ofReal]
  rfl

theorem coefficient_zero : coefficient 0=1 := by simp [coefficient,ordinaryHypergeometricCoefficient]

theorem term_norm_bound (w : ℂ) (hw : ‖w‖≤1) (n : ℕ) :
    ‖(coefficient n:ℂ)*w^n‖≤coefficient n := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coefficient_nonneg n),norm_pow]
  have hp : ‖w‖^n≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg w) hw n
  nlinarith [coefficient_nonneg n]

/-- Actual convergence holds throughout the closed unit disk. -/
theorem H_summable (w : ℂ) (hw : ‖w‖≤1) : Summable (fun n => (coefficient n:ℂ)*w^n) := by
  have hs : Summable (fun n => (coefficient (n+1):ℂ)*w^(n+1)) :=
    coefficient_tail_summable.of_norm_bounded (fun n => term_norm_bound w hw (n+1))
  exact hs.comp_nat_add

/-- The comparison also proves absolute convergence, including the unit circle. -/
theorem H_norm_summable (w : ℂ) (hw : ‖w‖≤1) :
    Summable (fun n => ‖(coefficient n:ℂ)*w^n‖) := by
  have hs : Summable (fun n => ‖(coefficient (n+1):ℂ)*w^(n+1)‖) :=
    coefficient_tail_summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => term_norm_bound w hw (n+1))
  exact hs.comp_nat_add

/-- Uniform closed-unit-disk tail bound, derived from actual coefficients. -/
theorem H_sub_one_bound (w : ℂ) (hw : ‖w‖≤1) :
    ‖ThinPartVertexHypergeometric.H w-1‖≤161/648 := by
  rw [H_eq_tsum,(H_summable w hw).tsum_eq_zero_add]
  simp only [coefficient_zero,Complex.ofReal_one,pow_zero,mul_one,add_sub_cancel_left]
  exact (tsum_of_norm_bounded coefficient_tail_summable.hasSum
    (fun n => term_norm_bound w hw (n+1))).trans coefficient_tail_tsum_bound

theorem H_norm_bounds (w : ℂ) (hw : ‖w‖≤1) :
    487/648≤‖ThinPartVertexHypergeometric.H w‖ ∧ ‖ThinPartVertexHypergeometric.H w‖≤809/648 := by
  have hl := norm_sub_norm_le (1:ℂ) (ThinPartVertexHypergeometric.H w)
  rw [norm_one,norm_sub_rev] at hl
  have hu := norm_sub_le (ThinPartVertexHypergeometric.H w-1) (-1:ℂ)
  norm_num at hu
  constructor <;> linarith [H_sub_one_bound w hw]

theorem H_ne (w : ℂ) (hw : ‖w‖≤1) : ThinPartVertexHypergeometric.H w≠0 :=
  norm_pos_iff.mp (by linarith [(H_norm_bounds w hw).1])

/-- The actual endpoint is the convergent real coefficient sum, not a Gamma premise. -/
theorem endpoint_sum : ThinPartVertexHypergeometric.H 1=
    ((1+∑' n,coefficient (n+1):ℝ):ℂ) := by
  rw [H_eq_tsum,(H_summable 1 (by norm_num)).tsum_eq_zero_add]
  simp only [coefficient_zero,Complex.ofReal_one,one_pow,mul_one]
  rw [←Complex.ofReal_tsum,Complex.ofReal_add,Complex.ofReal_one]

/-- Boundary values are actual convergent series; no boundary analyticity is asserted. -/
theorem endpoint_bounds :
    (ThinPartVertexHypergeometric.H 1).im=0 ∧
    1≤(ThinPartVertexHypergeometric.H 1).re ∧
    (ThinPartVertexHypergeometric.H 1).re≤809/648 := by
  rw [endpoint_sum]
  simp only [Complex.ofReal_im,Complex.ofReal_re]
  have hl : 0≤∑' n,coefficient (n+1) := tsum_nonneg (fun n => coefficient_nonneg (n+1))
  exact ⟨trivial,by linarith,by linarith [coefficient_tail_tsum_bound]⟩

theorem boundary_nonreal_model : ThinPartVertexHypergeometric.H I≠0 ∧
    487/648≤‖ThinPartVertexHypergeometric.H I‖ ∧ ‖ThinPartVertexHypergeometric.H I-1‖≤161/648 :=
  ⟨H_ne I (by norm_num),(H_norm_bounds I (by norm_num)).1,H_sub_one_bound I (by norm_num)⟩

/-- The same actual quotient is controlled on the entire closed unit disk. -/
theorem quotient_norm_bound (w : ℂ) (hw : ‖w‖≤1) :
    ‖ThinPartVertexHypergeometric.H w/ThinPartVertexHypergeometric.h w‖≤5663/4383 := by
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (ThinPartVertexCoefficientTail.h_ne w hw))).2
  nlinarith [(H_norm_bounds w hw).2,(ThinPartVertexCoefficientTail.h_norm_bounds w hw).1]

theorem quotient_ne (w : ℂ) (hw : ‖w‖≤1) :
    ThinPartVertexHypergeometric.H w/ThinPartVertexHypergeometric.h w≠0 :=
  div_ne_zero (H_ne w hw) (ThinPartVertexCoefficientTail.h_ne w hw)

/-- Analyticity is used only in the open disk, independently of boundary convergence. -/
theorem quotient_analytic (w : ℂ) (hw : ‖w‖<1) :
    AnalyticAt ℂ (fun z => ThinPartVertexHypergeometric.H z/ThinPartVertexHypergeometric.h z) w :=
  (ThinPartVertexHypergeometric.H_analytic w hw).div
    (ThinPartVertexHypergeometric.h_analytic w hw) (ThinPartVertexCoefficientTail.h_ne w hw.le)

theorem quotient_boundary_model :
    ThinPartVertexHypergeometric.H I/ThinPartVertexHypergeometric.h I≠0 ∧
    ‖ThinPartVertexHypergeometric.H I/ThinPartVertexHypergeometric.h I‖≤5663/4383 :=
  ⟨quotient_ne I (by norm_num),quotient_norm_bound I (by norm_num)⟩

end Bolza.ThinPartVertexHTail
