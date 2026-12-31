/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexEllipseNeighborhood

/-! A telescoping coefficient majorant for the actual vertex h series.
No endpoint Gamma identity or whole-unit denominator conclusion is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.ThinPartVertexCoefficientTail
open Complex Finset

/-- Actual real coefficients of the retained local h series. -/
def coefficient (n : ℕ) : ℝ := ordinaryHypergeometricCoefficient
  ThinPartVertexChartConstants.a ThinPartVertexChartConstants.b ThinPartVertexChartConstants.c n
/-- Positive binomial companion, used only for its telescoping differences. -/
def companion (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval (1/2)/(n.factorial:ℝ)
def tail (n : ℕ) : ℝ := companion n/(2*((n:ℝ)+1))

theorem coefficient_nonneg (n : ℕ) : 0≤coefficient n :=
  (ThinPartVertexDenominator.coefficient_bounds _ _ _
    (by norm_num [ThinPartVertexChartConstants.a]) (by norm_num [ThinPartVertexChartConstants.b])
    (by norm_num [ThinPartVertexChartConstants.c])
    (by norm_num [ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.c])
    (by norm_num [ThinPartVertexChartConstants.b]) n).1

theorem companion_pos (n : ℕ) : 0<companion n :=
  div_pos (ascPochhammer_pos n (1/2:ℝ) (by norm_num)) (by positivity)

theorem tail_pos (n : ℕ) : 0<tail n := div_pos (companion_pos n) (by positivity)

theorem coefficient_recurrence (n : ℕ) :
    coefficient (n+1)=coefficient n*((n+17/48:ℝ)*(n+1/48))/((n+7/8:ℝ)*(n+1)) := by
  have hc := (ascPochhammer_pos n (7/8:ℝ) (by norm_num)).ne'
  have hn : (n:ℝ)+7/8≠0 := by positivity
  have hn1 : (n:ℝ)+1≠0 := by positivity
  have hf : (n.factorial:ℝ)≠0 := by positivity
  norm_num [coefficient,ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,
    ThinPartVertexChartConstants.c,ordinaryHypergeometricCoefficient,
    ascPochhammer_succ_eval,Nat.factorial_succ]
  field_simp
  ring

theorem companion_recurrence (n : ℕ) :
    companion (n+1)=companion n*((n:ℝ)+1/2)/((n:ℝ)+1) := by
  unfold companion
  rw [ascPochhammer_succ_eval,Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem tail_difference (n : ℕ) : tail n=companion n-companion (n+1) := by
  rw [companion_recurrence,tail]
  have hn : (n:ℝ)+1≠0 := by positivity
  field_simp
  ring

theorem tail_recurrence (n : ℕ) :
    tail (n+1)=tail n*((n:ℝ)+1/2)/((n:ℝ)+2) := by
  rw [tail,companion_recurrence,tail]
  push_cast
  have hn : (n:ℝ)+1≠0 := by positivity
  have hn2 : (n:ℝ)+2≠0 := by positivity
  field_simp
  ring

/-- Exact polynomial comparison, proved independently. -/
theorem ratio_comparison (x : ℝ) (hx : 1≤x) :
    ((x+17/48)*(x+1/48))/((x+7/8)*(x+1))≤(x+1/2)/(x+2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have he : (x+7/8)*(x+1)*(x+1/2)-(x+17/48)*(x+1/48)*(x+2)=
      (2431*x+974)/2304 := by ring
  nlinarith

theorem coefficient_majorant (n : ℕ) : coefficient (n+1)≤(17/252)*tail (n+1) := by
  induction n with
  | zero =>
    norm_num [coefficient,companion,tail,ordinaryHypergeometricCoefficient,
      ascPochhammer_succ_eval,ThinPartVertexChartConstants.a,ThinPartVertexChartConstants.b,ThinPartVertexChartConstants.c]
  | succ n ih =>
    rw [coefficient_recurrence,tail_recurrence]
    have hr := ratio_comparison (n+1) (by norm_num)
    push_cast at hr ⊢
    have hm := mul_le_mul ih hr (by positivity : (0:ℝ)≤((n+1:ℝ)+17/48)*((n+1:ℝ)+1/48)/
      (((n+1:ℝ)+7/8)*((n+1:ℝ)+1))) (mul_nonneg (by norm_num) (tail_pos (n+1)).le)
    convert hm using 1 <;> ring

theorem tail_partial_sum (N : ℕ) :
    ∑ n∈range N,tail (n+1)=1/2-companion (N+1) := by
  induction N with
  | zero => norm_num [companion,ascPochhammer_succ_eval]
  | succ N ih =>
    rw [sum_range_succ,ih,tail_difference]
    ring

theorem coefficient_tail_partial_bound (N : ℕ) : ∑ n∈range N,coefficient (n+1)≤17/504 := by
  calc
    _ ≤ ∑ n∈range N,(17/252)*tail (n+1) := sum_le_sum (fun n _ => coefficient_majorant n)
    _ = (17/252)*(1/2-companion (N+1)) := by rw [←mul_sum,tail_partial_sum]
    _ ≤ _ := by nlinarith [companion_pos (N+1)]

theorem coefficient_tail_summable : Summable (fun n => coefficient (n+1)) :=
  summable_of_sum_range_le (fun n => coefficient_nonneg (n+1)) coefficient_tail_partial_bound

theorem coefficient_tail_tsum_bound : (∑' n,coefficient (n+1))≤17/504 :=
  Real.tsum_le_of_sum_range_le (fun n => coefficient_nonneg (n+1)) coefficient_tail_partial_bound

/-- Exact coefficient interpretation of the same actual h function. -/
theorem h_eq_tsum (w : ℂ) : ThinPartVertexHypergeometric.h w=∑' n,(coefficient n:ℂ)*w^n := by
  rw [ThinPartVertexHypergeometric.h,ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  rw [smul_eq_mul]
  change ordinaryHypergeometricCoefficient (ThinPartVertexChartConstants.a:ℂ)
    (ThinPartVertexChartConstants.b:ℂ) (ThinPartVertexChartConstants.c:ℂ) n*w^n=_
  rw [ThinPartVertexDenominator.coefficient_ofReal]
  rfl

theorem coefficient_zero : coefficient 0=1 := by simp [coefficient,ordinaryHypergeometricCoefficient]

theorem term_norm_bound (w : ℂ) (hw : ‖w‖≤1) (n : ℕ) :
    ‖(coefficient n:ℂ)*w^n‖≤coefficient n := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coefficient_nonneg n),norm_pow]
  have hp : ‖w‖^n≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg w) hw n
  nlinarith [coefficient_nonneg n]

/-- Actual convergence holds throughout the closed unit disk. -/
theorem h_summable (w : ℂ) (hw : ‖w‖≤1) : Summable (fun n => (coefficient n:ℂ)*w^n) := by
  have hs : Summable (fun n => (coefficient (n+1):ℂ)*w^(n+1)) :=
    coefficient_tail_summable.of_norm_bounded (fun n => term_norm_bound w hw (n+1))
  exact hs.comp_nat_add

/-- The comparison also proves absolute convergence, including the unit circle. -/
theorem h_norm_summable (w : ℂ) (hw : ‖w‖≤1) :
    Summable (fun n => ‖(coefficient n:ℂ)*w^n‖) := by
  have hs : Summable (fun n => ‖(coefficient (n+1):ℂ)*w^(n+1)‖) :=
    coefficient_tail_summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => term_norm_bound w hw (n+1))
  exact hs.comp_nat_add

/-- Uniform closed-unit-disk tail bound, derived from actual coefficients. -/
theorem h_sub_one_bound (w : ℂ) (hw : ‖w‖≤1) :
    ‖ThinPartVertexHypergeometric.h w-1‖≤17/504 := by
  rw [h_eq_tsum,(h_summable w hw).tsum_eq_zero_add]
  simp only [coefficient_zero,Complex.ofReal_one,pow_zero,mul_one,add_sub_cancel_left]
  exact (tsum_of_norm_bounded coefficient_tail_summable.hasSum
    (fun n => term_norm_bound w hw (n+1))).trans coefficient_tail_tsum_bound

theorem h_norm_bounds (w : ℂ) (hw : ‖w‖≤1) :
    487/504≤‖ThinPartVertexHypergeometric.h w‖ ∧ ‖ThinPartVertexHypergeometric.h w‖≤521/504 := by
  have hl := norm_sub_norm_le (1:ℂ) (ThinPartVertexHypergeometric.h w)
  rw [norm_one,norm_sub_rev] at hl
  have hu := norm_sub_le (ThinPartVertexHypergeometric.h w-1) (-1:ℂ)
  norm_num at hu
  constructor <;> linarith [h_sub_one_bound w hw]

theorem h_ne (w : ℂ) (hw : ‖w‖≤1) : ThinPartVertexHypergeometric.h w≠0 :=
  norm_pos_iff.mp (by linarith [(h_norm_bounds w hw).1])

/-- The actual endpoint is the convergent real coefficient sum, not a Gamma premise. -/
theorem endpoint_sum : ThinPartVertexHypergeometric.h 1=
    ((1+∑' n,coefficient (n+1):ℝ):ℂ) := by
  rw [h_eq_tsum,(h_summable 1 (by norm_num)).tsum_eq_zero_add]
  simp only [coefficient_zero,Complex.ofReal_one,one_pow,mul_one]
  rw [←Complex.ofReal_tsum,Complex.ofReal_add,Complex.ofReal_one]

/-- Boundary values are actual convergent series; no boundary analyticity is asserted. -/
theorem endpoint_bounds :
    (ThinPartVertexHypergeometric.h 1).im=0 ∧
    1≤(ThinPartVertexHypergeometric.h 1).re ∧
    (ThinPartVertexHypergeometric.h 1).re≤521/504 := by
  rw [endpoint_sum]
  simp only [Complex.ofReal_im,Complex.ofReal_re]
  have hl : 0≤∑' n,coefficient (n+1) := tsum_nonneg (fun n => coefficient_nonneg (n+1))
  exact ⟨trivial,by linarith,by linarith [coefficient_tail_tsum_bound]⟩

theorem boundary_nonreal_model : ThinPartVertexHypergeometric.h I≠0 ∧
    487/504≤‖ThinPartVertexHypergeometric.h I‖ ∧ ‖ThinPartVertexHypergeometric.h I-1‖≤17/504 :=
  ⟨h_ne I (by norm_num),(h_norm_bounds I (by norm_num)).1,h_sub_one_bound I (by norm_num)⟩

end Bolza.ThinPartVertexCoefficientTail
