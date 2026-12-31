/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexLegendreBrackets

/-! Finite centered polynomial data derive genuine whole-bracket derivative and weight bounds. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexPolynomialBrackets
open Set Polynomial
open ThinPartVertexLegendreOrthogonality (ordinary)
open ThinPartVertexLegendreWeights (derivativeWeight)

/-- An exact finite bound in the centered variable; no interval-evaluation oracle. -/
def localBudget (p : ℝ[X]) (c r : ℝ) : ℝ :=
  let q := p.comp (C c+X)
  ∑ k∈Finset.range (q.natDegree+1),|q.coeff k| *r^k

theorem localBudget_nonneg (p : ℝ[X]) (c r : ℝ) (hr : 0≤r) : 0≤localBudget p c r := by
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

/-- The finite centered coefficients bound the actual polynomial on the entire closed interval. -/
theorem eval_bound (p : ℝ[X]) (c r x : ℝ) (hx : |x-c|≤r) :
    |p.eval x|≤localBudget p c r := by
  let q := p.comp (C c+X)
  have he : q.eval (x-c)=p.eval x := by simp [q,Polynomial.eval_comp]
  rw [←he,Polynomial.eval_eq_sum_range]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx k) (abs_nonneg _)

/-- Genuine real mean value, with its derivative bound derived from finite coefficients. -/
theorem polynomial_change (p : ℝ[X]) (c r x : ℝ) (hr : 0≤r) (hx : |x-c|≤r) :
    |p.eval x-p.eval c|≤localBudget p.derivative c r*|x-c| := by
  have hm : ∀ t∈Icc (c-r) (c+r),|p.derivative.eval t|≤localBudget p.derivative c r := by
    intro t ht
    exact eval_bound p.derivative c r t (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have h := (convex_Icc (c-r) (c+r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (p.hasDerivAt t).hasDerivWithinAt) (by
      intro t ht
      simpa only [Real.norm_eq_abs] using hm t ht)
    (show c∈Icc (c-r) (c+r) from ⟨by linarith,by linarith⟩)
    (show x∈Icc (c-r) (c+r) from ⟨by have := (abs_le.mp hx).1;linarith,
      by have := (abs_le.mp hx).2;linarith⟩)
  simpa only [Real.norm_eq_abs] using h

/-- A center-value enclosure and a finite second-derivative budget give a WHOLE-bracket band. -/
theorem derivative_band (p : ℝ[X]) (a b c r H V eps L U : ℝ)
    (hr : 0≤r) (ha : c-r≤a) (hb : b≤c+r)
    (hH : localBudget p.derivative.derivative c r≤H)
    (hV : |p.derivative.eval c-V|≤eps)
    (hL : L≤|V|-(eps+H*r)) (hU : |V|+(eps+H*r)≤U) :
    ∀ t∈Icc a b,L≤|p.derivative.eval t| ∧ |p.derivative.eval t|≤U := by
  intro t ht
  have hx : |t-c|≤r := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hchange := polynomial_change p.derivative c r t hr hx
  have hbound : |p.derivative.eval t-p.derivative.eval c|≤H*r :=
    hchange.trans (mul_le_mul hH hx (abs_nonneg _) ((localBudget_nonneg _ _ _ hr).trans hH))
  have herr := abs_add_le (p.derivative.eval t-p.derivative.eval c) (p.derivative.eval c-V)
  rw [sub_add_sub_cancel] at herr
  have he : |p.derivative.eval t-V|≤eps+H*r := by linarith
  have hlow := abs_sub_abs_le_abs_sub V (p.derivative.eval t)
  rw [abs_sub_comm V] at hlow
  have hu := abs_add_le (p.derivative.eval t-V) V
  rw [sub_add_cancel] at hu
  constructor <;> linarith

/-- Actual selected Legendre roots receive the old weight band without a supplied uniform law. -/
theorem selected_weights (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (hs : ∀ i,(ordinary n).eval (a i)*(ordinary n).eval (b i)<0)
    (R L U c r H V eps : Fin n → ℝ)
    (hR : ∀ i,0≤R i ∧ R i<1) (hL : ∀ i,0<L i)
    (ha : ∀ i,-R i≤a i) (hb : ∀ i,b i≤R i)
    (hr : ∀ i,0≤r i) (hleft : ∀ i,c i-r i≤a i) (hright : ∀ i,b i≤c i+r i)
    (hH : ∀ i,localBudget (ordinary n).derivative.derivative (c i) (r i)≤H i)
    (hV : ∀ i,|(ordinary n).derivative.eval (c i)-V i|≤eps i)
    (hlow : ∀ i,L i≤|V i|-(eps i+H i*r i))
    (hupp : ∀ i,|V i|+(eps i+H i*r i)≤U i) :
    ∀ i,derivativeWeight n (ThinPartVertexLegendreBrackets.roots n a b hab hs i)∈
      Icc (2/(U i)^2) (2/((1-(R i)^2)*(L i)^2)) := by
  apply ThinPartVertexLegendreBrackets.selected_weight_bounds n a b hab hs R L U hR hL ha hb
  intro i
  exact derivative_band (ordinary n) (a i) (b i) (c i) (r i) (H i) (V i) (eps i)
    (L i) (U i) (hr i) (hleft i) (hright i) (hH i) (hV i) (hlow i) (hupp i)

/-- Literal P2 second derivative and finite budget, derived from its actual polynomial. -/
theorem two_second_budget (c r : ℝ) :
    (ordinary 2).derivative.derivative=C 3 ∧
    localBudget (ordinary 2).derivative.derivative c r=3 := by
  have hp : (ordinary 2).derivative=C 3*X := by
    apply Polynomial.funext
    intro x
    simpa using ThinPartVertexLegendreBrackets.two_derivative x
  have hq : (ordinary 2).derivative.derivative=C 3 := by rw [hp];simp
  refine ⟨hq,?_⟩
  rw [hq]
  norm_num [localBudget]

/-- Both actual rational sign brackets recover the genuine uniform band from finite center data. -/
theorem two_derived_band (i : Fin 2) :
    ∀ t∈Icc (ThinPartVertexLegendreBrackets.twoA i) (ThinPartVertexLegendreBrackets.twoB i),
      3/2≤|(ordinary 2).derivative.eval t| ∧ |(ordinary 2).derivative.eval t|≤9/4 := by
  let c : ℝ := ![-5/8,5/8] i
  apply derivative_band (ordinary 2) _ _ c (1/8) 3 (3*c) 0 (3/2) (9/4)
  · norm_num
  · fin_cases i <;> norm_num [c,ThinPartVertexLegendreBrackets.twoA]
  · fin_cases i <;> norm_num [c,ThinPartVertexLegendreBrackets.twoB]
  · exact (two_second_budget c (1/8)).2.le
  · rw [ThinPartVertexLegendreBrackets.two_derivative];norm_num
  · fin_cases i <;> norm_num [c]
  · fin_cases i <;> norm_num [c]

/-- The same sign-selected roots inherit actual weight intervals from the derived finite-data band. -/
theorem two_selected_weights (i : Fin 2) :
    derivativeWeight 2 (ThinPartVertexLegendreBrackets.roots 2
      ThinPartVertexLegendreBrackets.twoA ThinPartVertexLegendreBrackets.twoB
      ThinPartVertexLegendreBrackets.two_data.1 ThinPartVertexLegendreBrackets.two_data.2.1 i)∈
        Icc (32/81:ℝ) (128/63:ℝ) := by
  have hm := ThinPartVertexLegendreBrackets.roots_mem 2
    ThinPartVertexLegendreBrackets.twoA ThinPartVertexLegendreBrackets.twoB
    ThinPartVertexLegendreBrackets.two_data.1 ThinPartVertexLegendreBrackets.two_data.2.1 i
  have h := ThinPartVertexLegendreBrackets.root_weight_interval 2
    (ThinPartVertexLegendreBrackets.twoA i) (ThinPartVertexLegendreBrackets.twoB i)
    (3/4) (3/2) (9/4) _ (by norm_num) (by norm_num)
    (by fin_cases i <;> norm_num [ThinPartVertexLegendreBrackets.twoA])
    (by fin_cases i <;> norm_num [ThinPartVertexLegendreBrackets.twoB])
    (two_derived_band i) ⟨hm.1.le,hm.2.le⟩
  norm_num at h
  exact h

/-- A nonzero derivative-center error survives the whole-bracket estimate. -/
theorem nonzero_center_model :
    ∀ t∈Icc (1/2:ℝ) (3/4),3/2≤|(ordinary 2).derivative.eval t| ∧
      |(ordinary 2).derivative.eval t|≤11/4 := by
  apply derivative_band (ordinary 2) (1/2) (3/4) (5/8) (1/8) 3 (17/8) (1/4) (3/2) (11/4)
  · norm_num
  · norm_num
  · norm_num
  · exact (two_second_budget (5/8) (1/8)).2.le
  · rw [ThinPartVertexLegendreBrackets.two_derivative];norm_num
  · norm_num
  · norm_num

end Bolza.ThinPartVertexPolynomialBrackets
