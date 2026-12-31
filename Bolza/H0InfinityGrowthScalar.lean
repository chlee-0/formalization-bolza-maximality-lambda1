/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0InfinityGrowthDevelopment
open Complex Filter Asymptotics Bornology
open scoped Topology

/-- Uniform punctured square-coordinate bounds control every large complex base point. -/
theorem square_coordinate_growth (F : ℂ → ℂ) (delta C : ℝ) (hd : 0<delta)
    (hlocal : ∀ w : ℂ,w≠0 → ‖w‖<delta →
      ‖F ((w^2)⁻¹)‖*‖w‖^4≤C) :
    F =O[cobounded ℂ] (fun z => z^2) := by
  apply IsBigO.of_bound C
  filter_upwards [eventually_cobounded_le_norm (1+1/delta^2 : ℝ)] with z hz
  have hds : 0<delta^2 := sq_pos_of_pos hd
  have hnz : 0<‖z‖ := lt_of_lt_of_le (by positivity : 0<(1+1/delta^2 : ℝ)) hz
  have hz0 : z≠0 := norm_pos_iff.mp hnz
  have hlarge : 1/delta^2<‖z‖ := lt_of_lt_of_le (by linarith) hz
  have hmul : 1<‖z‖*delta^2 := (div_lt_iff₀ hds).mp hlarge
  have hinv : ‖z‖⁻¹<delta^2 := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ hnz).mpr
    nlinarith [hmul]
  let w : ℂ := (z⁻¹)^(2⁻¹ : ℂ)
  have hw : w^2=z⁻¹ := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ)≠0)
  have hw0 : w≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2 : ℕ)≠0)] at hw
    exact (inv_ne_zero hz0) hw.symm
  have hnorm : ‖w‖^2=‖z‖⁻¹ := by rw [← norm_pow,hw,norm_inv]
  have hsmall : ‖w‖<delta := by nlinarith [norm_nonneg w]
  have hid : (w^2)⁻¹=z := by rw [hw,inv_inv]
  have hfour : ‖w‖^4=(‖z‖⁻¹)^2 := by
    calc
      _ = (‖w‖^2)^2 := by ring
      _ = _ := by rw [hnorm]
  have h := hlocal w hw0 hsmall
  rw [hid,hfour] at h
  have hdiv : ‖F z‖/‖z‖^2≤C := by
    simpa only [div_eq_mul_inv,inv_pow] using h
  have hbound := (div_le_iff₀ (sq_pos_of_pos hnz)).mp hdiv
  simpa only [norm_pow] using hbound

/-- Bounded local numerator and a nonzero continuous unit derive the needed growth input. -/
theorem factorization_growth (F a d : ℂ → ℂ) (delta : ℝ) (hdelta : 0<delta)
    (ha : ContinuousAt a 0) (hd : ContinuousAt d 0) (hd0 : d 0≠0)
    (hfactor : ∀ w : ℂ,w≠0 → ‖w‖<delta →
      F ((w^2)⁻¹)=a w/(w^4*d w)) :
    F =O[cobounded ℂ] (fun z => z^2) := by
  have hc : ContinuousAt (fun w => ‖a w/d w‖) 0 := (ha.div hd hd0).norm
  have hb : ∀ᶠ w in 𝓝 (0 : ℂ),‖a w/d w‖<‖a 0/d 0‖+1 :=
    hc.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hb
  apply square_coordinate_growth F (min delta r) (‖a 0/d 0‖+1) (lt_min hdelta hr)
  intro w hw0 hsmall
  have hwdelta : ‖w‖<delta := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hwr : dist w 0<r := by
    simpa only [dist_zero_right] using lt_of_lt_of_le hsmall (min_le_right _ _)
  have hnw : ‖w‖≠0 := norm_ne_zero_iff.mpr hw0
  calc
    ‖F ((w^2)⁻¹)‖*‖w‖^4 = ‖a w/d w‖ := by
      rw [hfactor w hw0 hwdelta,norm_div,norm_mul,norm_pow,norm_div]
      rw [mul_comm (‖w‖^4) ‖d w‖,← div_div,div_mul_cancel₀ _ (pow_ne_zero _ hnw)]
    _ ≤ ‖a 0/d 0‖+1 := (hball hwr).le

/-- Entire functions with the actual order-four square-coordinate factor are quadratic. -/
theorem polynomial_classification (F a d : ℂ → ℂ) (delta : ℝ) (hdelta : 0<delta)
    (hF : Differentiable ℂ F) (ha : ContinuousAt a 0) (hd : ContinuousAt d 0) (hd0 : d 0≠0)
    (hfactor : ∀ w : ℂ,w≠0 → ‖w‖<delta →
      F ((w^2)⁻¹)=a w/(w^4*d w)) :
    ∃ p : Polynomial ℂ,p.natDegree≤2 ∧ F=p.eval :=
  hF.exists_eq_polynomial_eval_of_isBigO_pow (factorization_growth F a d delta hdelta ha hd hd0 hfactor)

/-- The degree-two bound includes a nonconstant sharp model. -/
theorem quadratic_model :
    (∀ w : ℂ,w≠0 → ((w^2)⁻¹)^2=(1 : ℂ)/(w^4*1)) ∧
    (∃ p : Polynomial ℂ,p.natDegree≤2 ∧ (fun z : ℂ => z^2)=p.eval) ∧
    (Polynomial.X^2 : Polynomial ℂ).natDegree=2 := by
  have hfactor (w : ℂ) (hw : w≠0) (_hsmall : ‖w‖<(1 : ℝ)) :
      ((w^2)⁻¹)^2=(1 : ℂ)/(w^4*1) := by
    field_simp [hw]
  refine ⟨?_,?_,by simp⟩
  · intro w hw
    field_simp [hw]
  · have hSquare : Differentiable ℂ (fun z : ℂ => z^2) :=
      differentiable_pow (𝕜 := ℂ) 2
    exact polynomial_classification (fun z : ℂ => z^2) (fun _ => 1) (fun _ => 1) 1
      (by norm_num) hSquare continuousAt_const continuousAt_const
      (by norm_num) hfactor
end Bolza.H0InfinityGrowthDevelopment

run_cmd do
  for n in [``Bolza.H0InfinityGrowthDevelopment.square_coordinate_growth,
      ``Bolza.H0InfinityGrowthDevelopment.factorization_growth,
      ``Bolza.H0InfinityGrowthDevelopment.polynomial_classification,
      ``Bolza.H0InfinityGrowthDevelopment.quadratic_model] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0InfinityGrowthDevelopment.square_coordinate_growth
#print axioms Bolza.H0InfinityGrowthDevelopment.square_coordinate_growth
#print Bolza.H0InfinityGrowthDevelopment.factorization_growth
#print axioms Bolza.H0InfinityGrowthDevelopment.factorization_growth
#print Bolza.H0InfinityGrowthDevelopment.polynomial_classification
#print axioms Bolza.H0InfinityGrowthDevelopment.polynomial_classification
#print Bolza.H0InfinityGrowthDevelopment.quadratic_model
#print axioms Bolza.H0InfinityGrowthDevelopment.quadratic_model
#print Complex.cpow_nat_inv_pow
#print axioms Complex.cpow_nat_inv_pow
#print Differentiable.exists_eq_polynomial_eval_of_isBigO_pow
#print axioms Differentiable.exists_eq_polynomial_eval_of_isBigO_pow
