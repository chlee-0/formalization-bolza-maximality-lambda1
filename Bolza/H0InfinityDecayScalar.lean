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
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.H0InfinityDecayScalarDevelopment
open Complex Filter
open scoped Topology

/-- A uniform punctured square-coordinate bound controls every sufficiently large base value. -/
theorem inverse_square_tail (F H : ℂ → ℂ) (C delta : ℝ) (hC : 0<C) (hd : 0<delta)
    (hbound : ∀ w : ℂ,‖w‖<delta → ‖H w‖≤C*‖w‖^2)
    (hform : ∀ w : ℂ,‖w‖<delta → w≠0 → F (1/w^2)=H w) :
    ∃ R : ℝ,0<R ∧ ∀ x : ℂ,R<‖x‖ → ‖F x‖≤C/‖x‖ := by
  refine ⟨max 1 (1/delta^2),lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) (le_max_left _ _),?_⟩
  intro x hx
  have hx1 : 1<‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
  have hxn : 0<‖x‖ := lt_trans (by norm_num) hx1
  have hx0 : x≠0 := norm_pos_iff.mp hxn
  let w : ℂ := (1/x)^(2⁻¹ : ℂ)
  have hw : w^2=1/x := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ)≠0)
  have hw0 : w≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2 : ℕ)≠0)] at hw
    exact (one_div_ne_zero hx0) hw.symm
  have hnorm : ‖w‖^2=1/‖x‖ := by rw [← norm_pow,hw,norm_div,norm_one]
  have hmul : ‖w‖^2*‖x‖=1 := by rw [hnorm];field_simp [ne_of_gt hxn]
  have hlarge : 1<‖x‖*delta^2 :=
    (div_lt_iff₀ (sq_pos_of_pos hd)).mp (lt_of_le_of_lt (le_max_right _ _) hx)
  have hsmall : ‖w‖<delta := by
    by_contra h
    have hsq : delta^2≤‖w‖^2 := by nlinarith [norm_nonneg w,le_of_not_gt h]
    have hprod := mul_le_mul_of_nonneg_right hsq (norm_nonneg x)
    nlinarith
  have hpoint : 1/w^2=x := by rw [hw];simp
  rw [← hpoint,hform w hsmall hw0]
  have h := hbound w hsmall
  rw [hnorm] at h
  simpa only [hpoint,mul_one_div] using h

/-- A uniform inverse-norm tail bound supplies a genuine zero limit at infinity. -/
theorem tendsto_zero_of_tail (F : ℂ → ℂ) (C R : ℝ) (hC : 0≤C)
    (hbound : ∀ x : ℂ,R<‖x‖ → ‖F x‖≤C/‖x‖) :
    Tendsto F (cocompact ℂ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  have he : ∀ᶠ x : ℂ in cocompact ℂ,max R (C/eps)<‖x‖ :=
    (tendsto_norm_cocompact_atTop : Tendsto (fun x : ℂ => ‖x‖) (cocompact ℂ) atTop).eventually_gt_atTop _
  filter_upwards [he] with x hx
  have hxR : R<‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
  have hxe : C/eps<‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx
  have hxn : 0<‖x‖ := lt_of_le_of_lt (div_nonneg hC heps.le) hxe
  have hdiv : C/‖x‖<eps := (div_lt_iff₀ hxn).mpr (by
    simpa only [mul_comm] using (div_lt_iff₀ heps).mp hxe)
  simpa only [dist_zero_right] using lt_of_le_of_lt (hbound x hxR) hdiv

/-- Entirety plus the uniform square-coordinate law kills the scalar by Liouville. -/
theorem entire_zero (F H : ℂ → ℂ) (hF : Differentiable ℂ F)
    (C delta : ℝ) (hC : 0<C) (hd : 0<delta)
    (hbound : ∀ w : ℂ,‖w‖<delta → ‖H w‖≤C*‖w‖^2)
    (hform : ∀ w : ℂ,‖w‖<delta → w≠0 → F (1/w^2)=H w) : ∀ x : ℂ,F x=0 := by
  obtain ⟨R,_hR,htail⟩ := inverse_square_tail F H C delta hC hd hbound hform
  intro x
  exact hF.apply_eq_of_tendsto_cocompact x (tendsto_zero_of_tail F C R hC.le htail)

/-- The nonentire model F=1/x,H=w² tests nonzero inverse-norm decay without a false entire premise. -/
theorem inverse_square_model : (1 : ℂ)/(1 : ℂ)=1 ∧
    ∃ R : ℝ,0<R ∧ ∀ x : ℂ,R<‖x‖ → ‖(1 : ℂ)/x‖≤1/‖x‖ := by
  refine ⟨by norm_num,?_⟩
  apply inverse_square_tail (fun x : ℂ => 1/x) (fun w : ℂ => w^2) 1 1
    (by norm_num) (by norm_num)
  · intro w _
    simp [norm_pow]
  · intro w _ _
    simp
end Bolza.H0InfinityDecayScalarDevelopment

run_cmd do
  for n in [``Bolza.H0InfinityDecayScalarDevelopment.inverse_square_tail,
      ``Bolza.H0InfinityDecayScalarDevelopment.tendsto_zero_of_tail,
      ``Bolza.H0InfinityDecayScalarDevelopment.entire_zero,
      ``Bolza.H0InfinityDecayScalarDevelopment.inverse_square_model] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
#print Bolza.H0InfinityDecayScalarDevelopment.inverse_square_tail
#print axioms Bolza.H0InfinityDecayScalarDevelopment.inverse_square_tail
#print Bolza.H0InfinityDecayScalarDevelopment.tendsto_zero_of_tail
#print axioms Bolza.H0InfinityDecayScalarDevelopment.tendsto_zero_of_tail
#print Bolza.H0InfinityDecayScalarDevelopment.entire_zero
#print axioms Bolza.H0InfinityDecayScalarDevelopment.entire_zero
#print Bolza.H0InfinityDecayScalarDevelopment.inverse_square_model
#print axioms Bolza.H0InfinityDecayScalarDevelopment.inverse_square_model
#print Complex.cpow_nat_inv_pow
#print axioms Complex.cpow_nat_inv_pow
#print Differentiable.apply_eq_of_tendsto_cocompact
#print axioms Differentiable.apply_eq_of_tendsto_cocompact
#print tendsto_norm_cocompact_atTop
#print axioms tendsto_norm_cocompact_atTop
