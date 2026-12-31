/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Bolza.LocalMaximalityNegativeLoad
variable {α : Type*} [MeasurableSpace α]
theorem nonnegative (μ : Measure α) (phi delta n : α → ℝ)
    (hd : ∀ p,delta p≤1)
    (hn : n=ᵐ[μ] fun p => min (phi p) 0)
    (hi : Integrable (fun p => (1-Real.exp (2*phi p)*delta p)*n p) μ)
    (hI : 0≤∫ p,(1-Real.exp (2*phi p)*delta p)*n p ∂μ) :
    ∀ᵐ p ∂μ,0≤phi p := by
  have hsign (p : α) (hp : phi p<0) : 0<1-Real.exp (2*phi p)*delta p := by
    have he : Real.exp (2*phi p)<1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hd' : Real.exp (2*phi p)*delta p≤Real.exp (2*phi p) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hd p) (Real.exp_pos _).le
    linarith
  have hnonpos : (fun p => (1-Real.exp (2*phi p)*delta p)*n p)≤ᵐ[μ] 0 := by
    filter_upwards [hn] with p hp
    rw [hp]
    by_cases h : phi p<0
    · rw [min_eq_left h.le]
      exact mul_nonpos_of_nonneg_of_nonpos (hsign p h).le h.le
    · rw [min_eq_right (le_of_not_gt h),mul_zero]
      exact le_rfl
  have hz : (∫ p,(1-Real.exp (2*phi p)*delta p)*n p ∂μ)=0 :=
    le_antisymm (integral_nonpos_of_ae hnonpos) hI
  have hneg : 0≤ᵐ[μ] fun p => -((1-Real.exp (2*phi p)*delta p)*n p) :=
    hnonpos.mono fun p hp => neg_nonneg.mpr hp
  have hzero : (fun p => -((1-Real.exp (2*phi p)*delta p)*n p))=ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hneg hi.neg).mp (by rw [integral_neg,hz];simp)
  filter_upwards [hn,hzero] with p hp hz'
  by_contra h
  have hn' : n p=phi p := hp.trans (min_eq_left (lt_of_not_ge h).le)
  have hf : (1-Real.exp (2*phi p)*delta p)*n p<0 :=
    mul_neg_of_pos_of_neg (hsign p (lt_of_not_ge h)) (by rw [hn'];exact lt_of_not_ge h)
  change -((1-Real.exp (2*phi p)*delta p)*n p)=0 at hz'
  linarith
end Bolza.LocalMaximalityNegativeLoad
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityNegativeLoad.nonnegative
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
