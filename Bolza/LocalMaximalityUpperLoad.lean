/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityNegativeLoad
@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Bolza.LocalMaximalityUpperLoad
variable {α : Type*} [MeasurableSpace α]
theorem upper (μ : Measure α) (phi delta n : α → ℝ) (c d : ℝ)
    (hd : 0<d) (hcd : Real.exp (2*c)*d=1)
    (hdelta : ∀ᵐ p ∂μ,d≤delta p)
    (hn : n=ᵐ[μ] fun p => min (c-phi p) 0)
    (hi : Integrable (fun p => (1-Real.exp (2*phi p)*delta p)*n p) μ)
    (hI : (∫ p,(1-Real.exp (2*phi p)*delta p)*n p ∂μ)≤0) :
    ∀ᵐ p ∂μ,phi p≤c := by
  have hsign (p : α) (hD : d≤delta p) (hp : c<phi p) :
      1-Real.exp (2*phi p)*delta p<0 := by
    have he : Real.exp (2*c)<Real.exp (2*phi p) := Real.exp_lt_exp.mpr (by linarith)
    have hm := mul_lt_mul_of_pos_right he hd
    have hle := mul_le_mul_of_nonneg_left hD (Real.exp_pos (2*phi p)).le
    rw [hcd] at hm
    linarith
  have hnonneg : 0≤ᵐ[μ] fun p => (1-Real.exp (2*phi p)*delta p)*n p := by
    filter_upwards [hn,hdelta] with p hp hD
    rw [hp]
    by_cases h : c<phi p
    · rw [min_eq_left (by linarith : c-phi p≤0)]
      exact mul_nonneg_of_nonpos_of_nonpos (hsign p hD h).le (by linarith)
    · rw [min_eq_right (by linarith : 0≤c-phi p),mul_zero]
      exact le_rfl
  have hz : (∫ p,(1-Real.exp (2*phi p)*delta p)*n p ∂μ)=0 :=
    le_antisymm hI (integral_nonneg_of_ae hnonneg)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hz
  filter_upwards [hn,hdelta,hzero] with p hp hD hz'
  by_contra h
  have hc : c<phi p := lt_of_not_ge h
  have hn' : n p=c-phi p := hp.trans (min_eq_left (by linarith))
  have hf : 0<(1-Real.exp (2*phi p)*delta p)*n p :=
    mul_pos_of_neg_of_neg (hsign p hD hc) (by rw [hn'];linarith)
  change (1-Real.exp (2*phi p)*delta p)*n p=0 at hz'
  linarith
end Bolza.LocalMaximalityUpperLoad
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityUpperLoad.upper
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
