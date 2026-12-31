/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0BranchScalarDevelopment
open Complex Set Filter
open scoped Topology

/-- Oddness forces zero at the actual fixed parameter. -/
theorem odd_zero {U : Set ℂ} (h0 : (0 : ℂ)∈U) (f : ℂ → ℂ)
    (hodd : ∀ w∈U,f (-w)= -f w) : f 0=0 := by
  have h := hodd 0 h0
  simp only [neg_zero] at h
  linear_combination h / 2

/-- The finite-branch scalar ratio has a canonical analytic even extension. -/
theorem finite_branch_extension {U : Set ℂ} (h0 : (0 : ℂ)∈U)
    (hneg : ∀ w∈U,-w∈U) (f d : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hd : AnalyticOnNhd ℂ d U)
    (hodd : ∀ w∈U,f (-w)= -f w) (heven : ∀ w∈U,d (-w)=d w)
    (hnonzero : ∀ w∈U,d w≠0) :
    let G := fun w => dslope f 0 w/d w
    AnalyticOnNhd ℂ G U ∧
    (∀ w∈U,w≠0 → G w=f w/(w*d w)) ∧
    (∀ w∈U,G (-w)=G w) ∧ G 0=deriv f 0/d 0 := by
  let G := fun w => dslope f 0 w/d w
  have hz : f 0=0 := odd_zero h0 f hodd
  have hform (w : ℂ) (_hw : w∈U) (hw0 : w≠0) : G w=f w/(w*d w) := by
    change dslope f 0 w/d w=f w/(w*d w)
    rw [dslope_of_ne f hw0]
    simp only [slope,sub_zero,hz,smul_eq_mul,vsub_eq_sub,sub_zero]
    field_simp [hw0,hnonzero w _hw]
  refine ⟨(hf.dslope 0).div hd hnonzero,hform,?_,?_⟩
  · intro w hw
    change G (-w)=G w
    by_cases hw0 : w=0
    · subst w
      simp
    · rw [hform (-w) (hneg w hw) (neg_ne_zero.mpr hw0),hform w hw hw0,
        hodd w hw,heven w hw]
      simp
  · change G 0=deriv f 0/d 0
    simp [G]

/-- At infinity the scalar ratio is analytic, even, and has value and derivative zero. -/
theorem infinity_branch_extension {U : Set ℂ} (h0 : (0 : ℂ)∈U)
    (f d : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U) (hd : AnalyticOnNhd ℂ d U)
    (hodd : ∀ w∈U,f (-w)= -f w) (heven : ∀ w∈U,d (-w)=d w)
    (hnonzero : ∀ w∈U,d w≠0) :
    let H := fun w => w*f w/d w
    AnalyticOnNhd ℂ H U ∧ (∀ w∈U,H (-w)=H w) ∧ H 0=0 ∧ deriv H 0=0 := by
  let H := fun w => w*f w/d w
  have hz : f 0=0 := odd_zero h0 f hodd
  have ha : AnalyticOnNhd ℂ H U := (analyticOnNhd_id.mul hf).div hd hnonzero
  have hp := ((hasDerivAt_id (0 : ℂ)).fun_mul (hf 0 h0).differentiableAt.hasDerivAt).fun_div
    (hd 0 h0).differentiableAt.hasDerivAt (hnonzero 0 h0)
  have hderiv : HasDerivAt H 0 0 := by simpa [H,hz] using hp
  refine ⟨ha,?_,by simp [H],hderiv.deriv⟩
  intro w hw
  simp [H,hodd w hw,heven w hw]

/-- The two extensions are nonzero and have the exact different branch powers. -/
theorem branch_models :
    (∀ w : ℂ,dslope (fun z : ℂ => z) 0 w/(1 : ℂ)=1) ∧
    ((fun w : ℂ => w*w/(1 : ℂ)) 1=1) ∧
    deriv (fun w : ℂ => w*w/(1 : ℂ)) 0=0 := by
  refine ⟨?_,by norm_num,?_⟩
  · intro w
    by_cases hw : w=0
    · subst w
      simp
    · rw [dslope_of_ne _ hw]
      simp [slope,hw]
  · have h := infinity_branch_extension (U := Set.univ) (by trivial)
      (fun z : ℂ => z) (fun _ : ℂ => (1 : ℂ)) analyticOnNhd_id analyticOnNhd_const
      (by intros; rfl) (by intros; rfl) (by intros; norm_num)
    exact h.2.2.2
end Bolza.H0BranchScalarDevelopment

run_cmd do
  for n in [``Bolza.H0BranchScalarDevelopment.odd_zero,
      ``Bolza.H0BranchScalarDevelopment.finite_branch_extension,
      ``Bolza.H0BranchScalarDevelopment.infinity_branch_extension,
      ``Bolza.H0BranchScalarDevelopment.branch_models] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0BranchScalarDevelopment.odd_zero
#print axioms Bolza.H0BranchScalarDevelopment.odd_zero
#print Bolza.H0BranchScalarDevelopment.finite_branch_extension
#print axioms Bolza.H0BranchScalarDevelopment.finite_branch_extension
#print Bolza.H0BranchScalarDevelopment.infinity_branch_extension
#print axioms Bolza.H0BranchScalarDevelopment.infinity_branch_extension
#print Bolza.H0BranchScalarDevelopment.branch_models
#print axioms Bolza.H0BranchScalarDevelopment.branch_models
#print AnalyticOnNhd.dslope
#print axioms AnalyticOnNhd.dslope
#print dslope_same
#print axioms dslope_same
#print dslope_of_ne
#print axioms dslope_of_ne
