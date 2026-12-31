/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.H0AffineDescentDevelopment
open Complex Filter Bornology
open scoped Topology

/-- A uniform square-chart identity gives base continuity without a continuous root choice. -/
theorem continuousAt_square_factor (F R : ℂ → ℂ) (r : ℂ) (delta : ℝ)
    (hd : 0<delta) (hR : ContinuousAt R 0)
    (hfactor : ∀ w : ℂ,‖w‖<delta → F (r+w^2)=R w) : ContinuousAt F r := by
  apply Metric.continuousAt_iff.mpr
  intro eps heps
  obtain ⟨eta,heta,hbound⟩ := Metric.continuousAt_iff.mp hR eps heps
  let d : ℝ := min delta eta
  have hdpos : 0<d := lt_min hd heta
  refine ⟨d^2,sq_pos_of_pos hdpos,?_⟩
  intro z hz
  let w : ℂ := (z-r)^(2⁻¹ : ℂ)
  have hw : w^2=z-r := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ)≠0)
  have hnorm : ‖w‖^2=‖z-r‖ := by rw [← norm_pow,hw]
  have hsmall : ‖w‖<d := by
    have hb : ‖z-r‖<d^2 := by simpa only [dist_eq_norm] using hz
    nlinarith [norm_nonneg w]
  have hpoint : r+w^2=z := by rw [hw]; ring
  have hFz : F z=R w := by
    rw [← hpoint]
    exact hfactor w (lt_of_lt_of_le hsmall (min_le_left _ _))
  have hFr : F r=R 0 := by simpa using hfactor 0 (by simpa using hd)
  rw [hFz,hFr]
  apply hbound
  simpa only [dist_zero_right] using lt_of_lt_of_le hsmall (min_le_right _ _)

/-- Local square charts at finitely many exceptional values complete ordinary differentiability. -/
theorem entire_of_square_charts (B : Finset ℂ) (F : ℂ → ℂ)
    (hregular : ∀ z : ℂ,z∉B → DifferentiableAt ℂ F z)
    (hbranch : ∀ r∈B,∃ (R : ℂ → ℂ) (delta : ℝ),0<delta ∧
      ContinuousAt R 0 ∧ ∀ w : ℂ,‖w‖<delta → F (r+w^2)=R w) :
    Differentiable ℂ F := by
  classical
  intro r
  by_cases hr : r∈B
  · obtain ⟨R,delta,hd,hR,hfactor⟩ := hbranch r hr
    have hc := continuousAt_square_factor F R r delta hd hR hfactor
    have he : ∀ᶠ z in 𝓝 r,z∉B.erase r :=
      (B.erase r).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have hp : ∀ᶠ z in 𝓝[≠] r,DifferentiableAt ℂ F z := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzr
      apply hregular z
      intro hzin
      exact hz (Finset.mem_erase.mpr ⟨by simpa using hzr,hzin⟩)
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hp hc).differentiableAt
  · exact hregular r hr

/-- Exact fibers and genuine local lifts construct the unique entire descended function. -/
theorem unique_entire_descent {X : Type*} (pi : X → ℂ) (hpi : Function.Surjective pi)
    (R : X → ℂ) (hfiber : ∀ x y : X,pi x=pi y → R x=R y) (B : Finset ℂ)
    (hregular : ∀ z : ℂ,z∉B → ∃ s : ℂ → X,
      (∀ᶠ u in 𝓝 z,pi (s u)=u) ∧ DifferentiableAt ℂ (fun u => R (s u)) z)
    (hbranch : ∀ r∈B,∃ (b : ℂ → X) (delta : ℝ),0<delta ∧
      ContinuousAt (fun w => R (b w)) 0 ∧
      ∀ w : ℂ,‖w‖<delta → pi (b w)=r+w^2) :
    ∃! F : ℂ → ℂ,Differentiable ℂ F ∧ ∀ x : X,F (pi x)=R x := by
  let F : ℂ → ℂ := fun z => R (Classical.choose (hpi z))
  have hdesc (x : X) : F (pi x)=R x :=
    hfiber _ x (Classical.choose_spec (hpi (pi x)))
  have hd : Differentiable ℂ F := by
    apply entire_of_square_charts B F
    · intro z hz
      obtain ⟨s,hs,hRs⟩ := hregular z hz
      have he : F =ᶠ[𝓝 z] (fun u => R (s u)) := by
        filter_upwards [hs] with u hu
        simpa only [hu] using hdesc (s u)
      exact hRs.congr_of_eventuallyEq he
    · intro r hr
      obtain ⟨b,delta,hd,hR,hchart⟩ := hbranch r hr
      refine ⟨(fun w => R (b w)),delta,hd,hR,?_⟩
      intro w hw
      rw [← hchart w hw]
      exact hdesc (b w)
  refine ⟨F,⟨hd,hdesc⟩,?_⟩
  intro G hG
  funext z
  obtain ⟨x,rfl⟩ := hpi z
  exact (hG.2 x).trans (hdesc x).symm

/-- The ramified square projection has a unique nonzero quadratic descent of w^4. -/
theorem square_model :
    ∃! F : ℂ → ℂ,Differentiable ℂ F ∧ (∀ w : ℂ,F (w^2)=w^4) ∧ F 1=1 := by
  have hpi : Function.Surjective (fun w : ℂ => w^2) := by
    intro z
    exact ⟨z^(2⁻¹ : ℂ),Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ)≠0)⟩
  have hfiber : ∀ x y : ℂ,x^2=y^2 → x^4=y^4 := by
    intro x y h
    calc
      x^4=(x^2)^2 := by ring
      _ = (y^2)^2 := by rw [h]
      _ = y^4 := by ring
  have hregular : ∀ z : ℂ,z∉({0} : Finset ℂ) → ∃ s : ℂ → ℂ,
      (∀ᶠ u in 𝓝 z,(s u)^2=u) ∧ DifferentiableAt ℂ (fun u => (s u)^4) z := by
    intro z _hz
    let s : ℂ → ℂ := fun u => u^(2⁻¹ : ℂ)
    have hs (u : ℂ) : (s u)^2=u := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ)≠0)
    refine ⟨s,Eventually.of_forall hs,?_⟩
    have he : (fun u => (s u)^4)=(fun u : ℂ => u^2) := by
      funext u
      calc
        (s u)^4=((s u)^2)^2 := by ring
        _ = u^2 := by rw [hs]
    rw [he]
    exact differentiableAt_pow (𝕜 := ℂ) (x := z) 2
  have hbranch : ∀ r∈({0} : Finset ℂ),∃ (b : ℂ → ℂ) (delta : ℝ),0<delta ∧
      ContinuousAt (fun w => (b w)^4) 0 ∧ ∀ w : ℂ,‖w‖<delta → (b w)^2=r+w^2 := by
    intro r hr
    have hr0 : r=0 := Finset.mem_singleton.mp hr
    subst r
    refine ⟨id,1,by norm_num,?_,?_⟩
    · exact (continuous_id.pow 4).continuousAt
    · intro w _hw
      simp
  obtain ⟨F,hF,hunique⟩ := unique_entire_descent (fun w : ℂ => w^2) hpi
    (fun w : ℂ => w^4) hfiber {0} hregular hbranch
  refine ⟨F,⟨hF.1,hF.2,?_⟩,?_⟩
  · simpa using hF.2 1
  · intro G hG
    exact hunique G ⟨hG.1,hG.2.1⟩
end Bolza.H0AffineDescentDevelopment

run_cmd do
  for n in [``Bolza.H0AffineDescentDevelopment.continuousAt_square_factor,
      ``Bolza.H0AffineDescentDevelopment.entire_of_square_charts,
      ``Bolza.H0AffineDescentDevelopment.unique_entire_descent,
      ``Bolza.H0AffineDescentDevelopment.square_model] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0AffineDescentDevelopment.continuousAt_square_factor
#print axioms Bolza.H0AffineDescentDevelopment.continuousAt_square_factor
#print Bolza.H0AffineDescentDevelopment.entire_of_square_charts
#print axioms Bolza.H0AffineDescentDevelopment.entire_of_square_charts
#print Bolza.H0AffineDescentDevelopment.unique_entire_descent
#print axioms Bolza.H0AffineDescentDevelopment.unique_entire_descent
#print Bolza.H0AffineDescentDevelopment.square_model
#print axioms Bolza.H0AffineDescentDevelopment.square_model
#print Complex.cpow_nat_inv_pow
#print axioms Complex.cpow_nat_inv_pow
#print Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
#print axioms Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
