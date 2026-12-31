/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0EvenAffineDescent
public import Bolza.H0InfinityGrowthScalar
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0EvenInfinity
open Complex Set Filter Asymptotics Bornology GluedCurve CurveAtlas
open H0QuadraticSectionsPrepared H0RatioCompatibility H0AffineRatioGluing H0ActualAffineDescent
open H0PhysicalInfinity H0EvenAffineDescent
open scoped Topology ContDiff

/-- The actual Q and q0 covariance equations identify the cross-copy even quotient. -/
theorem cross_even_quotient (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈((chart true .zero).symm.trans (chart false k)).source) (hn : w≠0) :
    localEvenRatio Q k (FrameChange.transition true false .zero k w)=
      eval Q true .zero w/QuadraticDifferential.coefficient 0 true .zero w := by
  obtain ⟨hzero,hk⟩ := transition_parameters true false .zero k w hw
  have hf : eval Q false k (FrameChange.transition true false .zero k w)*
      deriv (FrameChange.transition true false .zero k) w^2=eval Q true .zero w :=
    Q.covariance true false .zero k w hw
  have hb := QuadraticDifferential.coefficient_transition 0 true false .zero k w hw
  apply (div_eq_div_iff (beta_nonzero k _ hk) (infinity_beta_nonzero w hzero hn)).2
  calc
    _ = eval Q false k (FrameChange.transition true false .zero k w)*
        (QuadraticDifferential.coefficient 0 false k (FrameChange.transition true false .zero k w)*
          deriv (FrameChange.transition true false .zero k) w^2) := by rw [hb]
    _ = (eval Q false k (FrameChange.transition true false .zero k w)*
          deriv (FrameChange.transition true false .zero k) w^2)*
        QuadraticDifferential.coefficient 0 false k (FrameChange.transition true false .zero k w) := by ring
    _ = _ := by rw [hf]

theorem affine_even_physical (Q : QuadraticSection) (w : ℂ)
    (hw : w∈parameters .zero) (hn : w≠0) :
    affineEvenRatio Q (physicalPoint w hw hn)=
      eval Q true .zero w/QuadraticDifferential.coefficient 0 true .zero w := by
  let p := physicalPoint w hw hn
  let k := chosenKind p
  let z := FrameChange.transition true false .zero k w
  have hk : inclusion false p∈(chart false k).source := chosen_source p
  have hov := physical_overlap k w hw hn hk
  have hc : chart false k (inclusion false p)=z := by
    change chart false k (inclusion false (physicalPoint w hw hn))=
      chart false k ((chart true .zero).symm w)
    rw [physical_glued w hw hn]
  rw [affine_even_in_chart Q p k hk,hc]
  exact cross_even_quotient Q k w hov hn

def infinityEvenUnit (w : ℂ) : ℂ := 4/BranchChart.unitRoot (w^2)^2

theorem infinity_even_unit_nonzero (w : ℂ) : infinityEvenUnit w≠0 :=
  div_ne_zero (by norm_num) (pow_ne_zero 2 (BranchChart.unitRoot_nonzero _))

theorem infinity_even_unit_continuous : ContinuousAt infinityEvenUnit 0 := by
  have hu : ContDiffAt ℂ ω (fun z : ℂ => BranchChart.unitRoot (z^2)) 0 :=
    ContDiffAt.comp (g := BranchChart.unitRoot) (f := fun z : ℂ => z^2) 0
      (BranchChart.analytic_unitRoot _ BranchChart.zero_in_domain) (contDiffAt_id.pow 2)
  exact continuousAt_const.div (hu.continuousAt.pow 2)
    (pow_ne_zero 2 (BranchChart.unitRoot_nonzero _))

theorem infinity_coefficient_continuous (Q : QuadraticSection) :
    ContinuousAt (eval Q true .zero) 0 := by
  have h0 : (0 : ℂ)∈parameters .zero := BranchChart.zero_in_domain
  exact ((Q.holomorphic true .zero 0 h0).differentiableAt
    ((parameters .zero).isOpen.mem_nhds h0)).continuousAt

/-- The order-four denominator is actual q0 at infinity, with a nonzero continuous unit. -/
theorem infinity_even_factor (Q : QuadraticSection) (w : ℂ)
    (hw : w∈parameters .zero) (hn : w≠0) :
    affineEvenRatio Q (physicalPoint w hw hn)=eval Q true .zero w/(w^4*infinityEvenUnit w) := by
  rw [affine_even_physical Q w hw hn,QuadraticDifferential.coefficient_infinity 0 w hw]
  simp only [Fin.val_zero,mul_zero,Nat.sub_zero]
  dsimp only [infinityEvenUnit]
  field_simp [hn,BranchChart.unitRoot_nonzero]
  <;> ring

theorem unique_entire_even_infinity (Q : QuadraticSection) :
    ∃! F : ℂ → ℂ,Differentiable ℂ F ∧
      (∀ p : Affine,F (projection p)=affineEvenRatio Q p) ∧
      ∀ w∈parameters .zero,w≠0 →
        F ((w^2)⁻¹)=eval Q true .zero w/(w^4*infinityEvenUnit w) := by
  obtain ⟨F,⟨hF,hdesc⟩,hunique⟩ := unique_entire_even Q
  refine ⟨F,⟨hF,hdesc,?_⟩,?_⟩
  · intro w hw hn
    have h := (hdesc (physicalPoint w hw hn)).trans (infinity_even_factor Q w hw hn)
    rw [physical_projection w hw hn] at h
    simpa only [one_div] using h
  · intro G hG
    exact hunique G ⟨hG.1,hG.2.1⟩

/-- Actual infinity coefficients supply every scalar growth and polynomial-reduction input. -/
theorem even_growth_and_polynomial (Q : QuadraticSection) :
    ∃ (F : ℂ → ℂ) (p : Polynomial ℂ),Differentiable ℂ F ∧
      (∀ a : Affine,F (projection a)=affineEvenRatio Q a) ∧
      F =O[cobounded ℂ] (fun z => z^2) ∧ p.natDegree≤2 ∧ F=p.eval := by
  obtain ⟨F,⟨hF,hdesc,hform⟩,_⟩ := unique_entire_even_infinity Q
  have h0 : (0 : ℂ)∈parameters .zero := BranchChart.zero_in_domain
  obtain ⟨delta,hd,hball⟩ := Metric.mem_nhds_iff.mp ((parameters .zero).isOpen.mem_nhds h0)
  have hfactor : ∀ w : ℂ,w≠0 → ‖w‖<delta →
      F ((w^2)⁻¹)=eval Q true .zero w/(w^4*infinityEvenUnit w) := by
    intro w hn hw
    exact hform w (hball (by simpa only [Metric.mem_ball,dist_zero_right] using hw)) hn
  have hg := H0InfinityGrowthDevelopment.factorization_growth F (eval Q true .zero)
    infinityEvenUnit delta hd (infinity_coefficient_continuous Q)
    infinity_even_unit_continuous (infinity_even_unit_nonzero 0) hfactor
  obtain ⟨p,hp,hFeq⟩ := H0InfinityGrowthDevelopment.polynomial_classification F (eval Q true .zero)
    infinityEvenUnit delta hd hF (infinity_coefficient_continuous Q)
    infinity_even_unit_continuous (infinity_even_unit_nonzero 0) hfactor
  exact ⟨F,p,hF,hdesc,hg,hp,hFeq⟩

/-- Every first-copy coefficient of the primitive section has a quadratic-polynomial quotient. -/
theorem first_copy_polynomial (Q : QuadraticSection) :
    ∃ p : Polynomial ℂ,p.natDegree≤2 ∧
      ∀ (k : Kind) (w : ℂ),w∈parameters k →
        eval Q false k w=p.eval (QuadraticDifferential.X k w)*
          QuadraticDifferential.coefficient 0 false k w := by
  obtain ⟨F,p,_hF,hdesc,_hg,hp,hFeq⟩ := even_growth_and_polynomial Q
  refine ⟨p,hp,?_⟩
  intro k w hw
  have h := (hdesc ⟨parameter k w,parameter_on_curve k w hw⟩).trans (affine_even_parameter Q k w hw)
  change F (QuadraticDifferential.X k w)=localEvenRatio Q k w at h
  rw [hFeq] at h
  exact (div_eq_iff (beta_nonzero k w hw)).mp h.symm

theorem unique_first_copy_polynomial (Q : QuadraticSection) :
    ∃! p : Polynomial ℂ,p.natDegree≤2 ∧
      ∀ (k : Kind) (w : ℂ),w∈parameters k →
        eval Q false k w=p.eval (QuadraticDifferential.X k w)*
          QuadraticDifferential.coefficient 0 false k w := by
  obtain ⟨p,hp,hform⟩ := first_copy_polynomial Q
  refine ⟨p,⟨hp,hform⟩,?_⟩
  intro q hq
  apply Polynomial.funext
  intro x
  obtain ⟨a,ha⟩ := projection_surjective x
  let k := chosenKind a
  let w := chart false k (inclusion false a)
  have hs : inclusion false a∈(chart false k).source := chosen_source a
  have hw : w∈parameters k := by
    have ht := (chart false k).map_source hs
    rwa [chart_target] at ht
  have he : (⟨parameter k w,parameter_on_curve k w hw⟩ : Affine)=a := by
    apply inclusion_injective false
    rw [← chart_inverse false k w hw]
    exact (chart false k).left_inv hs
  have hx : QuadraticDifferential.X k w=x := by
    rw [← ha]
    exact congrArg projection he
  have h := (hq.2 k w hw).symm.trans (hform k w hw)
  have heval := mul_right_cancel₀ (beta_nonzero k w hw) h
  simpa only [hx] using heval

/-- The actual q2 infinity value is nonzero and the quadratic degree bound is attained. -/
theorem quadratic_source_model :
    eval (standard 2) true .zero 0=4 ∧
      (Polynomial.X^2 : Polynomial ℂ).natDegree=2 ∧
      ∃ p : Affine,projection p=2 ∧ affineEvenRatio (standard 2) p=4 := by
  obtain ⟨p,hp⟩ := projection_surjective 2
  refine ⟨genuine_branch_model.2.1,by simp,p,hp,?_⟩
  rw [standard_affine_even,hp]
  norm_num
end Bolza.H0EvenInfinity

run_cmd do
  for n in [``Bolza.H0EvenInfinity.cross_even_quotient,
      ``Bolza.H0EvenInfinity.affine_even_physical,
      ``Bolza.H0EvenInfinity.infinityEvenUnit,
      ``Bolza.H0EvenInfinity.infinity_even_unit_nonzero,
      ``Bolza.H0EvenInfinity.infinity_even_unit_continuous,
      ``Bolza.H0EvenInfinity.infinity_coefficient_continuous,
      ``Bolza.H0EvenInfinity.infinity_even_factor,
      ``Bolza.H0EvenInfinity.unique_entire_even_infinity,
      ``Bolza.H0EvenInfinity.even_growth_and_polynomial,
      ``Bolza.H0EvenInfinity.first_copy_polynomial,
      ``Bolza.H0EvenInfinity.unique_first_copy_polynomial,
      ``Bolza.H0EvenInfinity.quadratic_source_model,
      ``Bolza.H0InfinityGrowthDevelopment.square_coordinate_growth,
      ``Bolza.H0InfinityGrowthDevelopment.factorization_growth,
      ``Bolza.H0InfinityGrowthDevelopment.polynomial_classification,
      ``Bolza.H0InfinityGrowthDevelopment.quadratic_model,
      ``Bolza.H0PhysicalInfinity.physicalPoint,
      ``Bolza.H0PhysicalInfinity.physical_projection,
      ``Bolza.H0PhysicalInfinity.physical_glued,
      ``Bolza.H0PhysicalInfinity.physical_overlap,
      ``Bolza.H0PhysicalInfinity.infinity_beta_nonzero,
      ``Bolza.H0EvenAffineDescent.localEvenRatio,
      ``Bolza.H0EvenAffineDescent.affineEvenRatio,
      ``Bolza.H0EvenAffineDescent.affine_even_in_chart,
      ``Bolza.H0EvenAffineDescent.affine_even_parameter,
      ``Bolza.H0EvenAffineDescent.unique_entire_even,
      ``Bolza.H0EvenAffineDescent.standard_affine_even,
      ``Bolza.H0AffineRatioGluing.chosenKind,
      ``Bolza.H0AffineRatioGluing.chosen_source,
      ``Bolza.H0ActualAffineDescent.projection_surjective,
      ``Bolza.H0RatioCompatibility.beta_nonzero,
      ``Bolza.H0ActualAffineDescent.projection,
      ``Bolza.CurveAtlas.affine_cover,
      ``Bolza.CurveAtlas.chart_source,
      ``Bolza.CurveAtlas.chart_target,
      ``Bolza.CurveAtlas.chart_inverse,
      ``Bolza.FrameChange.overlap,
      ``Bolza.GlobalReciprocal.square_restriction,
      ``Bolza.GluedCurve.inclusion_injective,
      ``Bolza.BranchChart.zero_in_domain,
      ``Bolza.FiniteBranch.zero_in_domain,
      ``Bolza.H0QuadraticSectionsPrepared.transition_parameters,
      ``Bolza.H0QuadraticSectionsPrepared.deck_point,
      ``Bolza.H0QuadraticSectionsPrepared.deck_parameters,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.H0QuadraticSectionsPrepared.pullback_eval,
      ``Bolza.H0QuadraticSectionsPrepared.coefficient_deck,
      ``Bolza.H0QuadraticSectionsPrepared.standard,
      ``Bolza.H0QuadraticSectionsPrepared.standard_eval,
      ``Bolza.QuadraticDifferential.coefficient_analytic,
      ``Bolza.QuadraticDifferential.coefficient_transition,
      ``Bolza.H0QuadraticSectionsPrepared.section_ext,
      ``Bolza.QuadraticDifferential.coefficient_infinity] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0EvenInfinity.cross_even_quotient
#print axioms Bolza.H0EvenInfinity.cross_even_quotient
#print Bolza.H0EvenInfinity.affine_even_physical
#print axioms Bolza.H0EvenInfinity.affine_even_physical
#print Bolza.H0EvenInfinity.infinityEvenUnit
#print axioms Bolza.H0EvenInfinity.infinityEvenUnit
#print Bolza.H0EvenInfinity.infinity_even_unit_nonzero
#print axioms Bolza.H0EvenInfinity.infinity_even_unit_nonzero
#print Bolza.H0EvenInfinity.infinity_even_unit_continuous
#print axioms Bolza.H0EvenInfinity.infinity_even_unit_continuous
#print Bolza.H0EvenInfinity.infinity_coefficient_continuous
#print axioms Bolza.H0EvenInfinity.infinity_coefficient_continuous
#print Bolza.H0EvenInfinity.infinity_even_factor
#print axioms Bolza.H0EvenInfinity.infinity_even_factor
#print Bolza.H0EvenInfinity.unique_entire_even_infinity
#print axioms Bolza.H0EvenInfinity.unique_entire_even_infinity
#print Bolza.H0EvenInfinity.even_growth_and_polynomial
#print axioms Bolza.H0EvenInfinity.even_growth_and_polynomial
#print Bolza.H0EvenInfinity.first_copy_polynomial
#print axioms Bolza.H0EvenInfinity.first_copy_polynomial
#print Bolza.H0EvenInfinity.unique_first_copy_polynomial
#print axioms Bolza.H0EvenInfinity.unique_first_copy_polynomial
#print Bolza.H0EvenInfinity.quadratic_source_model
#print axioms Bolza.H0EvenInfinity.quadratic_source_model
#print Bolza.H0InfinityGrowthDevelopment.square_coordinate_growth
#print axioms Bolza.H0InfinityGrowthDevelopment.square_coordinate_growth
#print Bolza.H0InfinityGrowthDevelopment.factorization_growth
#print axioms Bolza.H0InfinityGrowthDevelopment.factorization_growth
#print Bolza.H0InfinityGrowthDevelopment.polynomial_classification
#print axioms Bolza.H0InfinityGrowthDevelopment.polynomial_classification
#print Bolza.H0InfinityGrowthDevelopment.quadratic_model
#print axioms Bolza.H0InfinityGrowthDevelopment.quadratic_model
#print Bolza.H0PhysicalInfinity.physicalPoint
#print axioms Bolza.H0PhysicalInfinity.physicalPoint
#print Bolza.H0PhysicalInfinity.physical_projection
#print axioms Bolza.H0PhysicalInfinity.physical_projection
#print Bolza.H0PhysicalInfinity.physical_glued
#print axioms Bolza.H0PhysicalInfinity.physical_glued
#print Bolza.H0PhysicalInfinity.physical_overlap
#print axioms Bolza.H0PhysicalInfinity.physical_overlap
#print Bolza.H0PhysicalInfinity.infinity_beta_nonzero
#print axioms Bolza.H0PhysicalInfinity.infinity_beta_nonzero
#print Bolza.H0EvenAffineDescent.localEvenRatio
#print axioms Bolza.H0EvenAffineDescent.localEvenRatio
#print Bolza.H0EvenAffineDescent.affineEvenRatio
#print axioms Bolza.H0EvenAffineDescent.affineEvenRatio
#print Bolza.H0EvenAffineDescent.affine_even_in_chart
#print axioms Bolza.H0EvenAffineDescent.affine_even_in_chart
#print Bolza.H0EvenAffineDescent.affine_even_parameter
#print axioms Bolza.H0EvenAffineDescent.affine_even_parameter
#print Bolza.H0EvenAffineDescent.unique_entire_even
#print axioms Bolza.H0EvenAffineDescent.unique_entire_even
#print Bolza.H0EvenAffineDescent.standard_affine_even
#print axioms Bolza.H0EvenAffineDescent.standard_affine_even
#print Bolza.H0AffineRatioGluing.chosenKind
#print axioms Bolza.H0AffineRatioGluing.chosenKind
#print Bolza.H0AffineRatioGluing.chosen_source
#print axioms Bolza.H0AffineRatioGluing.chosen_source
#print Bolza.H0ActualAffineDescent.projection_surjective
#print axioms Bolza.H0ActualAffineDescent.projection_surjective
#print Bolza.H0RatioCompatibility.beta_nonzero
#print axioms Bolza.H0RatioCompatibility.beta_nonzero
#print Bolza.H0ActualAffineDescent.projection
#print axioms Bolza.H0ActualAffineDescent.projection
#print Bolza.CurveAtlas.affine_cover
#print axioms Bolza.CurveAtlas.affine_cover
#print Bolza.CurveAtlas.chart_source
#print axioms Bolza.CurveAtlas.chart_source
#print Bolza.CurveAtlas.chart_target
#print axioms Bolza.CurveAtlas.chart_target
#print Bolza.CurveAtlas.chart_inverse
#print axioms Bolza.CurveAtlas.chart_inverse
#print Bolza.FrameChange.overlap
#print axioms Bolza.FrameChange.overlap
#print Bolza.GlobalReciprocal.square_restriction
#print axioms Bolza.GlobalReciprocal.square_restriction
#print Bolza.GluedCurve.inclusion_injective
#print axioms Bolza.GluedCurve.inclusion_injective
#print Bolza.BranchChart.zero_in_domain
#print axioms Bolza.BranchChart.zero_in_domain
#print Bolza.FiniteBranch.zero_in_domain
#print axioms Bolza.FiniteBranch.zero_in_domain
#print Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print Bolza.H0QuadraticSectionsPrepared.deck_point
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_point
#print Bolza.H0QuadraticSectionsPrepared.deck_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_parameters
#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print Bolza.H0QuadraticSectionsPrepared.pullback_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.pullback_eval
#print Bolza.H0QuadraticSectionsPrepared.coefficient_deck
#print axioms Bolza.H0QuadraticSectionsPrepared.coefficient_deck
#print Bolza.H0QuadraticSectionsPrepared.standard
#print axioms Bolza.H0QuadraticSectionsPrepared.standard
#print Bolza.H0QuadraticSectionsPrepared.standard_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.standard_eval
#print Bolza.QuadraticDifferential.coefficient_analytic
#print axioms Bolza.QuadraticDifferential.coefficient_analytic
#print Bolza.QuadraticDifferential.coefficient_transition
#print axioms Bolza.QuadraticDifferential.coefficient_transition
#print Bolza.H0QuadraticSectionsPrepared.section_ext
#print axioms Bolza.H0QuadraticSectionsPrepared.section_ext
#print Bolza.QuadraticDifferential.coefficient_infinity
#print axioms Bolza.QuadraticDifferential.coefficient_infinity
