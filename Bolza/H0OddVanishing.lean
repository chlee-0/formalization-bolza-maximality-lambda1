/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0PhysicalInfinity
public import Bolza.H0InfinityDecayScalar
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0OddVanishing
open Complex Set Filter GluedCurve CurveAtlas
open H0QuadraticSectionsPrepared H0FiniteBranchRatios H0RatioCompatibility H0GraphRatios
open H0AffineRatioGluing H0ActualAffineDescent H0PhysicalInfinity
open scoped Topology

/-- Actual physical infinity data control every sufficiently large complex base value. -/
theorem actual_entire_tail (Q : QuadraticSection) :
    ∃ F : ℂ → ℂ,Differentiable ℂ F ∧
      (∀ p : Affine,F (projection p)=affineRatio Q p) ∧
      ∃ C R : ℝ,0<C ∧ 0<R ∧ ∀ x : ℂ,R<‖x‖ → ‖F x‖≤C/‖x‖ := by
  obtain ⟨F,⟨hF,hdesc,hform⟩,_⟩ := unique_entire_infinity Q
  obtain ⟨C,delta,hC,hd,hbound⟩ := infinity_uniform_bound Q
  have hformH : ∀ w : ℂ,‖w‖<delta → w≠0 → F (1/w^2)=infinityRatio Q w := by
    intro w hw hn
    rw [infinity_ratio_formula]
    exact hform w (hbound w hw).1 hn
  obtain ⟨R,hR,htail⟩ := H0InfinityDecayScalarDevelopment.inverse_square_tail F (infinityRatio Q)
    C delta hC hd (by intro w hw;exact (hbound w hw).2) hformH
  exact ⟨F,hF,hdesc,C,R,hC,hR,htail⟩

/-- The entire base limit is actually zero; no desired scalar correctness premise is supplied. -/
theorem actual_entire_zero (Q : QuadraticSection) :
    ∃ F : ℂ → ℂ,Differentiable ℂ F ∧
      (∀ p : Affine,F (projection p)=affineRatio Q p) ∧ ∀ x : ℂ,F x=0 := by
  obtain ⟨F,hF,hdesc,C,R,hC,_hR,htail⟩ := actual_entire_tail Q
  have hlimit := H0InfinityDecayScalarDevelopment.tendsto_zero_of_tail F C R hC.le htail
  exact ⟨F,hF,hdesc,fun x => hF.apply_eq_of_tendsto_cocompact x hlimit⟩

theorem affine_ratio_zero (Q : QuadraticSection) (p : Affine) : affineRatio Q p=0 := by
  obtain ⟨F,_hF,hdesc,hzero⟩ := actual_entire_zero Q
  exact (hdesc p).symm.trans (hzero (projection p))

/-- Away from physical y=0,the actual ratio formula recovers the odd coefficient. -/
theorem first_odd_of_y_nonzero (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) (hy : QuadraticDifferential.Y k w≠0) :
    oddCoefficient Q false k w=0 := by
  have hratio : localRatio Q k w=0 :=
    (affine_ratio_parameter Q k w hw).symm.trans
      (affine_ratio_zero Q ⟨parameter k w,parameter_on_curve k w hw⟩)
  rw [local_ratio_formula Q k w hw hy] at hratio
  exact (div_eq_zero_iff.mp hratio).resolve_right (mul_ne_zero (beta_nonzero k w hw) hy)

/-- Genuine finite branch centers are fixed odd parameters; graph points have nonzero y. -/
theorem first_odd_zero (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) : oddCoefficient Q false k w=0 := by
  cases k with
  | zero =>
    by_cases hn : w=0
    · subst w
      exact H0BranchScalarDevelopment.odd_zero BranchChart.zero_in_domain
        (oddCoefficient Q false .zero) (odd_zero_chart Q false)
    · exact first_odd_of_y_nonzero Q .zero w hw (y_nonzero_of_coordinate_nonzero .zero w hn)
  | root r hr =>
    by_cases hn : w=0
    · subst w
      exact H0BranchScalarDevelopment.odd_zero (FiniteBranch.zero_in_domain r hr)
        (oddCoefficient Q false (.root r hr)) (odd_root_chart Q false r hr)
    · exact first_odd_of_y_nonzero Q (.root r hr) w hw (y_nonzero_of_coordinate_nonzero _ w hn)
  | graph p hp => exact first_odd_of_y_nonzero Q (.graph p hp) w hw (graph_y_nonzero p hp w)

/-- The actual added infinity point is a fixed zero parameter for the odd section. -/
theorem second_origin_odd_zero (Q : QuadraticSection) : oddCoefficient Q true .zero 0=0 :=
  H0BranchScalarDevelopment.odd_zero BranchChart.zero_in_domain
    (oddCoefficient Q true .zero) (odd_zero_chart Q true)

/-- Every genuine chart point is either in the actual first copy or is the added infinity point. -/
theorem all_odd_zero (Q : QuadraticSection) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) : oddCoefficient Q i k w=0 := by
  have ht : w∈(chart i k).target := by rwa [chart_target]
  rcases point_cases ((chart i k).symm w) with hfirst | hinf
  · obtain ⟨p,hp⟩ := hfirst
    obtain ⟨l,hl⟩ := affine_cover p
    have hs : (chart i k).symm w∈(chart false l).source := by
      rw [← hp,chart_source]
      exact ⟨p,hl,rfl⟩
    have hov : w∈((chart i k).symm.trans (chart false l)).source := ⟨ht,hs⟩
    have hz := (transition_parameters i false k l w hov).2
    have hc := (oddPart Q).covariance i false k l w hov
    change oddCoefficient Q false l (FrameChange.transition i false k l w)*
      deriv (FrameChange.transition i false k l) w^2=oddCoefficient Q i k w at hc
    rw [first_odd_zero Q l _ hz,zero_mul] at hc
    exact hc.symm
  · have h0 : (0 : ℂ)∈(chart true .zero).target := by
      rw [chart_target]
      exact BranchChart.zero_in_domain
    have he : (chart true .zero).symm 0=infinity := by
      rw [chart_inverse true .zero 0 BranchChart.zero_in_domain]
      simp [infinity,parameter,BranchChart.parametrization]
    have hs : (chart i k).symm w∈(chart true .zero).source := by
      rw [hinf,← he]
      exact (chart true .zero).map_target h0
    have hov : w∈((chart i k).symm.trans (chart true .zero)).source := ⟨ht,hs⟩
    have hT : FrameChange.transition i true k .zero w=0 := by
      change chart true .zero ((chart i k).symm w)=0
      rw [hinf,← he]
      exact (chart true .zero).right_inv h0
    have hc := (oddPart Q).covariance i true k .zero w hov
    change oddCoefficient Q true .zero (FrameChange.transition i true k .zero w)*
      deriv (FrameChange.transition i true k .zero) w^2=oddCoefficient Q i k w at hc
    rw [hT,second_origin_odd_zero Q,zero_mul] at hc
    exact hc.symm

/-- All actual on-target odd section data vanish. -/
theorem odd_coefficients_zero (Q : QuadraticSection) :
    (oddPart Q).coefficients=(fun _ _ _ => (0 : ℂ)) := by
  funext i k w
  have h := all_odd_zero Q i k w.val w.property
  simpa only [oddCoefficient,eval,extend,dif_pos w.property] using h

/-- Hyperelliptic invariance is derived for arbitrary primitive sections, not assumed. -/
theorem actual_invariant (Q : QuadraticSection) : pullback Q=Q := by
  apply section_ext
  funext i k w
  have hz := all_odd_zero Q i k w.val w.property
  change eval (oddPart Q) i k w.val=0 at hz
  rw [oddPart,combine_eval] at hz
  have he : eval (pullback Q) i k w.val=eval Q i k w.val := by
    linear_combination (-2 : ℂ)*hz
  simpa only [eval,extend,dif_pos w.property] using he

theorem even_part_eq (Q : QuadraticSection) : evenPart Q=Q := by
  apply section_ext
  funext i k w
  have hz : eval (oddPart Q) i k w.val=0 := all_odd_zero Q i k w.val w.property
  have he := decompose_eval Q i k w.val
  rw [hz,add_zero] at he
  simpa only [eval,extend,dif_pos w.property] using he

/-- The actual standard sections are nonzero; the conclusion kills only their odd parts. -/
theorem invariant_source_model :
    eval (standard 0) false .zero 0=-4 ∧ eval (standard 2) true .zero 0=4 ∧
    pullback (standard 0)=standard 0 ∧ evenPart (standard 2)=standard 2 := by
  exact ⟨genuine_branch_model.1,genuine_branch_model.2.1,
    actual_invariant (standard 0),even_part_eq (standard 2)⟩
end Bolza.H0OddVanishing

run_cmd do
  for n in [
      ``Bolza.H0OddVanishing.actual_entire_tail,
      ``Bolza.H0OddVanishing.actual_entire_zero,
      ``Bolza.H0OddVanishing.affine_ratio_zero,
      ``Bolza.H0OddVanishing.first_odd_of_y_nonzero,
      ``Bolza.H0OddVanishing.first_odd_zero,
      ``Bolza.H0OddVanishing.second_origin_odd_zero,
      ``Bolza.H0OddVanishing.all_odd_zero,
      ``Bolza.H0OddVanishing.odd_coefficients_zero,
      ``Bolza.H0OddVanishing.actual_invariant,
      ``Bolza.H0OddVanishing.even_part_eq,
      ``Bolza.H0OddVanishing.invariant_source_model,
      ``Bolza.H0InfinityDecayScalarDevelopment.inverse_square_tail,
      ``Bolza.H0InfinityDecayScalarDevelopment.tendsto_zero_of_tail,
      ``Bolza.H0InfinityDecayScalarDevelopment.entire_zero,
      ``Bolza.H0InfinityDecayScalarDevelopment.inverse_square_model,
      ``Bolza.H0PhysicalInfinity.unique_entire_infinity,
      ``Bolza.H0PhysicalInfinity.infinity_uniform_bound,
      ``Bolza.H0PhysicalInfinity.infinity_ratio_formula,
      ``Bolza.H0AffineRatioGluing.affine_ratio_parameter,
      ``Bolza.H0AffineRatioGluing.y_nonzero_of_coordinate_nonzero,
      ``Bolza.H0RatioCompatibility.local_ratio_formula,
      ``Bolza.H0RatioCompatibility.beta_nonzero,
      ``Bolza.H0GraphRatios.graph_y_nonzero,
      ``Bolza.H0ActualAffineDescent.unique_entire,
      ``Bolza.CurveAtlas.affine_cover,
      ``Bolza.CurveAtlas.chart_source,
      ``Bolza.CurveAtlas.chart_target,
      ``Bolza.CurveAtlas.chart_inverse,
      ``Bolza.FrameChange.overlap,
      ``Bolza.GlobalReciprocal.square_restriction,
      ``Bolza.GluedCurve.inclusion_injective,
      ``Bolza.BranchChart.unitRoot_nonzero,
      ``Bolza.FiniteBranch.unitRoot_nonzero,
      ``Bolza.BranchChart.zero_in_domain,
      ``Bolza.FiniteBranch.zero_in_domain,
      ``Bolza.H0QuadraticSectionsPrepared.transition_differentiable,
      ``Bolza.H0QuadraticSectionsPrepared.transition_parameters,
      ``Bolza.H0QuadraticSectionsPrepared.deck_point,
      ``Bolza.H0QuadraticSectionsPrepared.deck_parameters,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.GluedCurve.point_cases,
      ``Bolza.H0QuadraticSectionsPrepared.section_ext,
      ``Bolza.H0QuadraticSectionsPrepared.combine_eval,
      ``Bolza.H0QuadraticSectionsPrepared.decompose_eval,
      ``Bolza.H0QuadraticSectionsPrepared.odd_zero_chart,
      ``Bolza.H0QuadraticSectionsPrepared.odd_root_chart,
      ``Bolza.H0QuadraticSectionsPrepared.genuine_branch_model,
      ``Bolza.H0QuadraticSectionsPrepared.oddPart,
      ``Bolza.H0QuadraticSectionsPrepared.evenPart] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0OddVanishing.actual_entire_tail
#print axioms Bolza.H0OddVanishing.actual_entire_tail
#print Bolza.H0OddVanishing.actual_entire_zero
#print axioms Bolza.H0OddVanishing.actual_entire_zero
#print Bolza.H0OddVanishing.affine_ratio_zero
#print axioms Bolza.H0OddVanishing.affine_ratio_zero
#print Bolza.H0OddVanishing.first_odd_of_y_nonzero
#print axioms Bolza.H0OddVanishing.first_odd_of_y_nonzero
#print Bolza.H0OddVanishing.first_odd_zero
#print axioms Bolza.H0OddVanishing.first_odd_zero
#print Bolza.H0OddVanishing.second_origin_odd_zero
#print axioms Bolza.H0OddVanishing.second_origin_odd_zero
#print Bolza.H0OddVanishing.all_odd_zero
#print axioms Bolza.H0OddVanishing.all_odd_zero
#print Bolza.H0OddVanishing.odd_coefficients_zero
#print axioms Bolza.H0OddVanishing.odd_coefficients_zero
#print Bolza.H0OddVanishing.actual_invariant
#print axioms Bolza.H0OddVanishing.actual_invariant
#print Bolza.H0OddVanishing.even_part_eq
#print axioms Bolza.H0OddVanishing.even_part_eq
#print Bolza.H0OddVanishing.invariant_source_model
#print axioms Bolza.H0OddVanishing.invariant_source_model
#print Bolza.H0InfinityDecayScalarDevelopment.inverse_square_tail
#print axioms Bolza.H0InfinityDecayScalarDevelopment.inverse_square_tail
#print Bolza.H0InfinityDecayScalarDevelopment.tendsto_zero_of_tail
#print axioms Bolza.H0InfinityDecayScalarDevelopment.tendsto_zero_of_tail
#print Bolza.H0InfinityDecayScalarDevelopment.entire_zero
#print axioms Bolza.H0InfinityDecayScalarDevelopment.entire_zero
#print Bolza.H0InfinityDecayScalarDevelopment.inverse_square_model
#print axioms Bolza.H0InfinityDecayScalarDevelopment.inverse_square_model
#print Bolza.H0PhysicalInfinity.unique_entire_infinity
#print axioms Bolza.H0PhysicalInfinity.unique_entire_infinity
#print Bolza.H0PhysicalInfinity.infinity_uniform_bound
#print axioms Bolza.H0PhysicalInfinity.infinity_uniform_bound
#print Bolza.H0PhysicalInfinity.infinity_ratio_formula
#print axioms Bolza.H0PhysicalInfinity.infinity_ratio_formula
#print Bolza.H0AffineRatioGluing.affine_ratio_parameter
#print axioms Bolza.H0AffineRatioGluing.affine_ratio_parameter
#print Bolza.H0AffineRatioGluing.y_nonzero_of_coordinate_nonzero
#print axioms Bolza.H0AffineRatioGluing.y_nonzero_of_coordinate_nonzero
#print Bolza.H0RatioCompatibility.local_ratio_formula
#print axioms Bolza.H0RatioCompatibility.local_ratio_formula
#print Bolza.H0RatioCompatibility.beta_nonzero
#print axioms Bolza.H0RatioCompatibility.beta_nonzero
#print Bolza.H0GraphRatios.graph_y_nonzero
#print axioms Bolza.H0GraphRatios.graph_y_nonzero
#print Bolza.H0ActualAffineDescent.unique_entire
#print axioms Bolza.H0ActualAffineDescent.unique_entire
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
#print Bolza.BranchChart.unitRoot_nonzero
#print axioms Bolza.BranchChart.unitRoot_nonzero
#print Bolza.FiniteBranch.unitRoot_nonzero
#print axioms Bolza.FiniteBranch.unitRoot_nonzero
#print Bolza.BranchChart.zero_in_domain
#print axioms Bolza.BranchChart.zero_in_domain
#print Bolza.FiniteBranch.zero_in_domain
#print axioms Bolza.FiniteBranch.zero_in_domain
#print Bolza.H0QuadraticSectionsPrepared.transition_differentiable
#print axioms Bolza.H0QuadraticSectionsPrepared.transition_differentiable
#print Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print Bolza.H0QuadraticSectionsPrepared.deck_point
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_point
#print Bolza.H0QuadraticSectionsPrepared.deck_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_parameters
#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print Bolza.GluedCurve.point_cases
#print axioms Bolza.GluedCurve.point_cases
#print Bolza.H0QuadraticSectionsPrepared.section_ext
#print axioms Bolza.H0QuadraticSectionsPrepared.section_ext
#print Bolza.H0QuadraticSectionsPrepared.combine_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.combine_eval
#print Bolza.H0QuadraticSectionsPrepared.decompose_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.decompose_eval
#print Bolza.H0QuadraticSectionsPrepared.odd_zero_chart
#print axioms Bolza.H0QuadraticSectionsPrepared.odd_zero_chart
#print Bolza.H0QuadraticSectionsPrepared.odd_root_chart
#print axioms Bolza.H0QuadraticSectionsPrepared.odd_root_chart
#print Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
#print axioms Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
#print Bolza.H0QuadraticSectionsPrepared.oddPart
#print axioms Bolza.H0QuadraticSectionsPrepared.oddPart
#print Bolza.H0QuadraticSectionsPrepared.evenPart
#print axioms Bolza.H0QuadraticSectionsPrepared.evenPart
