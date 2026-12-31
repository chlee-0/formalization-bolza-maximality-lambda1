/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0EvenInfinity
public import Mathlib.Algebra.Polynomial.Eval.Degree
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0PrimitiveCompleteness
open Complex Set Filter GluedCurve CurveAtlas
open H0QuadraticSectionsPrepared H0RatioCompatibility H0AffineRatioGluing H0ActualAffineDescent
open H0PhysicalInfinity H0EvenAffineDescent H0EvenInfinity
open scoped Topology ContDiff

/-- Genuine covariance transfers equality from the target coefficient to the source. -/
theorem coefficient_eq_of_target (Q R : QuadraticSection) (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w∈((chart i k).symm.trans (chart j l)).source)
    (he : eval Q j l (FrameChange.transition i j k l w)=eval R j l (FrameChange.transition i j k l w)) :
    eval Q i k w=eval R i k w := by
  have hq : eval Q j l (FrameChange.transition i j k l w)*
      deriv (FrameChange.transition i j k l) w^2=eval Q i k w := Q.covariance i j k l w hw
  have hr : eval R j l (FrameChange.transition i j k l w)*
      deriv (FrameChange.transition i j k l) w^2=eval R i k w := R.covariance i j k l w hw
  rw [he] at hq
  exact hq.symm.trans hr

/-- Physical gluing converts equality on the first copy to the punctured infinity chart. -/
theorem infinity_punctured_eq (Q R : QuadraticSection)
    (hfirst : ∀ (k : Kind) (w : ℂ),w∈parameters k → eval Q false k w=eval R false k w)
    (w : ℂ) (hw : w∈parameters .zero) (hn : w≠0) :
    eval Q true .zero w=eval R true .zero w := by
  let p := physicalPoint w hw hn
  let k := chosenKind p
  have hk : inclusion false p∈(chart false k).source := chosen_source p
  have hov := physical_overlap k w hw hn hk
  have ht := (transition_parameters true false .zero k w hov).2
  exact coefficient_eq_of_target Q R true false .zero k w hov (hfirst k _ ht)

/-- The actual open punctured neighborhood and continuity recover the infinity center. -/
theorem infinity_center_eq (Q R : QuadraticSection)
    (hfirst : ∀ (k : Kind) (w : ℂ),w∈parameters k → eval Q false k w=eval R false k w) :
    eval Q true .zero 0=eval R true .zero 0 := by
  exact H0PuncturedGluing.eq_on_open (eval Q true .zero) (eval R true .zero)
    (parameters .zero) (parameters .zero).isOpen BranchChart.zero_in_domain
    (infinity_coefficient_continuous Q) (infinity_coefficient_continuous R)
    (infinity_punctured_eq Q R hfirst)

/-- Actual point coverage and covariance recover equality in every genuine chart. -/
theorem all_coefficients_eq (Q R : QuadraticSection)
    (hfirst : ∀ (k : Kind) (w : ℂ),w∈parameters k → eval Q false k w=eval R false k w)
    (i : Bool) (k : Kind) (w : ℂ) (hw : w∈parameters k) :
    eval Q i k w=eval R i k w := by
  have ht : w∈(chart i k).target := by rwa [chart_target]
  rcases point_cases ((chart i k).symm w) with hfirstPoint | hinf
  · obtain ⟨p,hp⟩ := hfirstPoint
    obtain ⟨l,hl⟩ := affine_cover p
    have hs : (chart i k).symm w∈(chart false l).source := by
      rw [← hp,chart_source]
      exact ⟨p,hl,rfl⟩
    have hov : w∈((chart i k).symm.trans (chart false l)).source := ⟨ht,hs⟩
    have hz := (transition_parameters i false k l w hov).2
    exact coefficient_eq_of_target Q R i false k l w hov (hfirst l _ hz)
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
    apply coefficient_eq_of_target Q R i true k .zero w hov
    rw [hT]
    exact infinity_center_eq Q R hfirst

/-- Equality on all actual first-copy targets determines the entire primitive section. -/
theorem first_copy_ext (Q R : QuadraticSection)
    (hfirst : ∀ (k : Kind) (w : ℂ),w∈parameters k → eval Q false k w=eval R false k w) : Q=R := by
  apply section_ext
  funext i k w
  have h := all_coefficients_eq Q R hfirst i k w.val w.property
  simpa only [eval,extend,dif_pos w.property] using h

/-- The actual three standard fields are combined as primitive sections, not arbitrary total maps. -/
def tripleSection (c : Fin 3 → ℂ) : QuadraticSection :=
  combine (c 0) (standard 0) 1 (combine (c 1) (standard 1) (c 2) (standard 2))

theorem triple_eval (c : Fin 3 → ℂ) (i : Bool) (k : Kind) (w : ℂ) :
    eval (tripleSection c) i k w=c 0*eval (standard 0) i k w+
      c 1*eval (standard 1) i k w+c 2*eval (standard 2) i k w := by
  simp only [tripleSection,combine_eval]
  ring

theorem triple_first_formula (c : Fin 3 → ℂ) (k : Kind) (w : ℂ) (hw : w∈parameters k) :
    eval (tripleSection c) false k w=
      (c 0+c 1*QuadraticDifferential.X k w+c 2*QuadraticDifferential.X k w^2)*
        QuadraticDifferential.coefficient 0 false k w := by
  have hs (n : Fin 3) : eval (standard n) false k w=
      QuadraticDifferential.X k w^n.val*QuadraticDifferential.coefficient 0 false k w :=
    (div_eq_iff (beta_nonzero k w hw)).mp (standard_local_even n k w hw)
  rw [triple_eval,hs 0,hs 1,hs 2]
  norm_num <;> ring

/-- The primary finite-sum evaluation API gives the exact three coefficients, including zero P. -/
theorem polynomial_three (p : Polynomial ℂ) (hp : p.natDegree≤2) (x : ℂ) :
    p.eval x=p.coeff 0+p.coeff 1*x+p.coeff 2*x^2 := by
  have h := Polynomial.eval_eq_sum_range' (p := p) (n := 3)
    (lt_of_le_of_lt hp (by decide : (2 : ℕ)<3)) x
  simpa [Finset.sum_range_succ] using h

/-- The polynomial quotient and genuine first-copy extension prove the full primitive span. -/
theorem exists_triple (Q : QuadraticSection) : ∃ c : Fin 3 → ℂ,Q=tripleSection c := by
  obtain ⟨p,hp,hform⟩ := first_copy_polynomial Q
  refine ⟨fun n => p.coeff n.val,?_⟩
  apply first_copy_ext
  intro k w hw
  rw [hform k w hw,triple_first_formula _ k w hw,polynomial_three p hp]
  rfl

theorem triple_affine_formula (c : Fin 3 → ℂ) (p : Affine) :
    affineEvenRatio (tripleSection c) p=c 0+c 1*projection p+c 2*projection p^2 := by
  let k := chosenKind p
  let w := chart false k (inclusion false p)
  have hs : inclusion false p∈(chart false k).source := chosen_source p
  have hw : w∈parameters k := by
    have ht := (chart false k).map_source hs
    rwa [chart_target] at ht
  have he : (⟨parameter k w,parameter_on_curve k w hw⟩ : Affine)=p := by
    apply inclusion_injective false
    rw [← chart_inverse false k w hw]
    exact (chart false k).left_inv hs
  rw [← he,affine_even_parameter (tripleSection c) k w hw]
  dsimp only [localEvenRatio]
  rw [triple_first_formula c k w hw]
  apply (div_eq_iff (beta_nonzero k w hw)).2
  rfl

/-- Exact projection surjectivity compares the two quadratic coefficient triples at 0,1,-1. -/
theorem triple_injective : Function.Injective tripleSection := by
  intro c d h
  have hexpr (x : ℂ) : c 0+c 1*x+c 2*x^2=d 0+d 1*x+d 2*x^2 := by
    obtain ⟨p,hp⟩ := projection_surjective x
    have he := congrArg (fun Q => affineEvenRatio Q p) h
    rw [triple_affine_formula,triple_affine_formula,hp] at he
    exact he
  have h0 := hexpr 0
  have h1 := hexpr 1
  have hm := hexpr (-1)
  have hc0 : c 0=d 0 := by simpa using h0
  have hc1 : c 1=d 1 := by linear_combination (1/2 : ℂ)*h1-(1/2 : ℂ)*hm
  have hc2 : c 2=d 2 := by linear_combination (1/2 : ℂ)*h1+(1/2 : ℂ)*hm-h0
  funext n
  fin_cases n <;> assumption

/-- Every actual primitive quadratic section has unique coefficients in q0,q1,q2. -/
theorem exists_unique_triple (Q : QuadraticSection) : ∃! c : Fin 3 → ℂ,Q=tripleSection c := by
  obtain ⟨c,hc⟩ := exists_triple Q
  exact ⟨c,hc,fun d hd => triple_injective (hd.symm.trans hc)⟩

theorem triple_surjective : Function.Surjective tripleSection := by
  intro Q
  obtain ⟨c,hc⟩ := exists_triple Q
  exact ⟨c,hc.symm⟩

/-- A coordinate equivalence of primitive data; no bundled H0,linear-isometry or WP identification. -/
def coordinateEquiv : (Fin 3 → ℂ) ≃ QuadraticSection :=
  Equiv.ofBijective tripleSection ⟨triple_injective,triple_surjective⟩

theorem coordinateEquiv_apply (c : Fin 3 → ℂ) : coordinateEquiv c=tripleSection c := rfl

theorem coordinateEquiv_roundtrip (Q : QuadraticSection) :
    tripleSection (coordinateEquiv.symm Q)=Q := coordinateEquiv.apply_symm_apply Q

/-- Each coordinate vector is its actual standard section in all charts, including infinity. -/
theorem coordinate_vector (n : Fin 3) :
    tripleSection (fun j => if j=n then 1 else 0)=standard n := by
  apply first_copy_ext
  intro k w hw
  fin_cases n <;> simp [triple_eval]

/-- Nonzero finite/infinity section values and an arbitrary whole-section coordinate roundtrip. -/
theorem primitive_basis_model (Q : QuadraticSection) :
    eval (tripleSection (fun j => if j=0 then 1 else 0)) false .zero 0=-4 ∧
      eval (tripleSection (fun j => if j=2 then 1 else 0)) true .zero 0=4 ∧
      tripleSection (coordinateEquiv.symm Q)=Q := by
  rw [coordinate_vector 0,coordinate_vector 2]
  exact ⟨genuine_branch_model.1,genuine_branch_model.2.1,coordinateEquiv_roundtrip Q⟩
end Bolza.H0PrimitiveCompleteness

run_cmd do
  for n in [``Bolza.H0PrimitiveCompleteness.coefficient_eq_of_target,
      ``Bolza.H0PrimitiveCompleteness.infinity_punctured_eq,
      ``Bolza.H0PrimitiveCompleteness.infinity_center_eq,
      ``Bolza.H0PrimitiveCompleteness.all_coefficients_eq,
      ``Bolza.H0PrimitiveCompleteness.first_copy_ext,
      ``Bolza.H0PrimitiveCompleteness.tripleSection,
      ``Bolza.H0PrimitiveCompleteness.triple_eval,
      ``Bolza.H0PrimitiveCompleteness.triple_first_formula,
      ``Bolza.H0PrimitiveCompleteness.polynomial_three,
      ``Bolza.H0PrimitiveCompleteness.exists_triple,
      ``Bolza.H0PrimitiveCompleteness.triple_affine_formula,
      ``Bolza.H0PrimitiveCompleteness.triple_injective,
      ``Bolza.H0PrimitiveCompleteness.exists_unique_triple,
      ``Bolza.H0PrimitiveCompleteness.triple_surjective,
      ``Bolza.H0PrimitiveCompleteness.coordinateEquiv,
      ``Bolza.H0PrimitiveCompleteness.coordinateEquiv_apply,
      ``Bolza.H0PrimitiveCompleteness.coordinateEquiv_roundtrip,
      ``Bolza.H0PrimitiveCompleteness.coordinate_vector,
      ``Bolza.H0PrimitiveCompleteness.primitive_basis_model,
      ``Bolza.H0PuncturedGluing.center_eq,
      ``Bolza.H0PuncturedGluing.eq_on_open,
      ``Bolza.H0EvenInfinity.first_copy_polynomial,
      ``Bolza.H0EvenInfinity.unique_first_copy_polynomial,
      ``Bolza.H0EvenInfinity.infinity_coefficient_continuous,
      ``Bolza.H0EvenInfinity.quadratic_source_model,
      ``Bolza.H0PhysicalInfinity.physicalPoint,
      ``Bolza.H0PhysicalInfinity.physical_overlap,
      ``Bolza.H0EvenAffineDescent.standard_local_even,
      ``Bolza.H0EvenAffineDescent.localEvenRatio,
      ``Bolza.H0EvenAffineDescent.affineEvenRatio,
      ``Bolza.H0EvenAffineDescent.affine_even_parameter,
      ``Bolza.H0EvenAffineDescent.standard_entire_even,
      ``Bolza.H0RatioCompatibility.beta_nonzero,
      ``Bolza.H0AffineRatioGluing.chosenKind,
      ``Bolza.H0AffineRatioGluing.chosen_source,
      ``Bolza.H0ActualAffineDescent.projection,
      ``Bolza.H0ActualAffineDescent.projection_surjective,
      ``Bolza.CurveAtlas.affine_cover,
      ``Bolza.CurveAtlas.chart_source,
      ``Bolza.CurveAtlas.chart_target,
      ``Bolza.CurveAtlas.chart_inverse,
      ``Bolza.GluedCurve.point_cases,
      ``Bolza.GluedCurve.inclusion_injective,
      ``Bolza.BranchChart.zero_in_domain,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.H0QuadraticSectionsPrepared.eval,
      ``Bolza.H0QuadraticSectionsPrepared.extend,
      ``Bolza.H0QuadraticSectionsPrepared.section_ext,
      ``Bolza.H0QuadraticSectionsPrepared.combine,
      ``Bolza.H0QuadraticSectionsPrepared.combine_eval,
      ``Bolza.H0QuadraticSectionsPrepared.standard,
      ``Bolza.H0QuadraticSectionsPrepared.standard_eval,
      ``Bolza.H0QuadraticSectionsPrepared.genuine_branch_model,
      ``Bolza.H0QuadraticSectionsPrepared.transition_parameters,
      ``Bolza.FrameChange.overlap,
      ``Bolza.QuadraticDifferential.coefficient_analytic,
      ``Bolza.QuadraticDifferential.coefficient_transition,
      ``Bolza.QuadraticDifferential.coefficient_infinity] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0PrimitiveCompleteness.coefficient_eq_of_target
#print axioms Bolza.H0PrimitiveCompleteness.coefficient_eq_of_target
#print Bolza.H0PrimitiveCompleteness.infinity_punctured_eq
#print axioms Bolza.H0PrimitiveCompleteness.infinity_punctured_eq
#print Bolza.H0PrimitiveCompleteness.infinity_center_eq
#print axioms Bolza.H0PrimitiveCompleteness.infinity_center_eq
#print Bolza.H0PrimitiveCompleteness.all_coefficients_eq
#print axioms Bolza.H0PrimitiveCompleteness.all_coefficients_eq
#print Bolza.H0PrimitiveCompleteness.first_copy_ext
#print axioms Bolza.H0PrimitiveCompleteness.first_copy_ext
#print Bolza.H0PrimitiveCompleteness.tripleSection
#print axioms Bolza.H0PrimitiveCompleteness.tripleSection
#print Bolza.H0PrimitiveCompleteness.triple_eval
#print axioms Bolza.H0PrimitiveCompleteness.triple_eval
#print Bolza.H0PrimitiveCompleteness.triple_first_formula
#print axioms Bolza.H0PrimitiveCompleteness.triple_first_formula
#print Bolza.H0PrimitiveCompleteness.polynomial_three
#print axioms Bolza.H0PrimitiveCompleteness.polynomial_three
#print Bolza.H0PrimitiveCompleteness.exists_triple
#print axioms Bolza.H0PrimitiveCompleteness.exists_triple
#print Bolza.H0PrimitiveCompleteness.triple_affine_formula
#print axioms Bolza.H0PrimitiveCompleteness.triple_affine_formula
#print Bolza.H0PrimitiveCompleteness.triple_injective
#print axioms Bolza.H0PrimitiveCompleteness.triple_injective
#print Bolza.H0PrimitiveCompleteness.exists_unique_triple
#print axioms Bolza.H0PrimitiveCompleteness.exists_unique_triple
#print Bolza.H0PrimitiveCompleteness.triple_surjective
#print axioms Bolza.H0PrimitiveCompleteness.triple_surjective
#print Bolza.H0PrimitiveCompleteness.coordinateEquiv
#print axioms Bolza.H0PrimitiveCompleteness.coordinateEquiv
#print Bolza.H0PrimitiveCompleteness.coordinateEquiv_apply
#print axioms Bolza.H0PrimitiveCompleteness.coordinateEquiv_apply
#print Bolza.H0PrimitiveCompleteness.coordinateEquiv_roundtrip
#print axioms Bolza.H0PrimitiveCompleteness.coordinateEquiv_roundtrip
#print Bolza.H0PrimitiveCompleteness.coordinate_vector
#print axioms Bolza.H0PrimitiveCompleteness.coordinate_vector
#print Bolza.H0PrimitiveCompleteness.primitive_basis_model
#print axioms Bolza.H0PrimitiveCompleteness.primitive_basis_model
#print Bolza.H0PuncturedGluing.center_eq
#print axioms Bolza.H0PuncturedGluing.center_eq
#print Bolza.H0PuncturedGluing.eq_on_open
#print axioms Bolza.H0PuncturedGluing.eq_on_open
#print Bolza.H0EvenInfinity.first_copy_polynomial
#print axioms Bolza.H0EvenInfinity.first_copy_polynomial
#print Bolza.H0EvenInfinity.unique_first_copy_polynomial
#print axioms Bolza.H0EvenInfinity.unique_first_copy_polynomial
#print Bolza.H0EvenInfinity.infinity_coefficient_continuous
#print axioms Bolza.H0EvenInfinity.infinity_coefficient_continuous
#print Bolza.H0EvenInfinity.quadratic_source_model
#print axioms Bolza.H0EvenInfinity.quadratic_source_model
#print Bolza.H0PhysicalInfinity.physicalPoint
#print axioms Bolza.H0PhysicalInfinity.physicalPoint
#print Bolza.H0PhysicalInfinity.physical_overlap
#print axioms Bolza.H0PhysicalInfinity.physical_overlap
#print Bolza.H0EvenAffineDescent.standard_local_even
#print axioms Bolza.H0EvenAffineDescent.standard_local_even
#print Bolza.H0EvenAffineDescent.localEvenRatio
#print axioms Bolza.H0EvenAffineDescent.localEvenRatio
#print Bolza.H0EvenAffineDescent.affineEvenRatio
#print axioms Bolza.H0EvenAffineDescent.affineEvenRatio
#print Bolza.H0EvenAffineDescent.affine_even_parameter
#print axioms Bolza.H0EvenAffineDescent.affine_even_parameter
#print Bolza.H0EvenAffineDescent.standard_entire_even
#print axioms Bolza.H0EvenAffineDescent.standard_entire_even
#print Bolza.H0RatioCompatibility.beta_nonzero
#print axioms Bolza.H0RatioCompatibility.beta_nonzero
#print Bolza.H0AffineRatioGluing.chosenKind
#print axioms Bolza.H0AffineRatioGluing.chosenKind
#print Bolza.H0AffineRatioGluing.chosen_source
#print axioms Bolza.H0AffineRatioGluing.chosen_source
#print Bolza.H0ActualAffineDescent.projection
#print axioms Bolza.H0ActualAffineDescent.projection
#print Bolza.H0ActualAffineDescent.projection_surjective
#print axioms Bolza.H0ActualAffineDescent.projection_surjective
#print Bolza.CurveAtlas.affine_cover
#print axioms Bolza.CurveAtlas.affine_cover
#print Bolza.CurveAtlas.chart_source
#print axioms Bolza.CurveAtlas.chart_source
#print Bolza.CurveAtlas.chart_target
#print axioms Bolza.CurveAtlas.chart_target
#print Bolza.CurveAtlas.chart_inverse
#print axioms Bolza.CurveAtlas.chart_inverse
#print Bolza.GluedCurve.point_cases
#print axioms Bolza.GluedCurve.point_cases
#print Bolza.GluedCurve.inclusion_injective
#print axioms Bolza.GluedCurve.inclusion_injective
#print Bolza.BranchChart.zero_in_domain
#print axioms Bolza.BranchChart.zero_in_domain
#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print Bolza.H0QuadraticSectionsPrepared.eval
#print axioms Bolza.H0QuadraticSectionsPrepared.eval
#print Bolza.H0QuadraticSectionsPrepared.extend
#print axioms Bolza.H0QuadraticSectionsPrepared.extend
#print Bolza.H0QuadraticSectionsPrepared.section_ext
#print axioms Bolza.H0QuadraticSectionsPrepared.section_ext
#print Bolza.H0QuadraticSectionsPrepared.combine
#print axioms Bolza.H0QuadraticSectionsPrepared.combine
#print Bolza.H0QuadraticSectionsPrepared.combine_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.combine_eval
#print Bolza.H0QuadraticSectionsPrepared.standard
#print axioms Bolza.H0QuadraticSectionsPrepared.standard
#print Bolza.H0QuadraticSectionsPrepared.standard_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.standard_eval
#print Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
#print axioms Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
#print Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print Bolza.FrameChange.overlap
#print axioms Bolza.FrameChange.overlap
#print Bolza.QuadraticDifferential.coefficient_analytic
#print axioms Bolza.QuadraticDifferential.coefficient_analytic
#print Bolza.QuadraticDifferential.coefficient_transition
#print axioms Bolza.QuadraticDifferential.coefficient_transition
#print Bolza.QuadraticDifferential.coefficient_infinity
#print axioms Bolza.QuadraticDifferential.coefficient_infinity

#print Polynomial.eval_eq_sum_range'
#print axioms Polynomial.eval_eq_sum_range'
