/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0GraphRatios
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0RatioCompatibility
open Complex Set Filter GluedCurve CurveAtlas H0QuadraticSectionsPrepared
open H0FiniteBranchRatios H0GraphRatios
open scoped Topology ContDiff

/-- The three already checked local formulas, on the first affine copy only. -/
def localRatio (Q : QuadraticSection) : Kind → ℂ → ℂ
  | .zero => zeroRatio Q
  | .root r hr => rootRatio Q r hr
  | .graph p hp => graphRatio Q p hp

/-- q0 has no zero on any genuine first-copy affine chart target. -/
theorem beta_nonzero (k : Kind) (w : ℂ) (hw : w∈parameters k) :
    QuadraticDifferential.coefficient 0 false k w≠0 := by
  cases k with
  | zero =>
    rw [QuadraticDifferential.coefficient_zero 0 w hw]
    simp only [Fin.val_zero,mul_zero,pow_zero,mul_one]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 (BranchChart.unitRoot_nonzero _))
  | root r hr =>
    rw [QuadraticDifferential.coefficient_root 0 r hr w hw]
    simp only [Fin.val_zero,pow_zero]
    exact div_ne_zero one_ne_zero (pow_ne_zero 2 (FiniteBranch.unitRoot_nonzero _ _))
  | graph p hp => exact graph_beta_nonzero p hp w hw

theorem local_ratio_analytic (Q : QuadraticSection) (k : Kind) :
    AnalyticOnNhd ℂ (localRatio Q k) (parameters k) := by
  cases k with
  | zero => exact (zero_finite_extension Q).1
  | root r hr => exact (root_finite_extension Q r hr).1
  | graph p hp => exact graph_ratio_analytic Q p hp

theorem local_ratio_deck (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    localRatio Q (deckKind k) (deckCoord k w)=localRatio Q k w := by
  cases k with
  | zero => exact (zero_finite_extension Q).2.2.1 w hw
  | root r hr => exact (root_finite_extension Q r hr).2.2.1 w hw
  | graph p hp => exact graph_ratio_deck Q p hp w hw

/-- A finite branch coordinate is forced nonzero wherever actual physical y is nonzero. -/
theorem local_ratio_formula (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) (hy : QuadraticDifferential.Y k w≠0) :
    localRatio Q k w=oddCoefficient Q false k w /
      (QuadraticDifferential.coefficient 0 false k w * QuadraticDifferential.Y k w) := by
  cases k with
  | zero =>
    have h0 : w≠0 := by
      intro h; subst w
      apply hy
      simp [QuadraticDifferential.Y,parameter,BranchChart.parametrization]
    exact (zero_finite_extension Q).2.1 w hw h0
  | root r hr =>
    have h0 : w≠0 := by
      intro h; subst w
      apply hy
      simp [QuadraticDifferential.Y,parameter,FiniteBranch.parametrization]
    exact (root_finite_extension Q r hr).2.1 w hw h0
  | graph p hp => exact graph_ratio_formula Q p hp w hw

/-- Actual same-copy affine parameter transport keeps y unchanged. -/
theorem y_transition (k l : Kind) (w : ℂ)
    (hw : w∈((chart false k).symm.trans (chart false l)).source) :
    QuadraticDifferential.Y l (FrameChange.transition false false k l w)=
      QuadraticDifferential.Y k w := by
  simpa [QuadraticDifferential.Y,AnalyticAtlas.move] using
    congrArg Prod.snd (QuadraticDifferential.transition_parameter false false k l w hw)

/-- The common derivative-square factor cancels by the two genuine covariance laws. -/
theorem odd_quotient_transition (Q : QuadraticSection) (k l : Kind) (w : ℂ)
    (hw : w∈((chart false k).symm.trans (chart false l)).source) :
    oddCoefficient Q false l (FrameChange.transition false false k l w) /
      QuadraticDifferential.coefficient 0 false l (FrameChange.transition false false k l w)=
    oddCoefficient Q false k w / QuadraticDifferential.coefficient 0 false k w := by
  obtain ⟨hk,hl⟩ := transition_parameters false false k l w hw
  have hf : oddCoefficient Q false l (FrameChange.transition false false k l w)*
      deriv (FrameChange.transition false false k l) w^2=oddCoefficient Q false k w :=
    (oddPart Q).covariance false false k l w hw
  have hb := QuadraticDifferential.coefficient_transition 0 false false k l w hw
  apply (div_eq_div_iff (beta_nonzero l _ hl) (beta_nonzero k w hk)).2
  calc
    _ = oddCoefficient Q false l (FrameChange.transition false false k l w) *
        (QuadraticDifferential.coefficient 0 false l (FrameChange.transition false false k l w)*
          deriv (FrameChange.transition false false k l) w^2) := by rw [hb]
    _ = (oddCoefficient Q false l (FrameChange.transition false false k l w)*
          deriv (FrameChange.transition false false k l) w^2)*
        QuadraticDifferential.coefficient 0 false l (FrameChange.transition false false k l w) := by ring
    _ = _ := by rw [hf]

/-- Exact compatibility on any actual first-copy overlap away from physical y=0. -/
theorem ratio_transition_of_y_nonzero (Q : QuadraticSection) (k l : Kind) (w : ℂ)
    (hw : w∈((chart false k).symm.trans (chart false l)).source)
    (hy : QuadraticDifferential.Y k w≠0) :
    localRatio Q l (FrameChange.transition false false k l w)=localRatio Q k w := by
  obtain ⟨hk,hl⟩ := transition_parameters false false k l w hw
  have hyl : QuadraticDifferential.Y l (FrameChange.transition false false k l w)≠0 := by
    rw [y_transition k l w hw]
    exact hy
  rw [local_ratio_formula Q l _ hl hyl,local_ratio_formula Q k w hk hy]
  simp only [← div_div]
  rw [odd_quotient_transition Q k l w hw,y_transition k l w hw]

/-- Graph overlaps require no separately supplied nonzero-y or compatibility premise. -/
theorem graph_overlap (Q : QuadraticSection) (p : Affine) (hp : p.val.2≠0)
    (l : Kind) (w : ℂ)
    (hw : w∈((chart false (.graph p hp)).symm.trans (chart false l)).source) :
    localRatio Q l (FrameChange.transition false false (.graph p hp) l w)=graphRatio Q p hp w :=
  ratio_transition_of_y_nonzero Q (.graph p hp) l w hw (graph_y_nonzero p hp w)

/-- A genuine finite-to-graph overlap at w=1/2,for arbitrary primitive Q. -/
theorem finite_graph_overlap_model (Q : QuadraticSection) :
    ∃ (p : Affine) (hp : p.val.2≠0),
      (1/2 : ℂ)∈((chart false .zero).symm.trans (chart false (.graph p hp))).source ∧
      QuadraticDifferential.coefficient 0 false .zero (1/2)*QuadraticDifferential.Y .zero (1/2)≠0 ∧
      graphRatio Q p hp (FrameChange.transition false false .zero (.graph p hp) (1/2))=
        zeroRatio Q (1/2) := by
  have hw : (1/2 : ℂ)∈parameters .zero := BranchChart.nonzero_model.1
  let p : Affine := ⟨parameter .zero (1/2),parameter_on_curve .zero (1/2) hw⟩
  have hp : p.val.2≠0 := by
    change I*(1/2)*BranchChart.unitRoot ((1/2)^2)≠0
    exact mul_ne_zero (mul_ne_zero I_ne_zero (by norm_num)) (BranchChart.unitRoot_nonzero _)
  have hg : p∈locus (.graph p hp) := (UnbranchedChart.center_mem _ _ p.property hp).2
  have hov : (1/2 : ℂ)∈((chart false .zero).symm.trans (chart false (.graph p hp))).source := by
    refine ⟨?_,?_⟩
    · change (1/2 : ℂ)∈(chart false .zero).target
      rw [chart_target]
      exact hw
    · change (chart false .zero).symm (1/2)∈(chart false (.graph p hp)).source
      rw [chart_inverse false .zero (1/2) hw,chart_source]
      exact ⟨p,hg,rfl⟩
  refine ⟨p,hp,hov,canonical_ratio_model.2.2.2.2,?_⟩
  exact ratio_transition_of_y_nonzero Q .zero (.graph p hp) (1/2) hov hp
end Bolza.H0RatioCompatibility

run_cmd do
  for n in [
      ``Bolza.H0RatioCompatibility.localRatio,
      ``Bolza.H0RatioCompatibility.beta_nonzero,
      ``Bolza.H0RatioCompatibility.local_ratio_analytic,
      ``Bolza.H0RatioCompatibility.local_ratio_deck,
      ``Bolza.H0RatioCompatibility.local_ratio_formula,
      ``Bolza.H0RatioCompatibility.y_transition,
      ``Bolza.H0RatioCompatibility.odd_quotient_transition,
      ``Bolza.H0RatioCompatibility.ratio_transition_of_y_nonzero,
      ``Bolza.H0RatioCompatibility.graph_overlap,
      ``Bolza.H0RatioCompatibility.finite_graph_overlap_model,
      ``Bolza.H0FiniteBranchRatios.oddCoefficient,
      ``Bolza.H0FiniteBranchRatios.zero_finite_extension,
      ``Bolza.H0FiniteBranchRatios.root_finite_extension,
      ``Bolza.H0FiniteBranchRatios.canonical_ratio_model,
      ``Bolza.H0GraphRatios.graphRatio,
      ``Bolza.H0GraphRatios.graph_y_nonzero,
      ``Bolza.H0GraphRatios.graph_beta_nonzero,
      ``Bolza.H0GraphRatios.graph_ratio_analytic,
      ``Bolza.H0GraphRatios.graph_ratio_formula,
      ``Bolza.H0GraphRatios.graph_ratio_deck,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.H0QuadraticSectionsPrepared.transition_parameters,
      ``Bolza.QuadraticDifferential.coefficient_zero,
      ``Bolza.QuadraticDifferential.coefficient_root,
      ``Bolza.QuadraticDifferential.transition_parameter,
      ``Bolza.QuadraticDifferential.coefficient_transition,
      ``Bolza.BranchChart.nonzero_model,
      ``Bolza.BranchChart.unitRoot_nonzero,
      ``Bolza.FiniteBranch.unitRoot_nonzero,
      ``Bolza.UnbranchedChart.center_mem,
      ``Bolza.CurveAtlas.chart_inverse,
      ``Bolza.CurveAtlas.chart_source] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0RatioCompatibility.localRatio
#print axioms Bolza.H0RatioCompatibility.localRatio

#print Bolza.H0RatioCompatibility.beta_nonzero
#print axioms Bolza.H0RatioCompatibility.beta_nonzero

#print Bolza.H0RatioCompatibility.local_ratio_analytic
#print axioms Bolza.H0RatioCompatibility.local_ratio_analytic

#print Bolza.H0RatioCompatibility.local_ratio_deck
#print axioms Bolza.H0RatioCompatibility.local_ratio_deck

#print Bolza.H0RatioCompatibility.local_ratio_formula
#print axioms Bolza.H0RatioCompatibility.local_ratio_formula

#print Bolza.H0RatioCompatibility.y_transition
#print axioms Bolza.H0RatioCompatibility.y_transition

#print Bolza.H0RatioCompatibility.odd_quotient_transition
#print axioms Bolza.H0RatioCompatibility.odd_quotient_transition

#print Bolza.H0RatioCompatibility.ratio_transition_of_y_nonzero
#print axioms Bolza.H0RatioCompatibility.ratio_transition_of_y_nonzero

#print Bolza.H0RatioCompatibility.graph_overlap
#print axioms Bolza.H0RatioCompatibility.graph_overlap

#print Bolza.H0RatioCompatibility.finite_graph_overlap_model
#print axioms Bolza.H0RatioCompatibility.finite_graph_overlap_model

#print Bolza.H0FiniteBranchRatios.oddCoefficient
#print axioms Bolza.H0FiniteBranchRatios.oddCoefficient

#print Bolza.H0FiniteBranchRatios.zero_finite_extension
#print axioms Bolza.H0FiniteBranchRatios.zero_finite_extension

#print Bolza.H0FiniteBranchRatios.root_finite_extension
#print axioms Bolza.H0FiniteBranchRatios.root_finite_extension

#print Bolza.H0FiniteBranchRatios.canonical_ratio_model
#print axioms Bolza.H0FiniteBranchRatios.canonical_ratio_model

#print Bolza.H0GraphRatios.graphRatio
#print axioms Bolza.H0GraphRatios.graphRatio

#print Bolza.H0GraphRatios.graph_y_nonzero
#print axioms Bolza.H0GraphRatios.graph_y_nonzero

#print Bolza.H0GraphRatios.graph_beta_nonzero
#print axioms Bolza.H0GraphRatios.graph_beta_nonzero

#print Bolza.H0GraphRatios.graph_ratio_analytic
#print axioms Bolza.H0GraphRatios.graph_ratio_analytic

#print Bolza.H0GraphRatios.graph_ratio_formula
#print axioms Bolza.H0GraphRatios.graph_ratio_formula

#print Bolza.H0GraphRatios.graph_ratio_deck
#print axioms Bolza.H0GraphRatios.graph_ratio_deck

#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection

#print Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.transition_parameters

#print Bolza.QuadraticDifferential.coefficient_zero
#print axioms Bolza.QuadraticDifferential.coefficient_zero

#print Bolza.QuadraticDifferential.coefficient_root
#print axioms Bolza.QuadraticDifferential.coefficient_root

#print Bolza.QuadraticDifferential.transition_parameter
#print axioms Bolza.QuadraticDifferential.transition_parameter

#print Bolza.QuadraticDifferential.coefficient_transition
#print axioms Bolza.QuadraticDifferential.coefficient_transition

#print Bolza.BranchChart.nonzero_model
#print axioms Bolza.BranchChart.nonzero_model

#print Bolza.BranchChart.unitRoot_nonzero
#print axioms Bolza.BranchChart.unitRoot_nonzero

#print Bolza.FiniteBranch.unitRoot_nonzero
#print axioms Bolza.FiniteBranch.unitRoot_nonzero

#print Bolza.UnbranchedChart.center_mem
#print axioms Bolza.UnbranchedChart.center_mem

#print Bolza.CurveAtlas.chart_inverse
#print axioms Bolza.CurveAtlas.chart_inverse

#print Bolza.CurveAtlas.chart_source
#print axioms Bolza.CurveAtlas.chart_source
