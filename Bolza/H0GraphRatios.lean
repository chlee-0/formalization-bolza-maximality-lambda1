/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0FiniteBranchRatios
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0GraphRatios
open Complex Set Filter GluedCurve CurveAtlas H0QuadraticSectionsPrepared H0FiniteBranchRatios
open scoped Topology ContDiff

/-- First affine copy only: the odd scalar ratio is f*y on an actual graph chart. -/
def graphRatio (Q : QuadraticSection) (p : Affine) (hp : p.val.2≠0) (w : ℂ) : ℂ :=
  oddCoefficient Q false (.graph p hp) w * QuadraticDifferential.Y (.graph p hp) w

theorem graph_y_nonzero (p : Affine) (hp : p.val.2≠0) (w : ℂ) :
    QuadraticDifferential.Y (.graph p hp) w≠0 := by
  exact mul_ne_zero hp (UnbranchedChart.unitRoot_nonzero _ _)

theorem graph_y_analytic (p : Affine) (hp : p.val.2≠0) :
    AnalyticOnNhd ℂ (QuadraticDifferential.Y (.graph p hp)) (parameters (.graph p hp)) := by
  apply DifferentiableOn.analyticOnNhd _ (parameters (.graph p hp)).isOpen
  intro w hw
  exact ((QuadraticDifferential.analytic_Y (.graph p hp) w hw).differentiableAt
    (by simp)).differentiableWithinAt

/-- The actual beta=q0 graph formula forces beta*y^2=1. -/
theorem graph_beta_product (p : Affine) (hp : p.val.2≠0) (w : ℂ)
    (hw : w∈parameters (.graph p hp)) :
    QuadraticDifferential.coefficient 0 false (.graph p hp) w *
      QuadraticDifferential.Y (.graph p hp) w^2=1 := by
  rw [QuadraticDifferential.coefficient_graph 0 p hp w hw]
  simp only [Fin.val_zero,pow_zero]
  exact one_div_mul_cancel (pow_ne_zero 2 (graph_y_nonzero p hp w))

theorem graph_beta_nonzero (p : Affine) (hp : p.val.2≠0) (w : ℂ)
    (hw : w∈parameters (.graph p hp)) :
    QuadraticDifferential.coefficient 0 false (.graph p hp) w≠0 := by
  intro h
  have he := graph_beta_product p hp w hw
  rw [h,zero_mul] at he
  exact zero_ne_one he

theorem graph_ratio_analytic (Q : QuadraticSection) (p : Affine) (hp : p.val.2≠0) :
    AnalyticOnNhd ℂ (graphRatio Q p hp) (parameters (.graph p hp)) :=
  (oddCoefficient_analytic Q false (.graph p hp)).mul (graph_y_analytic p hp)

/-- Both beta and y are nonzero throughout the genuine graph target. -/
theorem graph_ratio_formula (Q : QuadraticSection) (p : Affine) (hp : p.val.2≠0)
    (w : ℂ) (hw : w∈parameters (.graph p hp)) :
    graphRatio Q p hp w=oddCoefficient Q false (.graph p hp) w /
      (QuadraticDifferential.coefficient 0 false (.graph p hp) w *
        QuadraticDifferential.Y (.graph p hp) w) := by
  rw [QuadraticDifferential.coefficient_graph 0 p hp w hw]
  simp only [Fin.val_zero,pow_zero,graphRatio]
  field_simp [graph_y_nonzero p hp w]
  <;> ring

/-- Deck invariance derives from two actual sign changes, with the graph sheet changed. -/
theorem graph_ratio_deck (Q : QuadraticSection) (p : Affine) (hp : p.val.2≠0)
    (w : ℂ) (hw : w∈parameters (.graph p hp)) :
    graphRatio Q (GlobalReciprocal.flip p) (by change -p.val.2≠0; exact neg_ne_zero.mpr hp) w=
      graphRatio Q p hp w := by
  have hf := odd_deck Q false (.graph p hp) w hw
  have hy := congrArg Prod.snd (deck_parameter (.graph p hp) w)
  change eval (oddPart Q) false (deckKind (.graph p hp)) w=
    -eval (oddPart Q) false (.graph p hp) w at hf
  change QuadraticDifferential.Y (deckKind (.graph p hp)) w=
    -QuadraticDifferential.Y (.graph p hp) w at hy
  change oddCoefficient Q false (deckKind (.graph p hp)) w *
    QuadraticDifferential.Y (deckKind (.graph p hp)) w=_
  unfold oddCoefficient
  rw [hf,hy]
  change (-eval (oddPart Q) false (.graph p hp) w) *
    (-QuadraticDifferential.Y (.graph p hp) w)=
      eval (oddPart Q) false (.graph p hp) w * QuadraticDifferential.Y (.graph p hp) w
  ring

theorem graph_center (p : Affine) (hp : p.val.2≠0) :
    p.val.1∈parameters (.graph p hp) ∧
    QuadraticDifferential.Y (.graph p hp) p.val.1=p.val.2 := by
  refine ⟨UnbranchedChart.center_in_domain _ _ p.property hp,?_⟩
  change p.val.2 * UnbranchedChart.unitRoot p.val.2 p.val.1=p.val.2
  rw [UnbranchedChart.unitRoot_center _ _ p.property hp,mul_one]

theorem standard_graph_ratio (n : Fin 3) (p : Affine) (hp : p.val.2≠0) :
    graphRatio (standard n) p hp=fun _ => 0 := by
  funext w
  simp [graphRatio,standard_odd_coefficient]

/-- Nonempty genuine graph domains and nonzero beta*y; no nonzero global odd section. -/
theorem graph_source_model :
    ∃ (p : Affine) (hp : p.val.2≠0), p.val.1=2 ∧
      p.val.1∈parameters (.graph p hp) ∧
      QuadraticDifferential.coefficient 0 false (.graph p hp) p.val.1 *
        QuadraticDifferential.Y (.graph p hp) p.val.1≠0 ∧
      graphRatio (standard 0) p hp p.val.1=0 := by
  let b : ℂ := (Real.sqrt 30 : ℝ)
  have hb : b≠0 := by
    dsimp only [b]
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ)<30)).ne'
  let p : Affine := ⟨(2,b),UnbranchedChart.model.1.1⟩
  refine ⟨p,hb,rfl,(graph_center p hb).1,?_,?_⟩
  · exact mul_ne_zero (graph_beta_nonzero p hb _ (graph_center p hb).1) (graph_y_nonzero p hb _)
  · exact congrFun (standard_graph_ratio 0 p hb) _
end Bolza.H0GraphRatios

run_cmd do
  for n in [
      ``Bolza.H0GraphRatios.graphRatio,
      ``Bolza.H0GraphRatios.graph_y_nonzero,
      ``Bolza.H0GraphRatios.graph_y_analytic,
      ``Bolza.H0GraphRatios.graph_beta_product,
      ``Bolza.H0GraphRatios.graph_beta_nonzero,
      ``Bolza.H0GraphRatios.graph_ratio_analytic,
      ``Bolza.H0GraphRatios.graph_ratio_formula,
      ``Bolza.H0GraphRatios.graph_ratio_deck,
      ``Bolza.H0GraphRatios.graph_center,
      ``Bolza.H0GraphRatios.standard_graph_ratio,
      ``Bolza.H0GraphRatios.graph_source_model,
      ``Bolza.H0FiniteBranchRatios.oddCoefficient,
      ``Bolza.H0FiniteBranchRatios.oddCoefficient_analytic,
      ``Bolza.H0FiniteBranchRatios.standard_odd_coefficient,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.H0QuadraticSectionsPrepared.oddPart,
      ``Bolza.H0QuadraticSectionsPrepared.odd_deck,
      ``Bolza.H0QuadraticSectionsPrepared.deck_parameter,
      ``Bolza.QuadraticDifferential.analytic_Y,
      ``Bolza.QuadraticDifferential.coefficient_graph,
      ``Bolza.UnbranchedChart.unitRoot_nonzero,
      ``Bolza.UnbranchedChart.center_in_domain,
      ``Bolza.UnbranchedChart.unitRoot_center,
      ``Bolza.UnbranchedChart.model] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0GraphRatios.graphRatio
#print axioms Bolza.H0GraphRatios.graphRatio

#print Bolza.H0GraphRatios.graph_y_nonzero
#print axioms Bolza.H0GraphRatios.graph_y_nonzero

#print Bolza.H0GraphRatios.graph_y_analytic
#print axioms Bolza.H0GraphRatios.graph_y_analytic

#print Bolza.H0GraphRatios.graph_beta_product
#print axioms Bolza.H0GraphRatios.graph_beta_product

#print Bolza.H0GraphRatios.graph_beta_nonzero
#print axioms Bolza.H0GraphRatios.graph_beta_nonzero

#print Bolza.H0GraphRatios.graph_ratio_analytic
#print axioms Bolza.H0GraphRatios.graph_ratio_analytic

#print Bolza.H0GraphRatios.graph_ratio_formula
#print axioms Bolza.H0GraphRatios.graph_ratio_formula

#print Bolza.H0GraphRatios.graph_ratio_deck
#print axioms Bolza.H0GraphRatios.graph_ratio_deck

#print Bolza.H0GraphRatios.graph_center
#print axioms Bolza.H0GraphRatios.graph_center

#print Bolza.H0GraphRatios.standard_graph_ratio
#print axioms Bolza.H0GraphRatios.standard_graph_ratio

#print Bolza.H0GraphRatios.graph_source_model
#print axioms Bolza.H0GraphRatios.graph_source_model

#print Bolza.H0FiniteBranchRatios.oddCoefficient
#print axioms Bolza.H0FiniteBranchRatios.oddCoefficient

#print Bolza.H0FiniteBranchRatios.oddCoefficient_analytic
#print axioms Bolza.H0FiniteBranchRatios.oddCoefficient_analytic

#print Bolza.H0FiniteBranchRatios.standard_odd_coefficient
#print axioms Bolza.H0FiniteBranchRatios.standard_odd_coefficient

#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection

#print Bolza.H0QuadraticSectionsPrepared.oddPart
#print axioms Bolza.H0QuadraticSectionsPrepared.oddPart

#print Bolza.H0QuadraticSectionsPrepared.odd_deck
#print axioms Bolza.H0QuadraticSectionsPrepared.odd_deck

#print Bolza.H0QuadraticSectionsPrepared.deck_parameter
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_parameter

#print Bolza.QuadraticDifferential.analytic_Y
#print axioms Bolza.QuadraticDifferential.analytic_Y

#print Bolza.QuadraticDifferential.coefficient_graph
#print axioms Bolza.QuadraticDifferential.coefficient_graph

#print Bolza.UnbranchedChart.unitRoot_nonzero
#print axioms Bolza.UnbranchedChart.unitRoot_nonzero

#print Bolza.UnbranchedChart.center_in_domain
#print axioms Bolza.UnbranchedChart.center_in_domain

#print Bolza.UnbranchedChart.unitRoot_center
#print axioms Bolza.UnbranchedChart.unitRoot_center

#print Bolza.UnbranchedChart.model
#print axioms Bolza.UnbranchedChart.model
