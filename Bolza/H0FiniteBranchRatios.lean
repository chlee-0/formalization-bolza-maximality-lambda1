/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0QuadraticSections
public import Bolza.H0BranchScalar
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0FiniteBranchRatios
open Complex Set Filter CurveAtlas H0QuadraticSectionsPrepared
open scoped Topology ContDiff

/-- This uses the first affine copy for the physical finite-coordinate ratio. -/
def oddCoefficient (Q : QuadraticSection) (i : Bool) (k : Kind) (w : ℂ) : ℂ :=
  eval (oddPart Q) i k w

def zeroDenominator (w : ℂ) : ℂ :=
  (-4 * I) / BranchChart.unitRoot (w^2)

def rootDenominator (r w : ℂ) : ℂ :=
  2 / FiniteBranch.unitRoot r (r+w^2)

def zeroRatio (Q : QuadraticSection) (w : ℂ) : ℂ :=
  dslope (oddCoefficient Q false .zero) 0 w / zeroDenominator w

def rootRatio (Q : QuadraticSection) (r : ℂ) (hr : r^4=1) (w : ℂ) : ℂ :=
  dslope (oddCoefficient Q false (.root r hr)) 0 w / rootDenominator r w

theorem oddCoefficient_analytic (Q : QuadraticSection) (i : Bool) (k : Kind) :
    AnalyticOnNhd ℂ (oddCoefficient Q i k) (parameters k) := by
  exact ((oddPart Q).holomorphic i k).analyticOnNhd (parameters k).isOpen

theorem zeroDenominator_nonzero (w : ℂ) : zeroDenominator w≠0 := by
  exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (BranchChart.unitRoot_nonzero _)

theorem rootDenominator_nonzero (r w : ℂ) : rootDenominator r w≠0 := by
  exact div_ne_zero (by norm_num) (FiniteBranch.unitRoot_nonzero _ _)

theorem zeroDenominator_analytic :
    AnalyticOnNhd ℂ zeroDenominator (parameters .zero) := by
  apply DifferentiableOn.analyticOnNhd _ (parameters .zero).isOpen
  intro w hw
  have hu : ContDiffAt ℂ ω (fun z : ℂ => BranchChart.unitRoot (z^2)) w :=
    ContDiffAt.comp (g := BranchChart.unitRoot) (f := fun z : ℂ => z^2) w
      (BranchChart.analytic_unitRoot _ hw) (contDiffAt_id.pow 2)
  exact ((contDiffAt_const.div hu (BranchChart.unitRoot_nonzero _)).differentiableAt
    (by simp)).differentiableWithinAt

theorem rootDenominator_analytic (r : ℂ) (hr : r^4=1) :
    AnalyticOnNhd ℂ (rootDenominator r) (parameters (.root r hr)) := by
  apply DifferentiableOn.analyticOnNhd _ (parameters (.root r hr)).isOpen
  intro w hw
  have hu : ContDiffAt ℂ ω (fun z : ℂ => FiniteBranch.unitRoot r (r+z^2)) w :=
    ContDiffAt.comp (g := FiniteBranch.unitRoot r) (f := fun z : ℂ => r+z^2) w
      (FiniteBranch.analytic_unitRoot r _ hw) (contDiffAt_const.add (contDiffAt_id.pow 2))
  exact ((contDiffAt_const.div hu (FiniteBranch.unitRoot_nonzero _ _)).differentiableAt
    (by simp)).differentiableWithinAt

/-- The unit factor is derived from the actual q0 and physical affine y. -/
theorem zero_source_product (w : ℂ) (hw : w∈parameters .zero) :
    QuadraticDifferential.coefficient 0 false .zero w * QuadraticDifferential.Y .zero w=
      w*zeroDenominator w := by
  rw [QuadraticDifferential.coefficient_zero 0 w hw]
  simp only [Fin.val_zero,mul_zero,pow_zero,mul_one]
  change (-4 / BranchChart.unitRoot (w^2)^2) * (I*w*BranchChart.unitRoot (w^2))=
    w*((-4*I)/BranchChart.unitRoot (w^2))
  field_simp [BranchChart.unitRoot_nonzero]
  <;> ring

theorem root_source_product (r : ℂ) (hr : r^4=1) (w : ℂ)
    (hw : w∈parameters (.root r hr)) :
    QuadraticDifferential.coefficient 0 false (.root r hr) w *
      QuadraticDifferential.Y (.root r hr) w=w*rootDenominator r w := by
  rw [QuadraticDifferential.coefficient_root 0 r hr w hw]
  simp only [Fin.val_zero,pow_zero]
  change (1 / FiniteBranch.unitRoot r (r+w^2)^2) * (2*w*FiniteBranch.unitRoot r (r+w^2))=
    w*(2/FiniteBranch.unitRoot r (r+w^2))
  field_simp [FiniteBranch.unitRoot_nonzero]
  <;> ring

/-- Analytic even extension across the actual finite branch at x=0. -/
theorem zero_finite_extension (Q : QuadraticSection) :
    AnalyticOnNhd ℂ (zeroRatio Q) (parameters .zero) ∧
    (∀ w∈parameters .zero,w≠0 → zeroRatio Q w=
      oddCoefficient Q false .zero w /
        (QuadraticDifferential.coefficient 0 false .zero w*QuadraticDifferential.Y .zero w)) ∧
    (∀ w∈parameters .zero,zeroRatio Q (-w)=zeroRatio Q w) ∧
    zeroRatio Q 0=deriv (oddCoefficient Q false .zero) 0/zeroDenominator 0 := by
  have hneg : ∀ w∈(parameters .zero : Set ℂ),-w∈parameters .zero := by
    intro w hw
    simpa only [deckKind,deckCoord] using deck_parameters .zero w hw
  have h := H0BranchScalarDevelopment.finite_branch_extension
    (U := (parameters .zero : Set ℂ)) BranchChart.zero_in_domain hneg
    (oddCoefficient Q false .zero) zeroDenominator (oddCoefficient_analytic Q false .zero)
    zeroDenominator_analytic (odd_zero_chart Q false)
    (by intro w _; simp [zeroDenominator,neg_sq]) (by intro w _; exact zeroDenominator_nonzero w)
  obtain ⟨ha,hform,heven,hvalue⟩ := h
  refine ⟨ha,?_,heven,hvalue⟩
  intro w hw hw0
  rw [zero_source_product w hw]
  exact hform w hw hw0

/-- The four nonzero finite roots use the actual factor 2 and the actual root unit. -/
theorem root_finite_extension (Q : QuadraticSection) (r : ℂ) (hr : r^4=1) :
    AnalyticOnNhd ℂ (rootRatio Q r hr) (parameters (.root r hr)) ∧
    (∀ w∈parameters (.root r hr),w≠0 → rootRatio Q r hr w=
      oddCoefficient Q false (.root r hr) w /
        (QuadraticDifferential.coefficient 0 false (.root r hr) w*
          QuadraticDifferential.Y (.root r hr) w)) ∧
    (∀ w∈parameters (.root r hr),rootRatio Q r hr (-w)=rootRatio Q r hr w) ∧
    rootRatio Q r hr 0=deriv (oddCoefficient Q false (.root r hr)) 0/rootDenominator r 0 := by
  have hneg : ∀ w∈(parameters (.root r hr) : Set ℂ),-w∈parameters (.root r hr) := by
    intro w hw
    simpa only [deckKind,deckCoord] using deck_parameters (.root r hr) w hw
  have h := H0BranchScalarDevelopment.finite_branch_extension
    (U := (parameters (.root r hr) : Set ℂ)) (FiniteBranch.zero_in_domain r hr) hneg
    (oddCoefficient Q false (.root r hr)) (rootDenominator r)
    (oddCoefficient_analytic Q false (.root r hr)) (rootDenominator_analytic r hr)
    (odd_root_chart Q false r hr)
    (by intro w _; simp [rootDenominator,neg_sq]) (by intro w _; exact rootDenominator_nonzero r w)
  obtain ⟨ha,hform,heven,hvalue⟩ := h
  refine ⟨ha,?_,heven,hvalue⟩
  intro w hw hw0
  rw [root_source_product r hr w hw]
  exact hform w hw hw0

theorem zero_ratio_value (Q : QuadraticSection) :
    zeroRatio Q 0=deriv (oddCoefficient Q false .zero) 0/(-4*I) := by
  simpa [zeroDenominator,BranchChart.unitRoot_zero] using (zero_finite_extension Q).2.2.2

theorem root_ratio_value (Q : QuadraticSection) (r : ℂ) (hr : r^4=1) :
    rootRatio Q r hr 0=deriv (oddCoefficient Q false (.root r hr)) 0/2 := by
  simpa [rootDenominator,FiniteBranch.unitRoot_center r hr] using (root_finite_extension Q r hr).2.2.2

theorem standard_odd_coefficient (n : Fin 3) (i : Bool) (k : Kind) :
    oddCoefficient (standard n) i k=fun _ => 0 := by
  funext w
  simp only [oddCoefficient,oddPart,combine_eval,standard_invariant]
  ring

/-- A genuine nonzero global section has zero odd ratio; no nonzero global odd section is assumed. -/
theorem canonical_ratio_model :
    eval (standard 0) false .zero 0=-4 ∧
    zeroRatio (standard 0) 0=0 ∧ zeroDenominator 0=-4*I ∧
    rootDenominator 1 0=2 ∧
    QuadraticDifferential.coefficient 0 false .zero (1/2)*
      QuadraticDifferential.Y .zero (1/2)≠0 := by
  refine ⟨genuine_branch_model.1,?_,?_,?_,?_⟩
  · simp [zeroRatio,standard_odd_coefficient]
  · simp [zeroDenominator,BranchChart.unitRoot_zero]
  · simp [rootDenominator,FiniteBranch.unitRoot_center 1 (by norm_num)]
  · rw [zero_source_product (1/2) BranchChart.nonzero_model.1]
    exact mul_ne_zero (by norm_num) (zeroDenominator_nonzero _)
end Bolza.H0FiniteBranchRatios

run_cmd do
  for n in [
      ``Bolza.H0FiniteBranchRatios.oddCoefficient,
      ``Bolza.H0FiniteBranchRatios.zeroDenominator,
      ``Bolza.H0FiniteBranchRatios.rootDenominator,
      ``Bolza.H0FiniteBranchRatios.zeroRatio,
      ``Bolza.H0FiniteBranchRatios.rootRatio,
      ``Bolza.H0FiniteBranchRatios.oddCoefficient_analytic,
      ``Bolza.H0FiniteBranchRatios.zeroDenominator_nonzero,
      ``Bolza.H0FiniteBranchRatios.rootDenominator_nonzero,
      ``Bolza.H0FiniteBranchRatios.zeroDenominator_analytic,
      ``Bolza.H0FiniteBranchRatios.rootDenominator_analytic,
      ``Bolza.H0FiniteBranchRatios.zero_source_product,
      ``Bolza.H0FiniteBranchRatios.root_source_product,
      ``Bolza.H0FiniteBranchRatios.zero_finite_extension,
      ``Bolza.H0FiniteBranchRatios.root_finite_extension,
      ``Bolza.H0FiniteBranchRatios.zero_ratio_value,
      ``Bolza.H0FiniteBranchRatios.root_ratio_value,
      ``Bolza.H0FiniteBranchRatios.standard_odd_coefficient,
      ``Bolza.H0FiniteBranchRatios.canonical_ratio_model,
      ``Bolza.H0BranchScalarDevelopment.odd_zero,
      ``Bolza.H0BranchScalarDevelopment.finite_branch_extension,
      ``Bolza.H0BranchScalarDevelopment.infinity_branch_extension,
      ``Bolza.H0BranchScalarDevelopment.branch_models,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.H0QuadraticSectionsPrepared.oddPart,
      ``Bolza.H0QuadraticSectionsPrepared.odd_zero_chart,
      ``Bolza.H0QuadraticSectionsPrepared.odd_root_chart,
      ``Bolza.H0QuadraticSectionsPrepared.standard_invariant,
      ``Bolza.H0QuadraticSectionsPrepared.genuine_branch_model,
      ``Bolza.QuadraticDifferential.coefficient_zero,
      ``Bolza.QuadraticDifferential.coefficient_root,
      ``Bolza.BranchChart.unitRoot_nonzero,
      ``Bolza.BranchChart.analytic_unitRoot,
      ``Bolza.BranchChart.zero_in_domain,
      ``Bolza.BranchChart.nonzero_model,
      ``Bolza.FiniteBranch.unitRoot_nonzero,
      ``Bolza.FiniteBranch.analytic_unitRoot,
      ``Bolza.FiniteBranch.zero_in_domain,
      ``Bolza.FiniteBranch.unitRoot_center] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0FiniteBranchRatios.oddCoefficient
#print axioms Bolza.H0FiniteBranchRatios.oddCoefficient

#print Bolza.H0FiniteBranchRatios.zeroDenominator
#print axioms Bolza.H0FiniteBranchRatios.zeroDenominator

#print Bolza.H0FiniteBranchRatios.rootDenominator
#print axioms Bolza.H0FiniteBranchRatios.rootDenominator

#print Bolza.H0FiniteBranchRatios.zeroRatio
#print axioms Bolza.H0FiniteBranchRatios.zeroRatio

#print Bolza.H0FiniteBranchRatios.rootRatio
#print axioms Bolza.H0FiniteBranchRatios.rootRatio

#print Bolza.H0FiniteBranchRatios.oddCoefficient_analytic
#print axioms Bolza.H0FiniteBranchRatios.oddCoefficient_analytic

#print Bolza.H0FiniteBranchRatios.zeroDenominator_nonzero
#print axioms Bolza.H0FiniteBranchRatios.zeroDenominator_nonzero

#print Bolza.H0FiniteBranchRatios.rootDenominator_nonzero
#print axioms Bolza.H0FiniteBranchRatios.rootDenominator_nonzero

#print Bolza.H0FiniteBranchRatios.zeroDenominator_analytic
#print axioms Bolza.H0FiniteBranchRatios.zeroDenominator_analytic

#print Bolza.H0FiniteBranchRatios.rootDenominator_analytic
#print axioms Bolza.H0FiniteBranchRatios.rootDenominator_analytic

#print Bolza.H0FiniteBranchRatios.zero_source_product
#print axioms Bolza.H0FiniteBranchRatios.zero_source_product

#print Bolza.H0FiniteBranchRatios.root_source_product
#print axioms Bolza.H0FiniteBranchRatios.root_source_product

#print Bolza.H0FiniteBranchRatios.zero_finite_extension
#print axioms Bolza.H0FiniteBranchRatios.zero_finite_extension

#print Bolza.H0FiniteBranchRatios.root_finite_extension
#print axioms Bolza.H0FiniteBranchRatios.root_finite_extension

#print Bolza.H0FiniteBranchRatios.zero_ratio_value
#print axioms Bolza.H0FiniteBranchRatios.zero_ratio_value

#print Bolza.H0FiniteBranchRatios.root_ratio_value
#print axioms Bolza.H0FiniteBranchRatios.root_ratio_value

#print Bolza.H0FiniteBranchRatios.standard_odd_coefficient
#print axioms Bolza.H0FiniteBranchRatios.standard_odd_coefficient

#print Bolza.H0FiniteBranchRatios.canonical_ratio_model
#print axioms Bolza.H0FiniteBranchRatios.canonical_ratio_model

#print Bolza.H0BranchScalarDevelopment.odd_zero
#print axioms Bolza.H0BranchScalarDevelopment.odd_zero

#print Bolza.H0BranchScalarDevelopment.finite_branch_extension
#print axioms Bolza.H0BranchScalarDevelopment.finite_branch_extension

#print Bolza.H0BranchScalarDevelopment.infinity_branch_extension
#print axioms Bolza.H0BranchScalarDevelopment.infinity_branch_extension

#print Bolza.H0BranchScalarDevelopment.branch_models
#print axioms Bolza.H0BranchScalarDevelopment.branch_models

#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection

#print Bolza.H0QuadraticSectionsPrepared.oddPart
#print axioms Bolza.H0QuadraticSectionsPrepared.oddPart

#print Bolza.H0QuadraticSectionsPrepared.odd_zero_chart
#print axioms Bolza.H0QuadraticSectionsPrepared.odd_zero_chart

#print Bolza.H0QuadraticSectionsPrepared.odd_root_chart
#print axioms Bolza.H0QuadraticSectionsPrepared.odd_root_chart

#print Bolza.H0QuadraticSectionsPrepared.standard_invariant
#print axioms Bolza.H0QuadraticSectionsPrepared.standard_invariant

#print Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
#print axioms Bolza.H0QuadraticSectionsPrepared.genuine_branch_model

#print Bolza.QuadraticDifferential.coefficient_zero
#print axioms Bolza.QuadraticDifferential.coefficient_zero

#print Bolza.QuadraticDifferential.coefficient_root
#print axioms Bolza.QuadraticDifferential.coefficient_root

#print Bolza.BranchChart.unitRoot_nonzero
#print axioms Bolza.BranchChart.unitRoot_nonzero

#print Bolza.BranchChart.analytic_unitRoot
#print axioms Bolza.BranchChart.analytic_unitRoot

#print Bolza.BranchChart.zero_in_domain
#print axioms Bolza.BranchChart.zero_in_domain

#print Bolza.BranchChart.nonzero_model
#print axioms Bolza.BranchChart.nonzero_model

#print Bolza.FiniteBranch.unitRoot_nonzero
#print axioms Bolza.FiniteBranch.unitRoot_nonzero

#print Bolza.FiniteBranch.analytic_unitRoot
#print axioms Bolza.FiniteBranch.analytic_unitRoot

#print Bolza.FiniteBranch.zero_in_domain
#print axioms Bolza.FiniteBranch.zero_in_domain

#print Bolza.FiniteBranch.unitRoot_center
#print axioms Bolza.FiniteBranch.unitRoot_center

