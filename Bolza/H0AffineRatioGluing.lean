/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0RatioCompatibility
public import Bolza.H0PuncturedGluing
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0AffineRatioGluing
open Complex Set Filter GluedCurve CurveAtlas GlobalReciprocal
open H0QuadraticSectionsPrepared H0FiniteBranchRatios H0GraphRatios H0RatioCompatibility
open scoped Topology ContDiff

/-- Every constructed affine chart has nonzero y away from its zero parameter. -/
theorem y_nonzero_of_coordinate_nonzero (k : Kind) (w : ℂ) (hw : w≠0) :
    QuadraticDifferential.Y k w≠0 := by
  cases k with
  | zero => exact mul_ne_zero (mul_ne_zero I_ne_zero hw) (BranchChart.unitRoot_nonzero _)
  | root r hr => exact mul_ne_zero (mul_ne_zero (by norm_num) hw) (FiniteBranch.unitRoot_nonzero _ _)
  | graph p hp => exact graph_y_nonzero p hp w

/-- Full first-copy compatibility, including finite branch centers, from actual continuity. -/
theorem full_ratio_transition (Q : QuadraticSection) (k l : Kind) (w : ℂ)
    (hw : w∈((chart false k).symm.trans (chart false l)).source) :
    localRatio Q l (FrameChange.transition false false k l w)=localRatio Q k w := by
  by_cases hn : w≠0
  · exact ratio_transition_of_y_nonzero Q k l w hw (y_nonzero_of_coordinate_nonzero k w hn)
  · have h0 : w=0 := not_ne_iff.mp hn
    subst w
    obtain ⟨hk,hl⟩ := transition_parameters false false k l 0 hw
    apply H0PuncturedGluing.eq_on_open
      (fun z => localRatio Q l (FrameChange.transition false false k l z))
      (localRatio Q k) (((chart false k).symm.trans (chart false l)).source)
      (((chart false k).symm.trans (chart false l)).open_source) hw
    · exact ((local_ratio_analytic Q l _ hl).continuousAt).comp
        (transition_differentiable false false k l 0 hw).continuousAt
    · exact (local_ratio_analytic Q k 0 hk).continuousAt
    · intro z hz hz0
      exact ratio_transition_of_y_nonzero Q k l z hz (y_nonzero_of_coordinate_nonzero k z hz0)

/-- Choice is only a selector from the proved actual affine cover. -/
def chosenKind (p : Affine) : Kind := Classical.choose (affine_cover p)

theorem chosen_source (p : Affine) : inclusion false p∈(chart false (chosenKind p)).source := by
  rw [chart_source]
  exact ⟨p,Classical.choose_spec (affine_cover p),rfl⟩

/-- Actual scalar on the first affine curve; the infinity point is not in its domain. -/
def affineRatio (Q : QuadraticSection) (p : Affine) : ℂ :=
  localRatio Q (chosenKind p) (chart false (chosenKind p) (inclusion false p))

/-- The scalar agrees in every genuine chart, independently of the selected cover element. -/
theorem affine_ratio_in_chart (Q : QuadraticSection) (p : Affine) (k : Kind)
    (hp : inclusion false p∈(chart false k).source) :
    affineRatio Q p=localRatio Q k (chart false k (inclusion false p)) := by
  have hs := chosen_source p
  have h := full_ratio_transition Q (chosenKind p) k
    (chart false (chosenKind p) (inclusion false p))
    (FrameChange.overlap false false (chosenKind p) k (inclusion false p) hs hp)
  change localRatio Q k (chart false k ((chart false (chosenKind p)).symm
    (chart false (chosenKind p) (inclusion false p))))=affineRatio Q p at h
  rw [(chart false (chosenKind p)).left_inv hs] at h
  exact h.symm

/-- On every actual parameter domain the scalar has the already proved analytic local formula. -/
theorem affine_ratio_parameter (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    affineRatio Q ⟨parameter k w,parameter_on_curve k w hw⟩=localRatio Q k w := by
  let p : Affine := ⟨parameter k w,parameter_on_curve k w hw⟩
  have ht : w∈(chart false k).target := by rw [chart_target];exact hw
  have hs : inclusion false p∈(chart false k).source := by
    rw [← chart_inverse false k w hw]
    exact (chart false k).map_target ht
  have hc : chart false k (inclusion false p)=w := by
    rw [← chart_inverse false k w hw]
    exact (chart false k).right_inv ht
  have h := affine_ratio_in_chart Q p k hs
  rw [hc] at h
  exact h

/-- A function with these actual local formulas is unique. -/
theorem affine_ratio_unique (Q : QuadraticSection) (R : Affine → ℂ)
    (hR : ∀ (k : Kind) (w : ℂ) (hw : w∈parameters k),
      R ⟨parameter k w,parameter_on_curve k w hw⟩=localRatio Q k w) : R=affineRatio Q := by
  funext p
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
  rw [← he,hR k w hw,affine_ratio_parameter Q k w hw]

/-- The constructed affine scalar is invariant under the actual hyperelliptic involution. -/
theorem affine_ratio_deck (Q : QuadraticSection) (p : Affine) :
    affineRatio Q (flip p)=affineRatio Q p := by
  let k := chosenKind p
  let w := chart false k (inclusion false p)
  have hs : inclusion false p∈(chart false k).source := chosen_source p
  have hw : w∈parameters k := by
    have ht := (chart false k).map_source hs
    rwa [chart_target] at ht
  have ht : deckCoord k w∈(chart false (deckKind k)).target := by
    rw [chart_target]
    exact deck_parameters k w hw
  have hd := deck_point false k w hw
  dsimp only [w] at hd
  rw [(chart false k).left_inv hs,square_restriction] at hd
  have hs' : inclusion false (flip p)∈(chart false (deckKind k)).source := by
    rw [hd]
    exact (chart false (deckKind k)).map_target ht
  have hc : chart false (deckKind k) (inclusion false (flip p))=deckCoord k w := by
    rw [hd]
    exact (chart false (deckKind k)).right_inv ht
  rw [affine_ratio_in_chart Q (flip p) (deckKind k) hs',hc,local_ratio_deck Q k w hw]
  rfl

/-- The global affine scalar has the exact two finite branch-center normalizations. -/
theorem affine_center_model (Q : QuadraticSection) :
    affineRatio Q ⟨(0,0),by norm_num [InfinityChart.curve]⟩=
      deriv (oddCoefficient Q false .zero) 0/(-4*I) ∧
    affineRatio (standard 0) ⟨(0,0),by norm_num [InfinityChart.curve]⟩=0 ∧
    affineRatio Q ⟨(1,0),by norm_num [InfinityChart.curve]⟩=
      deriv (oddCoefficient Q false (.root 1 (by norm_num))) 0/2 := by
  have hz := affine_ratio_parameter Q .zero 0 BranchChart.zero_in_domain
  have hs := affine_ratio_parameter (standard 0) .zero 0 BranchChart.zero_in_domain
  have hr : (1 : ℂ)^4=1 := by norm_num
  have hroot := affine_ratio_parameter Q (.root 1 hr) 0 (FiniteBranch.zero_in_domain 1 hr)
  refine ⟨?_,?_,?_⟩
  · simpa [parameter,BranchChart.parametrization] using hz.trans (zero_ratio_value Q)
  · simpa [parameter,BranchChart.parametrization] using hs.trans canonical_ratio_model.2.1
  · simpa [parameter,FiniteBranch.parametrization] using hroot.trans (root_ratio_value Q 1 hr)
end Bolza.H0AffineRatioGluing

run_cmd do
  for n in [
      ``Bolza.H0AffineRatioGluing.y_nonzero_of_coordinate_nonzero,
      ``Bolza.H0AffineRatioGluing.full_ratio_transition,
      ``Bolza.H0AffineRatioGluing.chosenKind,
      ``Bolza.H0AffineRatioGluing.chosen_source,
      ``Bolza.H0AffineRatioGluing.affineRatio,
      ``Bolza.H0AffineRatioGluing.affine_ratio_in_chart,
      ``Bolza.H0AffineRatioGluing.affine_ratio_parameter,
      ``Bolza.H0AffineRatioGluing.affine_ratio_unique,
      ``Bolza.H0AffineRatioGluing.affine_ratio_deck,
      ``Bolza.H0AffineRatioGluing.affine_center_model,
      ``Bolza.H0PuncturedGluing.center_eq,
      ``Bolza.H0PuncturedGluing.eq_on_open,
      ``Bolza.H0RatioCompatibility.localRatio,
      ``Bolza.H0RatioCompatibility.local_ratio_analytic,
      ``Bolza.H0RatioCompatibility.local_ratio_deck,
      ``Bolza.H0RatioCompatibility.ratio_transition_of_y_nonzero,
      ``Bolza.H0FiniteBranchRatios.zero_ratio_value,
      ``Bolza.H0FiniteBranchRatios.root_ratio_value,
      ``Bolza.H0FiniteBranchRatios.canonical_ratio_model,
      ``Bolza.H0GraphRatios.graph_y_nonzero,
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
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0AffineRatioGluing.y_nonzero_of_coordinate_nonzero
#print axioms Bolza.H0AffineRatioGluing.y_nonzero_of_coordinate_nonzero

#print Bolza.H0AffineRatioGluing.full_ratio_transition
#print axioms Bolza.H0AffineRatioGluing.full_ratio_transition

#print Bolza.H0AffineRatioGluing.chosenKind
#print axioms Bolza.H0AffineRatioGluing.chosenKind

#print Bolza.H0AffineRatioGluing.chosen_source
#print axioms Bolza.H0AffineRatioGluing.chosen_source

#print Bolza.H0AffineRatioGluing.affineRatio
#print axioms Bolza.H0AffineRatioGluing.affineRatio

#print Bolza.H0AffineRatioGluing.affine_ratio_in_chart
#print axioms Bolza.H0AffineRatioGluing.affine_ratio_in_chart

#print Bolza.H0AffineRatioGluing.affine_ratio_parameter
#print axioms Bolza.H0AffineRatioGluing.affine_ratio_parameter

#print Bolza.H0AffineRatioGluing.affine_ratio_unique
#print axioms Bolza.H0AffineRatioGluing.affine_ratio_unique

#print Bolza.H0AffineRatioGluing.affine_ratio_deck
#print axioms Bolza.H0AffineRatioGluing.affine_ratio_deck

#print Bolza.H0AffineRatioGluing.affine_center_model
#print axioms Bolza.H0AffineRatioGluing.affine_center_model

#print Bolza.H0PuncturedGluing.center_eq
#print axioms Bolza.H0PuncturedGluing.center_eq

#print Bolza.H0PuncturedGluing.eq_on_open
#print axioms Bolza.H0PuncturedGluing.eq_on_open

#print Bolza.H0RatioCompatibility.localRatio
#print axioms Bolza.H0RatioCompatibility.localRatio

#print Bolza.H0RatioCompatibility.local_ratio_analytic
#print axioms Bolza.H0RatioCompatibility.local_ratio_analytic

#print Bolza.H0RatioCompatibility.local_ratio_deck
#print axioms Bolza.H0RatioCompatibility.local_ratio_deck

#print Bolza.H0RatioCompatibility.ratio_transition_of_y_nonzero
#print axioms Bolza.H0RatioCompatibility.ratio_transition_of_y_nonzero

#print Bolza.H0FiniteBranchRatios.zero_ratio_value
#print axioms Bolza.H0FiniteBranchRatios.zero_ratio_value

#print Bolza.H0FiniteBranchRatios.root_ratio_value
#print axioms Bolza.H0FiniteBranchRatios.root_ratio_value

#print Bolza.H0FiniteBranchRatios.canonical_ratio_model
#print axioms Bolza.H0FiniteBranchRatios.canonical_ratio_model

#print Bolza.H0GraphRatios.graph_y_nonzero
#print axioms Bolza.H0GraphRatios.graph_y_nonzero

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
