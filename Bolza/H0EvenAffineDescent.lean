/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0OddVanishing
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0EvenAffineDescent
open Complex Set Filter GluedCurve CurveAtlas GlobalReciprocal
open H0QuadraticSectionsPrepared H0RatioCompatibility H0AffineRatioGluing H0ActualAffineDescent
open scoped Topology ContDiff

/-- The finite quotient divides by actual q0 only; its denominator never vanishes on the target. -/
def localEvenRatio (Q : QuadraticSection) (k : Kind) (w : ℂ) : ℂ :=
  eval Q false k w/QuadraticDifferential.coefficient 0 false k w

theorem local_even_analytic (Q : QuadraticSection) (k : Kind) :
    AnalyticOnNhd ℂ (localEvenRatio Q k) (parameters k) := by
  apply DifferentiableOn.analyticOnNhd _ (parameters k).isOpen
  intro w hw
  have hf := (Q.holomorphic false k w hw).differentiableAt ((parameters k).isOpen.mem_nhds hw)
  have hb := (QuadraticDifferential.coefficient_analytic 0 false k w hw).differentiableAt (by simp)
  exact (hf.div hb (beta_nonzero k w hw)).differentiableWithinAt

/-- Two genuine covariance laws cancel the complex derivative square, including branch centers. -/
theorem local_even_transition (Q : QuadraticSection) (k l : Kind) (w : ℂ)
    (hw : w∈((chart false k).symm.trans (chart false l)).source) :
    localEvenRatio Q l (FrameChange.transition false false k l w)=localEvenRatio Q k w := by
  obtain ⟨hk,hl⟩ := transition_parameters false false k l w hw
  have hf : eval Q false l (FrameChange.transition false false k l w)*
      deriv (FrameChange.transition false false k l) w^2=eval Q false k w :=
    Q.covariance false false k l w hw
  have hb := QuadraticDifferential.coefficient_transition 0 false false k l w hw
  apply (div_eq_div_iff (beta_nonzero l _ hl) (beta_nonzero k w hk)).2
  calc
    _ = eval Q false l (FrameChange.transition false false k l w)*
        (QuadraticDifferential.coefficient 0 false l (FrameChange.transition false false k l w)*
          deriv (FrameChange.transition false false k l) w^2) := by rw [hb]
    _ = (eval Q false l (FrameChange.transition false false k l w)*
          deriv (FrameChange.transition false false k l) w^2)*
        QuadraticDifferential.coefficient 0 false l (FrameChange.transition false false k l w) := by ring
    _ = _ := by rw [hf]

/-- Arbitrary-section invariance is supplied by the actual proved odd-vanishing result. -/
theorem local_even_deck (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    localEvenRatio Q (deckKind k) (deckCoord k w)=localEvenRatio Q k w := by
  have hf := pullback_eval Q false k w hw
  rw [H0OddVanishing.actual_invariant Q] at hf
  dsimp only [localEvenRatio]
  rw [← hf,coefficient_deck 0 false k w hw]

/-- The actual affine cover selects a quotient chart; compatibility proves choice independence. -/
def affineEvenRatio (Q : QuadraticSection) (p : Affine) : ℂ :=
  localEvenRatio Q (chosenKind p) (chart false (chosenKind p) (inclusion false p))

theorem affine_even_in_chart (Q : QuadraticSection) (p : Affine) (k : Kind)
    (hp : inclusion false p∈(chart false k).source) :
    affineEvenRatio Q p=localEvenRatio Q k (chart false k (inclusion false p)) := by
  have hs := chosen_source p
  have h := local_even_transition Q (chosenKind p) k
    (chart false (chosenKind p) (inclusion false p))
    (FrameChange.overlap false false (chosenKind p) k (inclusion false p) hs hp)
  change localEvenRatio Q k (chart false k ((chart false (chosenKind p)).symm
    (chart false (chosenKind p) (inclusion false p))))=affineEvenRatio Q p at h
  rw [(chart false (chosenKind p)).left_inv hs] at h
  exact h.symm

theorem affine_even_parameter (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    affineEvenRatio Q ⟨parameter k w,parameter_on_curve k w hw⟩=localEvenRatio Q k w := by
  let p : Affine := ⟨parameter k w,parameter_on_curve k w hw⟩
  have ht : w∈(chart false k).target := by rw [chart_target];exact hw
  have hs : inclusion false p∈(chart false k).source := by
    rw [← chart_inverse false k w hw]
    exact (chart false k).map_target ht
  have hc : chart false k (inclusion false p)=w := by
    rw [← chart_inverse false k w hw]
    exact (chart false k).right_inv ht
  have h := affine_even_in_chart Q p k hs
  rw [hc] at h
  exact h

theorem affine_even_unique (Q : QuadraticSection) (R : Affine → ℂ)
    (hR : ∀ (k : Kind) (w : ℂ) (hw : w∈parameters k),
      R ⟨parameter k w,parameter_on_curve k w hw⟩=localEvenRatio Q k w) : R=affineEvenRatio Q := by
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
  rw [← he,hR k w hw,affine_even_parameter Q k w hw]

theorem affine_even_deck (Q : QuadraticSection) (p : Affine) :
    affineEvenRatio Q (flip p)=affineEvenRatio Q p := by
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
  rw [affine_even_in_chart Q (flip p) (deckKind k) hs',hc,local_even_deck Q k w hw]
  rfl

theorem affine_even_fiber (Q : QuadraticSection) (p q : Affine)
    (h : projection p=projection q) : affineEvenRatio Q p=affineEvenRatio Q q := by
  rcases fiber_eq_or_flip p q h with rfl | rfl
  · rfl
  · exact affine_even_deck Q q

/-- Regularity uses the actual local formula on an open target; the fallback plays no analytic role. -/
theorem lift_even_eventually (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    (fun z => affineEvenRatio Q (parameterLift k z)) =ᶠ[𝓝 w] localEvenRatio Q k := by
  filter_upwards [(parameters k).isOpen.mem_nhds hw] with z hz
  rw [parameterLift_eq k z hz]
  exact affine_even_parameter Q k z hz

theorem lift_even_differentiable (Q : QuadraticSection) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    DifferentiableAt ℂ (fun z => affineEvenRatio Q (parameterLift k z)) w := by
  exact ((local_even_analytic Q k w hw).differentiableAt).congr_of_eventuallyEq
    (lift_even_eventually Q k w hw)

theorem regular_even_lifts (Q : QuadraticSection) (z : ℂ) (hz : z∉branchValues) :
    ∃ s : ℂ → Affine,(∀ᶠ u in 𝓝 z,projection (s u)=u) ∧
      DifferentiableAt ℂ (fun u => affineEvenRatio Q (s u)) z := by
  obtain ⟨p,hp⟩ := projection_surjective z
  have he : p.val.2^2=z^5-z := by
    have hc : p.val.2^2=projection p^5-projection p := p.property
    rwa [hp] at hc
  have hy : p.val.2≠0 := by
    intro h
    apply polynomial_nonzero z hz
    rw [← he,h]
    norm_num
  let k : Kind := .graph p hy
  have hk : z∈parameters k := by
    change z∈UnbranchedChart.baseDomain p.val.2
    rw [← hp]
    exact UnbranchedChart.center_in_domain _ _ p.property hy
  refine ⟨parameterLift k,?_,lift_even_differentiable Q k z hk⟩
  filter_upwards [(parameters k).isOpen.mem_nhds hk] with u hu
  rw [parameterLift_eq k u hu]
  rfl

/-- Actual zero/root square charts supply the branch-center lifts required by descent. -/
theorem square_even_lifts (Q : QuadraticSection) (r : ℂ) (hr : r∈branchValues) :
    ∃ (b : ℂ → Affine) (delta : ℝ),0<delta ∧
      ContinuousAt (fun w => affineEvenRatio Q (b w)) 0 ∧
      ∀ w : ℂ,‖w‖<delta → projection (b w)=r+w^2 := by
  rcases (mem_branchValues r).mp hr with rfl | hr
  · have h0 : (0 : ℂ)∈parameters .zero := BranchChart.zero_in_domain
    obtain ⟨delta,hd,hball⟩ := Metric.mem_nhds_iff.mp ((parameters .zero).isOpen.mem_nhds h0)
    refine ⟨parameterLift .zero,delta,hd,(lift_even_differentiable Q .zero 0 h0).continuousAt,?_⟩
    intro w hw
    have ht : w∈parameters .zero := hball (by simpa only [Metric.mem_ball,dist_zero_right] using hw)
    rw [parameterLift_eq .zero w ht]
    simp [projection,parameter,BranchChart.parametrization]
  · have h0 : (0 : ℂ)∈parameters (.root r hr) := FiniteBranch.zero_in_domain r hr
    obtain ⟨delta,hd,hball⟩ := Metric.mem_nhds_iff.mp ((parameters (.root r hr)).isOpen.mem_nhds h0)
    refine ⟨parameterLift (.root r hr),delta,hd,
      (lift_even_differentiable Q (.root r hr) 0 h0).continuousAt,?_⟩
    intro w hw
    have ht : w∈parameters (.root r hr) := hball (by simpa only [Metric.mem_ball,dist_zero_right] using hw)
    rw [parameterLift_eq (.root r hr) w ht]
    rfl

/-- The actual finite quotient of an arbitrary primitive section descends to one entire base scalar. -/
theorem unique_entire_even (Q : QuadraticSection) :
    ∃! F : ℂ → ℂ,Differentiable ℂ F ∧
      ∀ p : Affine,F (projection p)=affineEvenRatio Q p := by
  exact H0AffineDescentDevelopment.unique_entire_descent projection projection_surjective
    (affineEvenRatio Q) (affine_even_fiber Q) branchValues
    (regular_even_lifts Q) (square_even_lifts Q)

/-- This entire scalar recovers every genuine first-copy coefficient, including finite centers. -/
theorem entire_coefficient_formula (Q : QuadraticSection) :
    ∃! F : ℂ → ℂ,Differentiable ℂ F ∧
      ∀ (k : Kind) (w : ℂ),w∈parameters k →
        eval Q false k w=F (QuadraticDifferential.X k w)*
          QuadraticDifferential.coefficient 0 false k w := by
  obtain ⟨F,⟨hF,hdesc⟩,hunique⟩ := unique_entire_even Q
  refine ⟨F,⟨hF,?_⟩,?_⟩
  · intro k w hw
    have h := (hdesc ⟨parameter k w,parameter_on_curve k w hw⟩).trans
      (affine_even_parameter Q k w hw)
    change F (QuadraticDifferential.X k w)=localEvenRatio Q k w at h
    rw [h]
    exact (div_eq_iff (beta_nonzero k w hw)).mp rfl
  · intro G hG
    apply hunique G
    refine ⟨hG.1,?_⟩
    intro p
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
    rw [← he,affine_even_parameter Q k w hw]
    exact (eq_div_iff (beta_nonzero k w hw)).2 (hG.2 k w hw).symm

/-- The standard source quotient is the actual power of the finite projection. -/
theorem standard_local_even (n : Fin 3) (k : Kind) (w : ℂ) (hw : w∈parameters k) :
    localEvenRatio (standard n) k w=QuadraticDifferential.X k w^n.val := by
  dsimp only [localEvenRatio]
  rw [standard_eval n false k w hw]
  apply (div_eq_iff (beta_nonzero k w hw)).2
  simp [QuadraticDifferential.coefficient,QuadraticDifferential.weight]

theorem standard_affine_even (n : Fin 3) (p : Affine) :
    affineEvenRatio (standard n) p=projection p^n.val := by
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
  rw [← he,affine_even_parameter (standard n) k w hw,standard_local_even n k w hw]
  rfl

theorem standard_entire_even (n : Fin 3) :
    Differentiable ℂ (fun x : ℂ => x^n.val) ∧
      ∀ p : Affine,projection p^n.val=affineEvenRatio (standard n) p :=
  ⟨differentiable_id.pow n.val,fun p => (standard_affine_even n p).symm⟩

/-- Finite centers and a nonbranch base value retain the nonzero and nonconstant source models. -/
theorem even_source_model :
    affineEvenRatio (standard 0) ⟨(0,0),by norm_num [InfinityChart.curve]⟩=1 ∧
    affineEvenRatio (standard 1) ⟨(0,0),by norm_num [InfinityChart.curve]⟩=0 ∧
    ∃ p : Affine,projection p=2 ∧
      affineEvenRatio (standard 1) p=2 ∧ affineEvenRatio (standard 2) p=4 := by
  obtain ⟨p,hp⟩ := projection_surjective 2
  refine ⟨?_,?_,p,hp,?_,?_⟩
  · rw [standard_affine_even]
    norm_num
  · rw [standard_affine_even]
    norm_num [projection]
  · rw [standard_affine_even,hp]
    norm_num
  · rw [standard_affine_even,hp]
    norm_num
end Bolza.H0EvenAffineDescent

run_cmd do
  for n in [``Bolza.H0EvenAffineDescent.localEvenRatio,
      ``Bolza.H0EvenAffineDescent.local_even_analytic,
      ``Bolza.H0EvenAffineDescent.local_even_transition,
      ``Bolza.H0EvenAffineDescent.local_even_deck,
      ``Bolza.H0EvenAffineDescent.affineEvenRatio,
      ``Bolza.H0EvenAffineDescent.affine_even_in_chart,
      ``Bolza.H0EvenAffineDescent.affine_even_parameter,
      ``Bolza.H0EvenAffineDescent.affine_even_unique,
      ``Bolza.H0EvenAffineDescent.affine_even_deck,
      ``Bolza.H0EvenAffineDescent.affine_even_fiber,
      ``Bolza.H0EvenAffineDescent.lift_even_eventually,
      ``Bolza.H0EvenAffineDescent.lift_even_differentiable,
      ``Bolza.H0EvenAffineDescent.regular_even_lifts,
      ``Bolza.H0EvenAffineDescent.square_even_lifts,
      ``Bolza.H0EvenAffineDescent.unique_entire_even,
      ``Bolza.H0EvenAffineDescent.entire_coefficient_formula,
      ``Bolza.H0EvenAffineDescent.standard_local_even,
      ``Bolza.H0EvenAffineDescent.standard_affine_even,
      ``Bolza.H0EvenAffineDescent.standard_entire_even,
      ``Bolza.H0EvenAffineDescent.even_source_model,
      ``Bolza.H0AffineDescentDevelopment.continuousAt_square_factor,
      ``Bolza.H0AffineDescentDevelopment.entire_of_square_charts,
      ``Bolza.H0AffineDescentDevelopment.unique_entire_descent,
      ``Bolza.H0AffineDescentDevelopment.square_model,
      ``Bolza.H0OddVanishing.actual_invariant,
      ``Bolza.H0RatioCompatibility.beta_nonzero,
      ``Bolza.H0AffineRatioGluing.chosenKind,
      ``Bolza.H0AffineRatioGluing.chosen_source,
      ``Bolza.H0ActualAffineDescent.projection,
      ``Bolza.H0ActualAffineDescent.projection_surjective,
      ``Bolza.H0ActualAffineDescent.fiber_eq_or_flip,
      ``Bolza.H0ActualAffineDescent.branchValues,
      ``Bolza.H0ActualAffineDescent.mem_branchValues,
      ``Bolza.H0ActualAffineDescent.polynomial_nonzero,
      ``Bolza.H0ActualAffineDescent.parameterLift,
      ``Bolza.H0ActualAffineDescent.parameterLift_eq,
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
      ``Bolza.H0QuadraticSectionsPrepared.section_ext] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0EvenAffineDescent.localEvenRatio
#print axioms Bolza.H0EvenAffineDescent.localEvenRatio
#print Bolza.H0EvenAffineDescent.local_even_analytic
#print axioms Bolza.H0EvenAffineDescent.local_even_analytic
#print Bolza.H0EvenAffineDescent.local_even_transition
#print axioms Bolza.H0EvenAffineDescent.local_even_transition
#print Bolza.H0EvenAffineDescent.local_even_deck
#print axioms Bolza.H0EvenAffineDescent.local_even_deck
#print Bolza.H0EvenAffineDescent.affineEvenRatio
#print axioms Bolza.H0EvenAffineDescent.affineEvenRatio
#print Bolza.H0EvenAffineDescent.affine_even_in_chart
#print axioms Bolza.H0EvenAffineDescent.affine_even_in_chart
#print Bolza.H0EvenAffineDescent.affine_even_parameter
#print axioms Bolza.H0EvenAffineDescent.affine_even_parameter
#print Bolza.H0EvenAffineDescent.affine_even_unique
#print axioms Bolza.H0EvenAffineDescent.affine_even_unique
#print Bolza.H0EvenAffineDescent.affine_even_deck
#print axioms Bolza.H0EvenAffineDescent.affine_even_deck
#print Bolza.H0EvenAffineDescent.affine_even_fiber
#print axioms Bolza.H0EvenAffineDescent.affine_even_fiber
#print Bolza.H0EvenAffineDescent.lift_even_eventually
#print axioms Bolza.H0EvenAffineDescent.lift_even_eventually
#print Bolza.H0EvenAffineDescent.lift_even_differentiable
#print axioms Bolza.H0EvenAffineDescent.lift_even_differentiable
#print Bolza.H0EvenAffineDescent.regular_even_lifts
#print axioms Bolza.H0EvenAffineDescent.regular_even_lifts
#print Bolza.H0EvenAffineDescent.square_even_lifts
#print axioms Bolza.H0EvenAffineDescent.square_even_lifts
#print Bolza.H0EvenAffineDescent.unique_entire_even
#print axioms Bolza.H0EvenAffineDescent.unique_entire_even
#print Bolza.H0EvenAffineDescent.entire_coefficient_formula
#print axioms Bolza.H0EvenAffineDescent.entire_coefficient_formula
#print Bolza.H0EvenAffineDescent.standard_local_even
#print axioms Bolza.H0EvenAffineDescent.standard_local_even
#print Bolza.H0EvenAffineDescent.standard_affine_even
#print axioms Bolza.H0EvenAffineDescent.standard_affine_even
#print Bolza.H0EvenAffineDescent.standard_entire_even
#print axioms Bolza.H0EvenAffineDescent.standard_entire_even
#print Bolza.H0EvenAffineDescent.even_source_model
#print axioms Bolza.H0EvenAffineDescent.even_source_model
#print Bolza.H0AffineDescentDevelopment.continuousAt_square_factor
#print axioms Bolza.H0AffineDescentDevelopment.continuousAt_square_factor
#print Bolza.H0AffineDescentDevelopment.entire_of_square_charts
#print axioms Bolza.H0AffineDescentDevelopment.entire_of_square_charts
#print Bolza.H0AffineDescentDevelopment.unique_entire_descent
#print axioms Bolza.H0AffineDescentDevelopment.unique_entire_descent
#print Bolza.H0AffineDescentDevelopment.square_model
#print axioms Bolza.H0AffineDescentDevelopment.square_model
#print Bolza.H0OddVanishing.actual_invariant
#print axioms Bolza.H0OddVanishing.actual_invariant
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
#print Bolza.H0ActualAffineDescent.fiber_eq_or_flip
#print axioms Bolza.H0ActualAffineDescent.fiber_eq_or_flip
#print Bolza.H0ActualAffineDescent.branchValues
#print axioms Bolza.H0ActualAffineDescent.branchValues
#print Bolza.H0ActualAffineDescent.mem_branchValues
#print axioms Bolza.H0ActualAffineDescent.mem_branchValues
#print Bolza.H0ActualAffineDescent.polynomial_nonzero
#print axioms Bolza.H0ActualAffineDescent.polynomial_nonzero
#print Bolza.H0ActualAffineDescent.parameterLift
#print axioms Bolza.H0ActualAffineDescent.parameterLift
#print Bolza.H0ActualAffineDescent.parameterLift_eq
#print axioms Bolza.H0ActualAffineDescent.parameterLift_eq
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
