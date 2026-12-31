/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.GlobalReciprocal
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0QuadraticSectionsPrepared
open Complex Topology GluedCurve CurveAtlas GlobalReciprocal
open scoped ContDiff

/-- The actual involution preserves branch kinds and changes the graph sheet. -/
def deckKind : Kind → Kind
  | .zero => .zero
  | .root r hr => .root r hr
  | .graph p hp => .graph (GlobalReciprocal.flip p) (by change -p.val.2≠0; exact neg_ne_zero.mpr hp)

def deckCoord : Kind → ℂ → ℂ
  | .zero => fun w => -w
  | .root _ _ => fun w => -w
  | .graph _ _ => id

def deckSign : Kind → ℂ
  | .zero => -1
  | .root _ _ => -1
  | .graph _ _ => 1

theorem deck_parameters (k : Kind) (w : ℂ) (hw : w∈parameters k) :
    deckCoord k w∈parameters (deckKind k) := by
  cases k with
  | zero => simpa [deckCoord,deckKind,parameters,BranchChart.parameterDomain,neg_sq] using hw
  | root r hr => simpa [deckCoord,deckKind,parameters,FiniteBranch.parameterDomain,neg_sq] using hw
  | graph p hp =>
    simpa [deckCoord,deckKind,parameters,UnbranchedChart.baseDomain,GlobalReciprocal.flip,neg_sq] using hw

theorem deck_parameter (k : Kind) (w : ℂ) :
    parameter (deckKind k) (deckCoord k w)=((parameter k w).1,-(parameter k w).2) := by
  cases k with
  | zero => simpa [deckKind,deckCoord,parameter] using BranchChart.parameter_deck w
  | root r hr => simpa [deckKind,deckCoord,parameter] using FiniteBranch.parameter_deck r w
  | graph p hp =>
    simp [deckKind,deckCoord,parameter,GlobalReciprocal.flip,UnbranchedChart.parametrization,
      UnbranchedChart.unitRoot,neg_sq]

theorem deck_point (i : Bool) (k : Kind) (w : ℂ) (hw : w∈parameters k) :
    hyperelliptic ((chart i k).symm w)=
      (chart i (deckKind k)).symm (deckCoord k w) := by
  rw [chart_inverse i k w hw,square_restriction,
    chart_inverse i (deckKind k) (deckCoord k w) (deck_parameters k w hw)]
  congr 1
  apply Subtype.ext
  exact (deck_parameter k w).symm

theorem deckKind_twice (k : Kind) : deckKind (deckKind k)=k := by
  cases k <;> simp [deckKind,GlobalReciprocal.flip_flip]

theorem deckCoord_twice (k : Kind) (w : ℂ) :
    deckCoord (deckKind k) (deckCoord k w)=w := by
  cases k <;> simp [deckKind,deckCoord]

theorem deckSign_square (k : Kind) : deckSign k ^ 2=1 := by
  cases k <;> norm_num [deckSign]

theorem deckCoord_hasDerivAt (k : Kind) (w : ℂ) :
    HasDerivAt (deckCoord k) (deckSign k) w := by
  cases k with
  | zero => simpa [deckCoord,deckSign] using (hasDerivAt_id w).fun_neg
  | root r hr => simpa [deckCoord,deckSign] using (hasDerivAt_id w).fun_neg
  | graph p hp => simpa [deckCoord,deckSign] using hasDerivAt_id w

theorem transition_parameters (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w∈((chart i k).symm.trans (chart j l)).source) :
    w∈parameters k ∧ FrameChange.transition i j k l w∈parameters l := by
  constructor
  · have h := hw.1
    change w∈(chart i k).target at h
    rwa [chart_target] at h
  · have h := (chart j l).map_source hw.2
    rwa [chart_target] at h

theorem deck_overlap (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w∈((chart i k).symm.trans (chart j l)).source) :
    deckCoord k w∈((chart i (deckKind k)).symm.trans (chart j (deckKind l))).source := by
  obtain ⟨hk,hl⟩ := transition_parameters i j k l w hw
  have hi := deck_point i k w hk
  have hj := deck_point j l (FrameChange.transition i j k l w) hl
  have hsame : (chart j l).symm (FrameChange.transition i j k l w)=(chart i k).symm w :=
    (chart j l).left_inv hw.2
  refine ⟨?_,?_⟩
  · change deckCoord k w∈(chart i (deckKind k)).target
    rw [chart_target]
    exact deck_parameters k w hk
  · change (chart i (deckKind k)).symm (deckCoord k w)∈(chart j (deckKind l)).source
    rw [← hi,← hsame,hj]
    exact (chart j (deckKind l)).map_target (by
      rw [chart_target]
      exact deck_parameters l _ hl)

theorem deck_transition (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w∈((chart i k).symm.trans (chart j l)).source) :
    FrameChange.transition i j (deckKind k) (deckKind l) (deckCoord k w)=
      deckCoord l (FrameChange.transition i j k l w) := by
  obtain ⟨hk,hl⟩ := transition_parameters i j k l w hw
  have hsame : (chart j l).symm (FrameChange.transition i j k l w)=(chart i k).symm w :=
    (chart j l).left_inv hw.2
  change chart j (deckKind l) ((chart i (deckKind k)).symm (deckCoord k w))=_
  rw [← deck_point i k w hk,← hsame,deck_point j l _ hl]
  exact (chart j (deckKind l)).right_inv (by
    rw [chart_target]
    exact deck_parameters l _ hl)

theorem transition_differentiable (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w∈((chart i k).symm.trans (chart j l)).source) :
    DifferentiableAt ℂ (FrameChange.transition i j k l) w :=
  (((AnalyticAtlas.transition_analytic i j k l).differentiableOn (by simp)) w hw).differentiableAt
    (((chart i k).symm.trans (chart j l)).open_source.mem_nhds hw)

/-- The derivative-square identity is derived on actual overlaps by the chain rule. -/
theorem deck_transition_deriv_square (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w∈((chart i k).symm.trans (chart j l)).source) :
    deriv (FrameChange.transition i j (deckKind k) (deckKind l)) (deckCoord k w)^2=
      deriv (FrameChange.transition i j k l) w^2 := by
  let T := FrameChange.transition i j k l
  let D := FrameChange.transition i j (deckKind k) (deckKind l)
  have hT := transition_differentiable i j k l w hw
  have hD := transition_differentiable i j (deckKind k) (deckKind l) (deckCoord k w)
    (deck_overlap i j k l w hw)
  have he : (fun z => D (deckCoord k z)) =ᶠ[𝓝 w] (fun z => deckCoord l (T z)) := by
    filter_upwards [((chart i k).symm.trans (chart j l)).open_source.mem_nhds hw] with z hz
    exact deck_transition i j k l z hz
  have hleft := hD.hasDerivAt.comp w (deckCoord_hasDerivAt k w)
  have hright := (deckCoord_hasDerivAt l (T w)).comp w hT.hasDerivAt
  have hchain := hleft.unique (hright.congr_of_eventuallyEq he)
  have hs := congrArg (fun z : ℂ => z^2) hchain
  simpa only [mul_pow,deckSign_square,mul_one,one_mul] using hs

/-- The ambient extension is determined by the stored on-target values. -/
def extend (c : ∀ (i : Bool) (k : Kind),parameters k → ℂ)
    (i : Bool) (k : Kind) (w : ℂ) : ℂ := by
  classical
  exact if hw : w∈parameters k then c i k ⟨w,hw⟩ else 0

/-- Primitive section data: no dimension, span, deck invariance or correctness premise. -/
structure QuadraticSection where
  coefficients : ∀ (i : Bool) (k : Kind),parameters k → ℂ
  holomorphic : ∀ (i : Bool) (k : Kind),DifferentiableOn ℂ (extend coefficients i k) (parameters k)
  covariance : ∀ (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w∈((chart i k).symm.trans (chart j l)).source),
    extend coefficients j l (FrameChange.transition i j k l w)*
      deriv (FrameChange.transition i j k l) w^2=extend coefficients i k w

def eval (Q : QuadraticSection) (i : Bool) (k : Kind) (w : ℂ) : ℂ :=
  extend Q.coefficients i k w

@[ext] theorem section_ext (Q R : QuadraticSection)
    (h : Q.coefficients=R.coefficients) : Q=R := by
  cases Q
  cases R
  cases h
  rfl

def pullbackCoefficients (c : ∀ (i : Bool) (k : Kind),parameters k → ℂ) :
    ∀ (i : Bool) (k : Kind),parameters k → ℂ :=
  fun i k w => c i (deckKind k) ⟨deckCoord k w.val,deck_parameters k w.val w.property⟩

theorem pullbackCoefficients_eval
    (c : ∀ (i : Bool) (k : Kind),parameters k → ℂ) (i : Bool) (k : Kind)
    (w : ℂ) (hw : w∈parameters k) :
    extend (pullbackCoefficients c) i k w=extend c i (deckKind k) (deckCoord k w) := by
  simp only [extend,dif_pos hw,dif_pos (deck_parameters k w hw),pullbackCoefficients]

/-- Pullback by the actual signed chart permutation; the derivative square is one. -/
def pullback (Q : QuadraticSection) : QuadraticSection where
  coefficients := pullbackCoefficients Q.coefficients
  holomorphic := by
    intro i k w hw
    have hd := ((Q.holomorphic i (deckKind k) (deckCoord k w) (deck_parameters k w hw)).differentiableAt
      ((parameters (deckKind k)).isOpen.mem_nhds (deck_parameters k w hw))).comp w
        (deckCoord_hasDerivAt k w).differentiableAt
    have he : extend (pullbackCoefficients Q.coefficients) i k =ᶠ[𝓝 w]
        (fun z => extend Q.coefficients i (deckKind k) (deckCoord k z)) := by
      filter_upwards [(parameters k).isOpen.mem_nhds hw] with z hz
      exact pullbackCoefficients_eval Q.coefficients i k z hz
    exact (hd.congr_of_eventuallyEq he).differentiableWithinAt
  covariance := by
    intro i j k l w hw
    obtain ⟨hk,hl⟩ := transition_parameters i j k l w hw
    rw [pullbackCoefficients_eval Q.coefficients j l _ hl,
      pullbackCoefficients_eval Q.coefficients i k _ hk]
    simpa only [deck_transition i j k l w hw,deck_transition_deriv_square i j k l w hw] using
      Q.covariance i j (deckKind k) (deckKind l) (deckCoord k w) (deck_overlap i j k l w hw)

theorem pullback_eval (Q : QuadraticSection) (i : Bool) (k : Kind)
    (w : ℂ) (hw : w∈parameters k) :
    eval (pullback Q) i k w=eval Q i (deckKind k) (deckCoord k w) :=
  pullbackCoefficients_eval Q.coefficients i k w hw

theorem pullback_twice (Q : QuadraticSection) : pullback (pullback Q)=Q := by
  apply section_ext
  funext i k w
  have he : eval (pullback (pullback Q)) i k w.val=eval Q i k w.val := by
    rw [pullback_eval (pullback Q) i k w.val w.property,
      pullback_eval Q i (deckKind k) (deckCoord k w.val) (deck_parameters k w.val w.property),
      deckKind_twice,deckCoord_twice]
  simpa only [eval,extend,dif_pos w.property] using he

def combineCoefficients (a b : ℂ)
    (c d : ∀ (i : Bool) (k : Kind),parameters k → ℂ) :
    ∀ (i : Bool) (k : Kind),parameters k → ℂ :=
  fun i k w => a*c i k w+b*d i k w

theorem combineCoefficients_eval (a b : ℂ)
    (c d : ∀ (i : Bool) (k : Kind),parameters k → ℂ) (i : Bool) (k : Kind) (w : ℂ) :
    extend (combineCoefficients a b c d) i k w=a*extend c i k w+b*extend d i k w := by
  by_cases hw : w∈parameters k <;> simp [extend,combineCoefficients,hw]

def combine (a : ℂ) (Q : QuadraticSection) (b : ℂ) (R : QuadraticSection) : QuadraticSection where
  coefficients := combineCoefficients a b Q.coefficients R.coefficients
  holomorphic := by
    intro i k
    have h := ((Q.holomorphic i k).const_mul a).add ((R.holomorphic i k).const_mul b)
    exact h.congr (fun w _hw => combineCoefficients_eval a b Q.coefficients R.coefficients i k w)
  covariance := by
    intro i j k l w hw
    rw [combineCoefficients_eval,combineCoefficients_eval]
    calc
      _ = a*(extend Q.coefficients j l (FrameChange.transition i j k l w)*
          deriv (FrameChange.transition i j k l) w^2)+
        b*(extend R.coefficients j l (FrameChange.transition i j k l w)*
          deriv (FrameChange.transition i j k l) w^2) := by ring
      _ = _ := by rw [Q.covariance i j k l w hw,R.covariance i j k l w hw]

theorem combine_eval (a : ℂ) (Q : QuadraticSection) (b : ℂ) (R : QuadraticSection)
    (i : Bool) (k : Kind) (w : ℂ) :
    eval (combine a Q b R) i k w=a*eval Q i k w+b*eval R i k w :=
  combineCoefficients_eval a b Q.coefficients R.coefficients i k w

def evenPart (Q : QuadraticSection) : QuadraticSection := combine (1/2) Q (1/2) (pullback Q)
def oddPart (Q : QuadraticSection) : QuadraticSection := combine (1/2) Q (-1/2) (pullback Q)

theorem even_deck (Q : QuadraticSection) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    eval (evenPart Q) i (deckKind k) (deckCoord k w)=eval (evenPart Q) i k w := by
  simp only [evenPart,combine_eval,
    pullback_eval Q i (deckKind k) (deckCoord k w) (deck_parameters k w hw),
    pullback_eval Q i k w hw,deckKind_twice,deckCoord_twice]
  ring

theorem odd_deck (Q : QuadraticSection) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    eval (oddPart Q) i (deckKind k) (deckCoord k w)=-eval (oddPart Q) i k w := by
  simp only [oddPart,combine_eval,
    pullback_eval Q i (deckKind k) (deckCoord k w) (deck_parameters k w hw),
    pullback_eval Q i k w hw,deckKind_twice,deckCoord_twice]
  ring

theorem decompose_eval (Q : QuadraticSection) (i : Bool) (k : Kind) (w : ℂ) :
    eval (evenPart Q) i k w+eval (oddPart Q) i k w=eval Q i k w := by
  simp only [evenPart,oddPart,combine_eval]
  ring

theorem odd_zero_chart (Q : QuadraticSection) (i : Bool) (w : ℂ)
    (hw : w∈parameters .zero) :
    eval (oddPart Q) i .zero (-w)=-eval (oddPart Q) i .zero w := by
  simpa only [deckKind,deckCoord] using odd_deck Q i .zero w hw

theorem odd_root_chart (Q : QuadraticSection) (i : Bool) (r : ℂ) (hr : r^4=1)
    (w : ℂ) (hw : w∈parameters (.root r hr)) :
    eval (oddPart Q) i (.root r hr) (-w)=-eval (oddPart Q) i (.root r hr) w := by
  simpa only [deckKind,deckCoord] using odd_deck Q i (.root r hr) w hw

/-- The already constructed q_n is a nonvacuous source for the primitive section model. -/
def standard (n : Fin 3) : QuadraticSection where
  coefficients := fun i k w => QuadraticDifferential.coefficient n i k w.val
  holomorphic := by
    intro i k w hw
    have h := (QuadraticDifferential.coefficient_analytic n i k w hw).differentiableAt (by simp)
    have he : extend (fun i k w => QuadraticDifferential.coefficient n i k w.val) i k =ᶠ[𝓝 w]
        QuadraticDifferential.coefficient n i k := by
      filter_upwards [(parameters k).isOpen.mem_nhds hw] with z hz
      unfold extend
      split
      · rfl
      · rename_i hnot
        exact False.elim (hnot hz)
    exact (h.congr_of_eventuallyEq he).differentiableWithinAt
  covariance := by
    intro i j k l w hw
    obtain ⟨hk,hl⟩ := transition_parameters i j k l w hw
    simpa only [extend,dif_pos hk,dif_pos hl] using
      QuadraticDifferential.coefficient_transition n i j k l w hw

theorem standard_eval (n : Fin 3) (i : Bool) (k : Kind) (w : ℂ) (hw : w∈parameters k) :
    eval (standard n) i k w=QuadraticDifferential.coefficient n i k w := by
  simp [eval,standard,extend,hw]

/-- Invariance of the explicit fields is derived separately from arbitrary section pullback. -/
theorem coefficient_deck (n : Fin 3) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈parameters k) :
    QuadraticDifferential.coefficient n i (deckKind k) (deckCoord k w)=
      QuadraticDifferential.coefficient n i k w := by
  cases k with
  | zero =>
    simp only [deckKind,deckCoord,QuadraticDifferential.coefficient]
    rw [QuadraticDifferential.alpha_zero (-w) (deck_parameters .zero w hw),
      QuadraticDifferential.alpha_zero w hw]
    simp [QuadraticDifferential.X,parameter,BranchChart.parametrization,neg_sq]
  | root r hr =>
    simp only [deckKind,deckCoord,QuadraticDifferential.coefficient]
    rw [QuadraticDifferential.alpha_root r hr (-w) (deck_parameters (.root r hr) w hw),
      QuadraticDifferential.alpha_root r hr w hw]
    simp [QuadraticDifferential.X,parameter,FiniteBranch.parametrization,neg_sq]
  | graph p hp =>
    have hflip : (GlobalReciprocal.flip p).val.2≠0 := by change -p.val.2≠0; exact neg_ne_zero.mpr hp
    have hwflip : w∈parameters (.graph (GlobalReciprocal.flip p) hflip) := deck_parameters (.graph p hp) w hw
    change QuadraticDifferential.coefficient n i (.graph (GlobalReciprocal.flip p) hflip) w=
      QuadraticDifferential.coefficient n i (.graph p hp) w
    simp only [QuadraticDifferential.coefficient]
    rw [QuadraticDifferential.alpha_graph (GlobalReciprocal.flip p) hflip w hwflip,
      QuadraticDifferential.alpha_graph p hp w hw]
    simp [QuadraticDifferential.X,parameter,UnbranchedChart.parametrization,GlobalReciprocal.flip,
      UnbranchedChart.unitRoot,neg_sq,div_pow]

theorem standard_invariant (n : Fin 3) : pullback (standard n)=standard n := by
  apply section_ext
  funext i k w
  change QuadraticDifferential.coefficient n i (deckKind k) (deckCoord k w.val)=
    QuadraticDifferential.coefficient n i k w.val
  exact coefficient_deck n i k w.val w.property

theorem genuine_branch_model :
    eval (standard 0) false .zero 0=-4 ∧ eval (standard 2) true .zero 0=4 ∧
      eval (pullback (standard 0)) false .zero 0=-4 ∧
      eval (oddPart (standard 0)) false .zero 0=0 := by
  have hz := BranchChart.zero_in_domain
  have h0 : eval (standard 0) false .zero 0=-4 := by
    rw [standard_eval 0 false .zero 0 hz]
    exact QuadraticDifferential.branch_models.1
  have h2 : eval (standard 2) true .zero 0=4 := by
    rw [standard_eval 2 true .zero 0 hz]
    exact QuadraticDifferential.branch_models.2.2.1
  have hp : eval (pullback (standard 0)) false .zero 0=-4 := by
    rw [pullback_eval (standard 0) false .zero 0 hz]
    simpa only [deckKind,deckCoord,neg_zero] using h0
  refine ⟨h0,h2,hp,?_⟩
  rw [oddPart,combine_eval,h0,hp]
  norm_num
end Bolza.H0QuadraticSectionsPrepared

run_cmd do
  for n in [
      ``Bolza.H0QuadraticSectionsPrepared.deckKind,
      ``Bolza.H0QuadraticSectionsPrepared.deckCoord,
      ``Bolza.H0QuadraticSectionsPrepared.deckSign,
      ``Bolza.H0QuadraticSectionsPrepared.deck_parameters,
      ``Bolza.H0QuadraticSectionsPrepared.deck_parameter,
      ``Bolza.H0QuadraticSectionsPrepared.deck_point,
      ``Bolza.H0QuadraticSectionsPrepared.deckKind_twice,
      ``Bolza.H0QuadraticSectionsPrepared.deckCoord_twice,
      ``Bolza.H0QuadraticSectionsPrepared.deckSign_square,
      ``Bolza.H0QuadraticSectionsPrepared.deckCoord_hasDerivAt,
      ``Bolza.H0QuadraticSectionsPrepared.transition_parameters,
      ``Bolza.H0QuadraticSectionsPrepared.deck_overlap,
      ``Bolza.H0QuadraticSectionsPrepared.deck_transition,
      ``Bolza.H0QuadraticSectionsPrepared.transition_differentiable,
      ``Bolza.H0QuadraticSectionsPrepared.deck_transition_deriv_square,
      ``Bolza.H0QuadraticSectionsPrepared.extend,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.H0QuadraticSectionsPrepared.eval,
      ``Bolza.H0QuadraticSectionsPrepared.section_ext,
      ``Bolza.H0QuadraticSectionsPrepared.pullbackCoefficients,
      ``Bolza.H0QuadraticSectionsPrepared.pullbackCoefficients_eval,
      ``Bolza.H0QuadraticSectionsPrepared.pullback,
      ``Bolza.H0QuadraticSectionsPrepared.pullback_eval,
      ``Bolza.H0QuadraticSectionsPrepared.pullback_twice,
      ``Bolza.H0QuadraticSectionsPrepared.combineCoefficients,
      ``Bolza.H0QuadraticSectionsPrepared.combineCoefficients_eval,
      ``Bolza.H0QuadraticSectionsPrepared.combine,
      ``Bolza.H0QuadraticSectionsPrepared.combine_eval,
      ``Bolza.H0QuadraticSectionsPrepared.evenPart,
      ``Bolza.H0QuadraticSectionsPrepared.oddPart,
      ``Bolza.H0QuadraticSectionsPrepared.even_deck,
      ``Bolza.H0QuadraticSectionsPrepared.odd_deck,
      ``Bolza.H0QuadraticSectionsPrepared.decompose_eval,
      ``Bolza.H0QuadraticSectionsPrepared.odd_zero_chart,
      ``Bolza.H0QuadraticSectionsPrepared.odd_root_chart,
      ``Bolza.H0QuadraticSectionsPrepared.standard,
      ``Bolza.H0QuadraticSectionsPrepared.standard_eval,
      ``Bolza.H0QuadraticSectionsPrepared.coefficient_deck,
      ``Bolza.H0QuadraticSectionsPrepared.standard_invariant,
      ``Bolza.H0QuadraticSectionsPrepared.genuine_branch_model] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0QuadraticSectionsPrepared.deckKind
#print axioms Bolza.H0QuadraticSectionsPrepared.deckKind
#print Bolza.H0QuadraticSectionsPrepared.deckCoord
#print axioms Bolza.H0QuadraticSectionsPrepared.deckCoord
#print Bolza.H0QuadraticSectionsPrepared.deckSign
#print axioms Bolza.H0QuadraticSectionsPrepared.deckSign
#print Bolza.H0QuadraticSectionsPrepared.deck_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_parameters
#print Bolza.H0QuadraticSectionsPrepared.deck_parameter
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_parameter
#print Bolza.H0QuadraticSectionsPrepared.deck_point
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_point
#print Bolza.H0QuadraticSectionsPrepared.deckKind_twice
#print axioms Bolza.H0QuadraticSectionsPrepared.deckKind_twice
#print Bolza.H0QuadraticSectionsPrepared.deckCoord_twice
#print axioms Bolza.H0QuadraticSectionsPrepared.deckCoord_twice
#print Bolza.H0QuadraticSectionsPrepared.deckSign_square
#print axioms Bolza.H0QuadraticSectionsPrepared.deckSign_square
#print Bolza.H0QuadraticSectionsPrepared.deckCoord_hasDerivAt
#print axioms Bolza.H0QuadraticSectionsPrepared.deckCoord_hasDerivAt
#print Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print axioms Bolza.H0QuadraticSectionsPrepared.transition_parameters
#print Bolza.H0QuadraticSectionsPrepared.deck_overlap
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_overlap
#print Bolza.H0QuadraticSectionsPrepared.deck_transition
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_transition
#print Bolza.H0QuadraticSectionsPrepared.transition_differentiable
#print axioms Bolza.H0QuadraticSectionsPrepared.transition_differentiable
#print Bolza.H0QuadraticSectionsPrepared.deck_transition_deriv_square
#print axioms Bolza.H0QuadraticSectionsPrepared.deck_transition_deriv_square
#print Bolza.H0QuadraticSectionsPrepared.extend
#print axioms Bolza.H0QuadraticSectionsPrepared.extend
#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print Bolza.H0QuadraticSectionsPrepared.eval
#print axioms Bolza.H0QuadraticSectionsPrepared.eval
#print Bolza.H0QuadraticSectionsPrepared.section_ext
#print axioms Bolza.H0QuadraticSectionsPrepared.section_ext
#print Bolza.H0QuadraticSectionsPrepared.pullbackCoefficients
#print axioms Bolza.H0QuadraticSectionsPrepared.pullbackCoefficients
#print Bolza.H0QuadraticSectionsPrepared.pullbackCoefficients_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.pullbackCoefficients_eval
#print Bolza.H0QuadraticSectionsPrepared.pullback
#print axioms Bolza.H0QuadraticSectionsPrepared.pullback
#print Bolza.H0QuadraticSectionsPrepared.pullback_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.pullback_eval
#print Bolza.H0QuadraticSectionsPrepared.pullback_twice
#print axioms Bolza.H0QuadraticSectionsPrepared.pullback_twice
#print Bolza.H0QuadraticSectionsPrepared.combineCoefficients
#print axioms Bolza.H0QuadraticSectionsPrepared.combineCoefficients
#print Bolza.H0QuadraticSectionsPrepared.combineCoefficients_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.combineCoefficients_eval
#print Bolza.H0QuadraticSectionsPrepared.combine
#print axioms Bolza.H0QuadraticSectionsPrepared.combine
#print Bolza.H0QuadraticSectionsPrepared.combine_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.combine_eval
#print Bolza.H0QuadraticSectionsPrepared.evenPart
#print axioms Bolza.H0QuadraticSectionsPrepared.evenPart
#print Bolza.H0QuadraticSectionsPrepared.oddPart
#print axioms Bolza.H0QuadraticSectionsPrepared.oddPart
#print Bolza.H0QuadraticSectionsPrepared.even_deck
#print axioms Bolza.H0QuadraticSectionsPrepared.even_deck
#print Bolza.H0QuadraticSectionsPrepared.odd_deck
#print axioms Bolza.H0QuadraticSectionsPrepared.odd_deck
#print Bolza.H0QuadraticSectionsPrepared.decompose_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.decompose_eval
#print Bolza.H0QuadraticSectionsPrepared.odd_zero_chart
#print axioms Bolza.H0QuadraticSectionsPrepared.odd_zero_chart
#print Bolza.H0QuadraticSectionsPrepared.odd_root_chart
#print axioms Bolza.H0QuadraticSectionsPrepared.odd_root_chart
#print Bolza.H0QuadraticSectionsPrepared.standard
#print axioms Bolza.H0QuadraticSectionsPrepared.standard
#print Bolza.H0QuadraticSectionsPrepared.standard_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.standard_eval
#print Bolza.H0QuadraticSectionsPrepared.coefficient_deck
#print axioms Bolza.H0QuadraticSectionsPrepared.coefficient_deck
#print Bolza.H0QuadraticSectionsPrepared.standard_invariant
#print axioms Bolza.H0QuadraticSectionsPrepared.standard_invariant
#print Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
#print axioms Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
