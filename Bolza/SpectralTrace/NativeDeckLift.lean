/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeDeckLiftInvariantAction
public import Bolza.SpectralTrace.NativeDeckLiftUniqueness
public import Bolza.SpectralTrace.NativeDeckLiftCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

/-! The ordinary degree-48 fiber identifies the geometric lifts of the native maps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLift

open Set Topology GluedCurve GeneratorTransport
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient branchValues)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient centralTurn)
open BolzaTriangleGeometryIndex (deckQuotient_card)
open BolzaTriangleGeometryDeckAction (curveDeckAction curveDeckAction_injective)
open BolzaTriangleGeometryInvariant (curveInvariant)
open BolzaTriangleGeometryInvariantDegree (CurveFiber curveInvariant_ordinary_degree)
open NativeDeckLiftRegularLocus (ordinaryLocus)
open NativeDeckLiftInvariantAction (curveDeckAction_preserves_invariant)
open NativeDeckLiftUniqueness (eq_of_preserving_curveInvariant)
open NativeDeckLiftInvariance (generator_curveInvariant)
open NativeDeckLiftCyclic (exists_quarter_lift)

variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))

theorem curveFiber_point_ordinary {t : ℂ} (h0 : t ≠ 0) (h1 : t ≠ 1) (p : CurveFiber t) :
    p.val ∈ ordinaryLocus := by
  change curveInvariant p.val ∈ branchValuesᶜ
  rw [p.property]
  rintro (h | h | h)
  · exact h0 (OnePoint.coe_eq_coe.mp h)
  · exact h1 (OnePoint.coe_eq_coe.mp h)
  · exact OnePoint.coe_ne_infty _ h

theorem exists_deck_at_ordinary_fiber {t : ℂ} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (p y : CurveFiber t) : ∃ a : deckQuotient, curveDeckAction B a p.val = y.val := by
  let f : deckQuotient → CurveFiber t := fun a => ⟨curveDeckAction B a p.val,
    (congrFun (curveDeckAction_preserves_invariant B a) p.val).trans p.property⟩
  have hi : Function.Injective f := by
    intro a b he
    have huv := eq_of_preserving_curveInvariant B (curveDeckAction B a).continuous
      (curveDeckAction B b).continuous (curveDeckAction_preserves_invariant B a)
      (curveDeckAction_preserves_invariant B b) (curveFiber_point_ordinary h0 h1 p)
      (congrArg Subtype.val he)
    exact curveDeckAction_injective B (Homeomorph.ext (congrFun huv))
  have hc := curveInvariant_ordinary_degree t h0 h1
  letI : Finite (CurveFiber t) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have hs : Function.Surjective f := (hi.bijective_of_nat_card_le (by simp only [hc, deckQuotient_card, le_refl])).2
  obtain ⟨a, ha⟩ := hs y
  exact ⟨a, congrArg Subtype.val ha⟩

theorem exists_lift_of_curveInvariant_preserving (F : Space → Space) (hf : Continuous F)
    (hF : curveInvariant ∘ F = curveInvariant) :
    ∃ a : deckQuotient, ⇑(curveDeckAction B a) = F := by
  have h0 : (2 : ℂ) ≠ 0 := by norm_num
  have h1 : (2 : ℂ) ≠ 1 := by norm_num
  have hc := curveInvariant_ordinary_degree 2 h0 h1
  have hn : Nat.card (CurveFiber 2) ≠ 0 := by rw [hc]; norm_num
  obtain ⟨p⟩ := (Nat.card_ne_zero.mp hn).1
  let y : CurveFiber 2 := ⟨F p.val, (congrFun hF p.val).trans p.property⟩
  obtain ⟨a, ha⟩ := exists_deck_at_ordinary_fiber B h0 h1 p y
  exact ⟨a, eq_of_preserving_curveInvariant B (curveDeckAction B a).continuous hf
    (curveDeckAction_preserves_invariant B a) hF (curveFiber_point_ordinary h0 h1 p) ha⟩

theorem exists_native_lifts :
    ∃ (lift : Generator → deckQuotient) (q : deckQuotient),
      (∀ g, curveDeckAction B (lift g) = g.homeomorph) ∧
      curveDeckAction B q = GlobalQuarter.homeomorph ∧ q ^ 4 = centralTurn := by
  have hg (g : Generator) : ∃ a : deckQuotient, curveDeckAction B a = g.homeomorph := by
    obtain ⟨a, ha⟩ := exists_lift_of_curveInvariant_preserving B g.homeomorph g.homeomorph.continuous
      (generator_curveInvariant g)
    exact ⟨a, Homeomorph.ext (congrFun ha)⟩
  choose lift hlift using hg
  obtain ⟨q, hq, hq4⟩ := exists_quarter_lift B
  exact ⟨lift, q, hlift, hq, hq4⟩

end Bolza.SpectralTrace.NativeDeckLift
