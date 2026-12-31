/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorSquareWord
import Bolza.ThetaFamily.Fold
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorGeneratorOrientation

open Set
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open HyperellipticQuotientG9SeparatorTorusArcs HyperellipticQuotientG9SeparatorTorusPieces
open HyperellipticQuotientG9SeparatorSquareWord
open Bolza.ThetaFamily.Fold

private def orient (flip : Bool) : UnitAddCircle ≃ₜ UnitAddCircle :=
  if flip then (fold 1 (1 / 2)).toHomeomorph else Homeomorph.refl _

private theorem orient_real (r : ℝ) :
    orient true (circlePoint r) = circlePoint (1 / 2 - r) := fold_coe 1 (1 / 2) r

private theorem orient_near_apply (t : unitInterval) :
    orient true (near t) = near (unitInterval.symm t) := by
  change orient true (circlePoint (t.val / 2)) = circlePoint ((unitInterval.symm t).val / 2)
  rw [orient_real, unitInterval.coe_symm_eq]
  exact congrArg circlePoint (by ring)

private theorem orient_near (flip : Bool) (θ : UnitAddCircle) :
    orient flip θ ∈ range near ↔ θ ∈ range near := by
  cases flip
  · rfl
  · have hp {γ : UnitAddCircle} (hγ : γ ∈ range near) : orient true γ ∈ range near := by
      obtain ⟨t, rfl⟩ := hγ
      exact ⟨unitInterval.symm t, (orient_near_apply t).symm⟩
    refine ⟨fun h => ?_, hp⟩
    have hi : orient true (orient true θ) = θ := by
      change (↑((1 / 2 : ℝ)) : UnitAddCircle) -
        ((↑((1 / 2 : ℝ)) : UnitAddCircle) - θ) = θ
      exact sub_sub_self _ _
    rw [← hi]
    exact hp h

/-- The two choices of orientation act on a based period by keeping
its parameter or reversing it. -/
def chooseTime (flip : Bool) (t : unitInterval) : unitInterval :=
  if flip then unitInterval.symm t else t

private theorem orient_center (flip : Bool) :
    orient flip (circlePoint (1 / 4)) = circlePoint (1 / 4) := by
  cases flip
  · rfl
  · rw [orient_real]
    exact congrArg circlePoint (by ring)

private theorem orient_turn (flip : Bool) (t : unitInterval) :
    orient flip (circlePoint (5 / 4 - t.val)) =
      circlePoint (5 / 4 - (chooseTime flip t).val) := by
  cases flip
  · rfl
  · change orient true (circlePoint (5 / 4 - t.val)) =
      circlePoint (5 / 4 - (unitInterval.symm t).val)
    rw [orient_real, unitInterval.coe_symm_eq]
    have h : (5 / 4 : ℝ) - (1 - t.val) = (1 / 2 - (5 / 4 - t.val)) + 1 := by ring
    rw [h, circlePoint_period]

/-- Exchange the two model coordinates and orient each period at the
middle of its near arc. This preserves the punctured torus. -/
@[no_expose] def arrange (firstReverse secondReverse : Bool) : squareTorus ≃ₜ squareTorus := by
  let S := (Homeomorph.prodComm UnitAddCircle UnitAddCircle).trans
    ((orient secondReverse).prodCongr (orient firstReverse))
  refine S.subtype (fun p => ?_)
  change (p.1 ∈ range near ∨ p.2 ∈ range near) ↔
    (orient secondReverse p.2 ∈ range near ∨ orient firstReverse p.1 ∈ range near)
  rw [orient_near, orient_near]
  exact or_comm

theorem arrange_horizontal (a b : Bool) (t : unitInterval) :
    arrange a b (horizontal t) = vertical (chooseTime a t) := by
  apply Subtype.ext
  unfold arrange
  change (orient b (horizontal t).val.2, orient a (horizontal t).val.1) = _
  rw [(generator_coordinates t).1, (generator_coordinates (chooseTime a t)).2]
  exact Prod.ext (orient_center b) (orient_turn a t)

theorem arrange_vertical (a b : Bool) (t : unitInterval) :
    arrange a b (vertical t) = horizontal (chooseTime b t) := by
  apply Subtype.ext
  unfold arrange
  change (orient b (vertical t).val.2, orient a (vertical t).val.1) = _
  rw [(generator_coordinates t).2, (generator_coordinates (chooseTime b t)).1]
  exact Prod.ext (orient_turn b t) (orient_center a)

theorem arrange_base (a b : Bool) : arrange a b (squareBase 1) = squareBase 1 := by
  have h0 := arrange_horizontal a b 0
  rw [horizontal.source] at h0
  cases a
  · exact h0.trans vertical.source
  · change arrange true b (squareBase 1) = vertical (unitInterval.symm 0) at h0
    rw [unitInterval.symm_zero, vertical.target] at h0
    exact h0

end Bolza.HyperellipticQuotientG9SeparatorGeneratorOrientation
