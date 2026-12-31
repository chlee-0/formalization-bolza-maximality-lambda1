/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCutCuffPeriods
public import Bolza.HyperellipticQuotientG9SeparatorTorusSides
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorTorusComparison

open Set
open Bolza.PaperSkeleton.Theta (Lengths Triple)
open HyperbolicPants.Gluing HyperbolicPants.CuffGeodesic
open ThetaFamily.CuffCircle ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval (circlePoint)
open HyperellipticQuotientG9SeparatorCutSquareTorus (cutPants)
open HyperellipticQuotientG9SeparatorTorusPieces (squareTorus)
open HyperellipticQuotientG9SeparatorTorusSides (TorusModel)
open HyperellipticQuotientG9SeparatorMarkedPantsSewing
open HyperellipticQuotientG9SeparatorCutCuffPeriods

private def lengths : Lengths := ⟨fun _ => 1, fun _ => zero_lt_one⟩

private def twists : Triple := fun _ => 1 / 2

private abbrev H := hexagon lengths false

private theorem period_one (i : Fin 3) : period H i = 1 := pants_period lengths false i

private def angularMatch : UnitAddCircle ≃ₜ AddCircle (lengths.val (loopIndex false)) :=
  (ThetaFamily.Fold.fold 1 (3 / 4)).toHomeomorph

private theorem endpoint_lower (s : ℝ) :
    endPoint lengths twists (loopIndex false) false (angularMatch (s : UnitAddCircle)) =
      (⟨false, periodicCuff H 1 (3 / 4 - s)⟩ : Representatives lengths) := by
  have h : angularMatch (s : UnitAddCircle) =
      ((3 / 4 - s : ℝ) : AddCircle (lengths.val (loopIndex false))) :=
    ThetaFamily.Fold.fold_coe _ _ _
  rw [h]
  change (⟨false, cuffParam H 1 (endParameter lengths twists (loopIndex false) false
      ((3 / 4 - s : ℝ) : AddCircle (lengths.val (loopIndex false))))⟩ : Representatives lengths) = _
  apply congrArg (Sigma.mk false)
  rw [endParameter_coe]
  change cuffParam H 1 ((3 / 4 - s : ℝ) : AddCircle (period H 1)) = _
  rw [cuffParam_coe, period_one, div_one]

private theorem endpoint_upper (s : ℝ) :
    endPoint lengths twists (loopIndex false) true (angularMatch (s : UnitAddCircle)) =
      (⟨false, periodicCuff H 2 (s - 1 / 4)⟩ : Representatives lengths) := by
  have h : angularMatch (s : UnitAddCircle) =
      ((3 / 4 - s : ℝ) : AddCircle (lengths.val (loopIndex false))) :=
    ThetaFamily.Fold.fold_coe _ _ _
  rw [h]
  change (⟨false, cuffParam H 2 (endParameter lengths twists (loopIndex false) true
      ((3 / 4 - s : ℝ) : AddCircle (lengths.val (loopIndex false))))⟩ : Representatives lengths) = _
  apply congrArg (Sigma.mk false)
  rw [endParameter_coe]
  change cuffParam H 2 ((1 / 2 - (3 / 4 - s) : ℝ) : AddCircle (period H 2)) = _
  rw [cuffParam_coe, period_one, div_one]
  exact congrArg (periodicCuff H 2) (by ring)

/-- The two cut banks match the native orientation-reversing fold at
twist one half in a dumbbell side with unit cuff lengths. -/
theorem exists_marked_unit_cut :
    ∃ (l : Lengths) (t : Triple) (b : Bool) (F : cutPants ≃ₜ Pants (hexagon l b))
      (g : UnitAddCircle ≃ₜ AddCircle (l.val (loopIndex b))),
      ∀ e θ, (⟨b, F (cutEnd e θ)⟩ : Representatives l) =
        endPoint l t (loopIndex b) e (g θ) := by
  obtain ⟨E, hL, hR⟩ := exists_cut_cuff_periods H
  refine ⟨lengths, twists, false, E.symm, angularMatch, ?_⟩
  intro e θ
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  cases e
  · rw [endpoint_lower]
    apply congrArg (Sigma.mk false)
    apply E.injective
    rw [E.apply_symm_apply, hL]
    exact congrArg (fun x => cutEnd false (circlePoint x)) (by ring)
  · rw [endpoint_upper]
    apply congrArg (Sigma.mk false)
    apply E.injective
    rw [E.apply_symm_apply, hR]
    exact congrArg (fun x => cutEnd true (circlePoint x)) (by ring)

/-- The punctured product torus is a closed dumbbell side. -/
theorem square_torus_is_dumbbell_side :
    ∃ (l : Lengths) (t : Triple) (b : Bool), Nonempty (squareTorus ≃ₜ range (incl l t b)) := by
  obtain ⟨l, t, b, F, g, hf⟩ := exists_marked_unit_cut
  exact ⟨l, t, b, ⟨marked_sewn_side l t b F g hf⟩⟩

/-- Transport the marked model comparison to a region on the given surface. -/
theorem torusModel_of_square {X : Bolza.PaperSkeleton.Model.GenusTwo}
    {A : Set X.val.carrier} (E : A ≃ₜ squareTorus) : TorusModel (X := X) A := by
  obtain ⟨l, t, b, ⟨F⟩⟩ := square_torus_is_dumbbell_side
  exact ⟨l, t, b, ⟨E.trans F⟩⟩

end Bolza.HyperellipticQuotientG9SeparatorTorusComparison
