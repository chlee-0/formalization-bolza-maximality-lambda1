/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorMarkedCutChart
public import Bolza.ThetaFamily.CuffCircle
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCutCuffPeriods

open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open HyperbolicPants.Gluing HyperbolicPants.CuffPath HyperbolicPants.CuffGeodesic
open HyperbolicPolygons.Hexagon
open HyperellipticQuotientG9SeparatorCutPantsHalf (angleReal)
open HyperellipticQuotientG9SeparatorCutSquareTorus (cutPants)
open HyperellipticQuotientG9SeparatorMarkedPantsSewing (cutEnd)
open HyperellipticQuotientG9SeparatorMarkedCutChart

private theorem lower_cuff_unit {H : RightAngledHexagon} (E : Pants H ≃ₜ cutPants)
    (hL : ∀ t : unitInterval, E (left H (half H 1 t)) =
      cutEnd false (circlePoint (angleReal false t.val)))
    (hR : ∀ t : unitInterval, E (right H (half H 1 t)) =
      cutEnd false (circlePoint (angleReal true t.val))) (t : unitInterval) :
    E (cuff H 1 t) = cutEnd false (circlePoint (3 / 4 - t.val)) := by
  by_cases ht : t.val ≤ 1 / 2
  · rw [cuff_apply_left H 1 t ht]
    change E (left H (half H 1 (leftParameter t ht))) = _
    rw [hL]
    apply congrArg (cutEnd false)
    apply congrArg circlePoint
    change 3 / 4 - (2 * t.val) / 2 = 3 / 4 - t.val
    ring
  · have ht' : 1 / 2 ≤ t.val := le_of_lt (lt_of_not_ge ht)
    rw [cuff_apply_right H 1 t ht']
    change E (right H (half H 1 (unitInterval.symm (rightParameter t ht')))) = _
    rw [hR]
    apply congrArg (cutEnd false)
    have h : angleReal true (unitInterval.symm (rightParameter t ht')).val =
        (3 / 4 - t.val) + 1 := by
      rw [unitInterval.coe_symm_eq]
      change 3 / 4 + (1 - (2 * t.val - 1)) / 2 = (3 / 4 - t.val) + 1
      ring
    rw [h, circlePoint_period]

private theorem upper_cuff_unit {H : RightAngledHexagon} (E : Pants H ≃ₜ cutPants)
    (hL : ∀ t : unitInterval, E (left H (half H 2 t)) =
      cutEnd true (circlePoint (angleReal false (1 - t.val))))
    (hR : ∀ t : unitInterval, E (right H (half H 2 t)) =
      cutEnd true (circlePoint (angleReal true (1 - t.val)))) (t : unitInterval) :
    E (cuff H 2 t) = cutEnd true (circlePoint (1 / 4 + t.val)) := by
  by_cases ht : t.val ≤ 1 / 2
  · rw [cuff_apply_left H 2 t ht]
    change E (left H (half H 2 (leftParameter t ht))) = _
    rw [hL]
    apply congrArg (cutEnd true)
    apply congrArg circlePoint
    change 3 / 4 - (1 - 2 * t.val) / 2 = 1 / 4 + t.val
    ring
  · have ht' : 1 / 2 ≤ t.val := le_of_lt (lt_of_not_ge ht)
    rw [cuff_apply_right H 2 t ht']
    change E (right H (half H 2 (unitInterval.symm (rightParameter t ht')))) = _
    rw [hR]
    apply congrArg (cutEnd true)
    apply congrArg circlePoint
    rw [unitInterval.coe_symm_eq]
    change 3 / 4 + (1 - (1 - (2 * t.val - 1))) / 2 = 1 / 4 + t.val
    ring

private theorem circle_fract_affine (a s : ℝ) (k : ℤ) :
    circlePoint (a + (k : ℝ) * Int.fract s) = circlePoint (a + (k : ℝ) * s) := by
  apply (Bolza.ThinPartFermiQuotient.circle_eq_iff _ _).mpr
  refine ⟨k * ⌊s⌋, ?_⟩
  rw [Int.cast_mul, Int.fract]
  ring

/-- The two vertical cuffs carry the affine angular parametrizations
of the actual full arclength periods, with opposite signs. -/
theorem exists_cut_cuff_periods (H : RightAngledHexagon) :
    ∃ E : Pants H ≃ₜ cutPants,
      (∀ s : ℝ, E (periodicCuff H 1 s) = cutEnd false (circlePoint (3 / 4 - s))) ∧
      (∀ s : ℝ, E (periodicCuff H 2 s) = cutEnd true (circlePoint (1 / 4 + s))) := by
  obtain ⟨E, h1L, h1R, h2L, h2R⟩ := exists_pants_to_cut H
  refine ⟨E, ?_, ?_⟩
  · intro s
    let t : unitInterval := ⟨Int.fract s, unitInterval.fract_mem s⟩
    change E (cuff H 1 t) = _
    rw [lower_cuff_unit E h1L h1R t]
    apply congrArg (cutEnd false)
    change circlePoint (3 / 4 - Int.fract s) = circlePoint (3 / 4 - s)
    simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] using
      circle_fract_affine (3 / 4) s (-1)
  · intro s
    let t : unitInterval := ⟨Int.fract s, unitInterval.fract_mem s⟩
    change E (cuff H 2 t) = _
    rw [upper_cuff_unit E h2L h2R t]
    apply congrArg (cutEnd true)
    change circlePoint (1 / 4 + Int.fract s) = circlePoint (1 / 4 + s)
    simpa only [Int.cast_one, one_mul] using circle_fract_affine (1 / 4) s 1

end Bolza.HyperellipticQuotientG9SeparatorCutCuffPeriods
