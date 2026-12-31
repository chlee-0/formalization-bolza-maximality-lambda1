/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.ShortestMatching.SeamPathDistance
import Bolza.ThetaFamily.DoubleAtlasCuffFoot
import Mathlib.Tactic.Linarith

/-! Actual positions of the two incoming folds in the seam development,
including the case of a fold at the seam foot. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordFoldPoints

open HyperbolicPolygons.Hexagon
open HyperbolicPants.Gluing HyperbolicPants.CuffPath
open ThetaFamily.CuffCircle
open ThetaFamily.DoubleAtlasCuffArclength (cuffParam_left_half cuffParam_right_half)
open ThetaFamily.DoubleAtlasCuffFoot (cuffParam_negative_half)
open SeamPathDistance (foldAddress foldAddress_eq_offset offset)

private theorem incoming_address (H : RightAngledHexagon) (j : Fin 3) (r : ℝ) (f : Bool) :
    (offset (H.length (cuffIndex j)) r f : AddCircle (period H j)) = foldAddress H j r false f := by
  simpa only [Bool.false_eq_true, if_false, zero_add] using foldAddress_eq_offset H j r false f

private theorem incoming_fold_addresses (H : RightAngledHexagon) (j : Fin 3)
    (r : ℝ) (far : Bool) (u : unitInterval)
    (hu : -(H.length (cuffIndex j) * (u : ℝ)) = offset (H.length (cuffIndex j)) r far)
    (hv : H.length (cuffIndex j) * (unitInterval.symm u : ℝ) =
      offset (H.length (cuffIndex j)) r (!far)) :
    right H (half H j u) = cuffParam H j (foldAddress H j r false far) ∧
      left H (half H j (unitInterval.symm u)) = cuffParam H j (foldAddress H j r false (!far)) := by
  constructor
  · rw [← incoming_address, ← hu, cuffParam_negative_half]
  · rw [← incoming_address, ← hv, cuffParam_left_half]

private theorem incoming_nonneg (H : RightAngledHexagon) (j : Fin 3) (r : ℝ)
    (h₀ : 0 ≤ r) (h₁ : r ≤ H.length (cuffIndex j)) :
    ∃ u : unitInterval,
      right H (half H j u) = cuffParam H j (foldAddress H j r false true) ∧
      left H (half H j (unitInterval.symm u)) = cuffParam H j (foldAddress H j r false false) := by
  let a := H.length (cuffIndex j)
  have ha : 0 < a := H.length_pos _
  let u : unitInterval :=
    ⟨(a - r) / a, div_nonneg (sub_nonneg.mpr h₁) ha.le,
      (div_le_iff₀ ha).mpr (by simpa only [one_mul] using sub_le_self a h₀)⟩
  have hu : a * (u : ℝ) = a - r := by
    change a * ((a - r) / a) = _
    rw [mul_comm, div_mul_cancel₀ _ ha.ne']
  have hv : a * (unitInterval.symm u : ℝ) = r := by
    rw [unitInterval.coe_symm_eq, mul_sub, mul_one, hu]
    ring
  refine ⟨u, incoming_fold_addresses H j r true u ?_ hv⟩
  change -(a * (u : ℝ)) = if 0 ≤ r then r - a else r + a
  rw [if_pos h₀, hu, neg_sub]

private theorem incoming_neg (H : RightAngledHexagon) (j : Fin 3) (r : ℝ)
    (h₀ : r < 0) (h₁ : -r ≤ H.length (cuffIndex j)) :
    ∃ u : unitInterval,
      right H (half H j u) = cuffParam H j (foldAddress H j r false false) ∧
      left H (half H j (unitInterval.symm u)) = cuffParam H j (foldAddress H j r false true) := by
  let a := H.length (cuffIndex j)
  have ha : 0 < a := H.length_pos _
  let u : unitInterval :=
    ⟨-r / a, div_nonneg (neg_nonneg.mpr h₀.le) ha.le,
      (div_le_iff₀ ha).mpr (by simpa only [one_mul] using h₁)⟩
  have hu : a * (u : ℝ) = -r := by
    change a * (-r / a) = _
    rw [mul_comm, div_mul_cancel₀ _ ha.ne']
  have hv : a * (unitInterval.symm u : ℝ) = r + a := by
    rw [unitInterval.coe_symm_eq, mul_sub, mul_one, hu]
    ring
  refine ⟨u, incoming_fold_addresses H j r false u ?_ ?_⟩
  · change -(a * (u : ℝ)) = r
    rw [hu, neg_neg]
  · change a * (unitInterval.symm u : ℝ) = if 0 ≤ r then r - a else r + a
    rw [if_neg h₀.not_ge, hv]

/-- The two actual incoming fold addresses occur at complementary
parameters of the original cuff edges on opposite hexagons. -/
theorem exists_incoming_fold_pair (H : RightAngledHexagon) (j : Fin 3) (r : ℝ)
    (hr : |r| ≤ H.length (cuffIndex j) / 2) :
    ∃ (u : unitInterval) (far : Bool),
      right H (half H j u) = cuffParam H j (foldAddress H j r false far) ∧
      left H (half H j (unitInterval.symm u)) = cuffParam H j (foldAddress H j r false (!far)) := by
  have ha := H.length_pos (cuffIndex j)
  by_cases h : 0 ≤ r
  · obtain ⟨u, hpair⟩ := incoming_nonneg H j r h (by linarith only [(abs_le.mp hr).2, ha])
    exact ⟨u, true, hpair⟩
  · obtain ⟨u, hpair⟩ := incoming_neg H j r (lt_of_not_ge h)
      (by linarith only [(abs_le.mp hr).1, ha])
    exact ⟨u, false, hpair⟩

/-- Read the outgoing nearest fold on its actual closed half-cuff.
A fold at the outgoing foot has both representatives. -/
theorem outgoing_near_fold_banks (H : RightAngledHexagon) (i : Fin 3) (r : ℝ)
    (hr : |r| ≤ H.length (cuffIndex i) / 2) :
    let a := H.length (cuffIndex i)
    (r ≤ 0 → ∃ u : unitInterval, a * (u : ℝ) = a + r ∧
      left H (half H i u) = cuffParam H i (foldAddress H i r true false)) ∧
    (0 ≤ r → ∃ u : unitInterval, a * (u : ℝ) = a - r ∧
      right H (half H i u) = cuffParam H i (foldAddress H i r true false)) := by
  let a := H.length (cuffIndex i)
  have ha : 0 < a := H.length_pos _
  have hr' : |r| ≤ a / 2 := hr
  have hfold := foldAddress_eq_offset H i r true false
  change ((a + r : ℝ) : AddCircle (period H i)) = foldAddress H i r true false at hfold
  constructor
  · intro h
    let u : unitInterval := ⟨(a + r) / a,
      ⟨div_nonneg (by linarith only [(abs_le.mp hr').1, ha]) ha.le,
        (div_le_iff₀ ha).mpr (by linarith only [h])⟩⟩
    have hu : a * (u : ℝ) = a + r := by
      change a * ((a + r) / a) = _
      rw [mul_comm, div_mul_cancel₀ _ ha.ne']
    exact ⟨u, hu, (cuffParam_left_half H i u).symm.trans
      (congrArg (cuffParam H i) ((congrArg (fun s : ℝ => (s : AddCircle (period H i))) hu).trans hfold))⟩
  · intro h
    let u : unitInterval := ⟨(a - r) / a,
      ⟨div_nonneg (by linarith only [(abs_le.mp hr').2, ha]) ha.le,
        (div_le_iff₀ ha).mpr (by linarith only [h])⟩⟩
    have hu : a * (u : ℝ) = a - r := by
      change a * ((a - r) / a) = _
      rw [mul_comm, div_mul_cancel₀ _ ha.ne']
    have haddr : period H i - a * (u : ℝ) = a + r := by
      rw [hu]
      change 2 * a - (a - r) = a + r
      ring
    exact ⟨u, hu, (cuffParam_right_half H i u).symm.trans
      (congrArg (cuffParam H i)
        ((congrArg (fun s : ℝ => (s : AddCircle (period H i))) haddr).trans hfold))⟩

end Bolza.PaperSkeleton.ShortestMatching.AC0070PhysicalChordFoldPoints
