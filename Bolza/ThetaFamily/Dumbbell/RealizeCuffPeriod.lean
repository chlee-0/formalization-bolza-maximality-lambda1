/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.RealizeCuffOrientation
public import Bolza.ThetaFamily.Dumbbell.RealizeCuffArcs
import Bolza.HyperbolicPants.CuffGeodesic
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeCuffPeriod

open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCutInputs
open PaperSkeleton.MetricPants.SignedCuffPeriodCut
open HyperbolicPants.Gluing HyperbolicPants.CuffPath HyperbolicPants.CuffGeodesic
open ThetaFamily.Symmetry.HexagonRelabel
open ThetaFamily.Symmetry.PantsCongruence (sheet)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.RealizeCutPants
open ThetaFamily.Dumbbell.RealizeMarkedCuts ThetaFamily.Dumbbell.RealizeCuffArcs
open ThetaFamily.Dumbbell.RealizeCuffOrientation

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l} {b : Bool}
variable {I : CutInputs D b} {r : Fin 3} {P : CutPants I}

private theorem integer_period (s : ℝ) (n : ℤ) :
    ((s + (n : ℝ) : ℝ) : UnitAddCircle) = (s : UnitAddCircle) := by
  have hn : ((n : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by rw [zsmul_eq_mul, mul_one]⟩
  rw [AddCircle.coe_add, hn, add_zero]

private theorem cuff_unit {k : Bool}
    (M : MarkedCut (k := k) I r P (firstSheet P)) (j : Fin 3) (u : unitInterval) :
    M.equiv (cuff (hexagon l k) j u) =
      boundaryAt (I.T (I.q (cuffLabel r false j))) (I.s (cuffLabel r false j) +
        angularSign (I.q (cuffLabel r false j)).val.2 * u.val) := by
  let K := hexagon l k
  let q := I.q (cuffLabel r false j)
  let s := I.s (cuffLabel r false j)
  by_cases hu : u.val ≤ 1 / 2
  · rw [cuff_apply_left K j u hu]
    change M.equiv (left K (half K j (leftParameter u hu))) = _
    rw [show left K (half K j (leftParameter u hu)) =
      ThetaFamily.DoubleAtlasBall.pieceInclusion K false (half K j (leftParameter u hu)) from rfl,
      cuff_half_formula, sheet_direction]
    change boundaryAt (I.T q) (s + angularSign q.val.2 * ((2 * u.val) / 2)) = _
    congr 1
    ring
  · let hu' := (le_of_lt (lt_of_not_ge hu))
    rw [cuff_apply_right K j u hu']
    let v := unitInterval.symm (rightParameter u hu')
    change M.equiv (right K (half K j v)) = _
    rw [show right K (half K j v) = ThetaFamily.DoubleAtlasBall.pieceInclusion K true (half K j v) from rfl,
      cuff_half_formula, sheet_direction]
    change boundaryAt (I.T q) (s + angularSign (!q.val.2) * (v.val / 2)) =
      boundaryAt (I.T q) (s + angularSign q.val.2 * u.val)
    have hv : v.val = 1 - (2 * u.val - 1) := rfl
    apply (boundaryAt_eq_iff _ _ _).mpr
    cases q.val.2
    · have h : s + angularSign (!false) * (v.val / 2) =
          s + angularSign false * u.val + ((-1 : ℤ) : ℝ) := by
        rw [hv]
        simp [angularSign] <;> ring
      rw [h, integer_period]
    · have h : s + angularSign (!true) * (v.val / 2) =
          s + angularSign true * u.val + ((1 : ℤ) : ℝ) := by
        rw [hv]
        simp [angularSign] <;> ring
      rw [h, integer_period]

/-- Read the full marked cuff in the native period-one angular coordinate,
including the seam feet. -/
theorem cuff_period_formula {k : Bool}
    (M : MarkedCut (k := k) I r P (firstSheet P)) (j : Fin 3) (u : ℝ) :
    M.equiv (periodicCuff (hexagon l k) j u) =
      boundaryAt (I.T (I.q (cuffLabel r false j))) (I.s (cuffLabel r false j) +
        angularSign (I.q (cuffLabel r false j)).val.2 * u) := by
  let q := I.q (cuffLabel r false j)
  let s := I.s (cuffLabel r false j)
  let v : unitInterval := ⟨Int.fract u, unitInterval.fract_mem u⟩
  change M.equiv (cuff (hexagon l k) j v) = _
  rw [cuff_unit]
  apply (boundaryAt_eq_iff _ _ _).mpr
  change ((s + angularSign q.val.2 * Int.fract u : ℝ) : UnitAddCircle) =
    ((s + angularSign q.val.2 * u : ℝ) : UnitAddCircle)
  cases q.val.2
  · have h : s + angularSign false * Int.fract u =
        s + angularSign false * u + ((-⌊u⌋ : ℤ) : ℝ) := by
      change s + 1 * (u - (⌊u⌋ : ℝ)) = s + 1 * u + ((-⌊u⌋ : ℤ) : ℝ)
      rw [Int.cast_neg]
      ring
    rw [h, integer_period]
  · have h : s + angularSign true * Int.fract u =
        s + angularSign true * u + (⌊u⌋ : ℝ) := by
      change s + (-1) * (u - (⌊u⌋ : ℝ)) = s + (-1) * u + (⌊u⌋ : ℝ)
      ring
    rw [h, integer_period]

end Bolza.ThetaFamily.Dumbbell.RealizeCuffPeriod
