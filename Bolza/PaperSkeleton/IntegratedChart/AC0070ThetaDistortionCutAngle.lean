/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutCongruence
import Bolza.ThetaFamily.CuffCircle
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutAngle

open Model Theta
open HyperbolicPants.CuffPath HyperbolicPants.CuffGeodesic
open MetricPants.ActualCutInputs (CutInputs)
open MetricPants.SignedCuffPeriodCut (boundaryAt boundaryAt_eq_iff)
open ThetaFamily.CuffCircle (period cuffParam cuffParam_coe)
open ThetaFamily.Dumbbell.RealizeCutPants (CutPants)
open ThetaFamily.Dumbbell.RealizeMarkedCuts (angularSign)
open ThetaFamily.OrbitSurface.ConcreteAtlas (thetaHexagon)
open AC0070ThetaDistortionCutCongruence (placement placement_half)
open scoped UpperHalfPlane unitInterval

local notation "K" => thetaHexagon BolzaFN.lengths

private theorem angle_fract (c x : ℝ) (d : Bool) :
    ((c + angularSign d * Int.fract x : ℝ) : UnitAddCircle) =
      ((c + angularSign d * x : ℝ) : UnitAddCircle) := by
  cases d
  · simp only [angularSign, Bool.false_eq_true, if_false, one_mul, AddCircle.coe_add,
      AddCircle.coe_fract]
  · simp only [angularSign, if_true, neg_one_mul, AddCircle.coe_add, AddCircle.coe_neg,
      AddCircle.coe_fract]

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}
variable {b : Bool} {cut : CutInputs D b}

private theorem placement_normalized_cuff (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (i : Fin 3) (u : unitInterval) :
    placement P m hm (cuff K i u) =
      boundaryAt (cut.T (cut.q i)) (cut.s i + angularSign (P.side₀ i) * u.val) := by
  by_cases h : u.val ≤ 1 / 2
  · rw [cuff_apply_left K i u h]
    change placement P m hm
      (ThetaFamily.DoubleAtlasBall.pieceInclusion K false (half K i (leftParameter u h))) = _
    rw [placement_half]
    congr 1
    change cut.s i + angularSign (P.side₀ i) * (2 * u.val / 2) = _
    ring
  · rw [cuff_apply_right K i u (le_of_lt (lt_of_not_ge h))]
    let v := rightParameter u (le_of_lt (lt_of_not_ge h))
    change placement P m hm
      (ThetaFamily.DoubleAtlasBall.pieceInclusion K true (half K i (unitInterval.symm v))) = _
    rw [placement_half]
    apply (boundaryAt_eq_iff _ _ _).mpr
    change ((cut.s i + angularSign (P.side₁ i) * ((unitInterval.symm v).val / 2) : ℝ) :
      UnitAddCircle) = _
    rw [unitInterval.coe_symm_eq]
    change ((cut.s i + angularSign (P.side₁ i) * ((1 - (2 * u.val - 1)) / 2) : ℝ) :
      UnitAddCircle) = _
    rw [P.complementary i]
    cases P.side₁ i
    · simp only [angularSign, Bool.not_false, Bool.false_eq_true, if_true, if_false]
      rw [show cut.s i + 1 * ((1 - (2 * u.val - 1)) / 2) =
        (cut.s i + (-1) * u.val) + 1 by ring, AddCircle.coe_add_period]
    · simp only [angularSign, Bool.not_true, Bool.false_eq_true, if_true, if_false]
      rw [show cut.s i + (-1) * ((1 - (2 * u.val - 1)) / 2) =
        (cut.s i + 1 * u.val) - 1 by ring, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

/-- The angular affine change on the real cover of the cuff. Its phase is
the initial marked seam foot and its orientation is that of the first bank arc. -/
theorem placement_cuffParam (P : CutPants cut) (m : ℍ ≃ᵢ ℍ)
    (hm : ∀ j, m ((K).vertex j) = P.G₀.hexagon.vertex j) (i : Fin 3) (s : ℝ) :
    placement P m hm (cuffParam K i (s : AddCircle (period K i))) =
      boundaryAt (cut.T (cut.q i)) (cut.s i + angularSign (P.side₀ i) * (s / period K i)) := by
  rw [cuffParam_coe]
  exact (placement_normalized_cuff P m hm i
    ⟨Int.fract (s / period K i), unitInterval.fract_mem _⟩).trans
    ((boundaryAt_eq_iff _ _ _).mpr (angle_fract _ _ _))

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCutAngle
