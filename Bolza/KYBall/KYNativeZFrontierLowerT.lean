/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierLowerTLeft00
import Bolza.KYBall.KYNativeZFrontierLowerTLeft10
import Bolza.KYBall.KYNativeZFrontierLowerTLeft20
import Bolza.KYBall.KYNativeZFrontierLowerTLeft30
import Bolza.KYBall.KYNativeZFrontierLowerTRight00
import Bolza.KYBall.KYNativeZFrontierLowerTRight10
import Bolza.KYBall.KYNativeZFrontierLowerTRight20
import Bolza.KYBall.KYNativeZFrontierLowerTRight30
import Mathlib.Tactic.FinCases

/-! Cover the upper t-ellipse for real q in the lower half of the unit interval. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierLowerT

open Set S33PsiIntervalArithmetic
open KYNativeZFrontierPartition (coordinates rootBox AllLeaves exists_leaf)
open KYNativeZFrontierCell (checkCell checked_cell)
open KYNativeZFrontierJetCheck (check tLower)
open KYNativeZEllipseArc (arc)
open private quarters_cover from Bolza.KYBall.KYNativeZFrontierPartition

private def trees (positive : Bool) : Fin 4 → SplitTree :=
  if positive then
    ![KYNativeZFrontierLowerTRight00.tree, KYNativeZFrontierLowerTRight10.tree,
      KYNativeZFrontierLowerTRight20.tree, KYNativeZFrontierLowerTRight30.tree]
  else
    ![KYNativeZFrontierLowerTLeft00.tree, KYNativeZFrontierLowerTLeft10.tree,
      KYNativeZFrontierLowerTLeft20.tree, KYNativeZFrontierLowerTLeft30.tree]

set_option maxHeartbeats 800000 in
-- The eight cases use the checked split-tree proofs.
private theorem all_leaves (positive : Bool) (i : Fin 4) :
    AllLeaves (fun cell => checkCell true positive tLower cell = true) (rootBox i 0)
      (trees positive i) := by
  cases positive <;> fin_cases i
  · exact KYNativeZFrontierLowerTLeft00.allLeaves
  · exact KYNativeZFrontierLowerTLeft10.allLeaves
  · exact KYNativeZFrontierLowerTLeft20.allLeaves
  · exact KYNativeZFrontierLowerTLeft30.allLeaves
  · exact KYNativeZFrontierLowerTRight00.allLeaves
  · exact KYNativeZFrontierLowerTRight10.allLeaves
  · exact KYNativeZFrontierLowerTRight20.allLeaves
  · exact KYNativeZFrontierLowerTRight30.allLeaves

theorem checked_upper_arc {u q : ℝ} (positive : Bool) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) (1 / 2)) :
    ∃ Q T, Q.Contains (q : ℂ) ∧ T.Contains (arc 3 positive u) ∧ check Q T tLower = true := by
  obtain ⟨i, hi⟩ := quarters_cover hu
  have hRoot : (rootBox i 0).Contains (coordinates u q) := by
    intro k
    fin_cases k
    · simpa [rootBox, coordinates, Interval.Contains] using hi
    · simpa [rootBox, coordinates, Interval.Contains] using hq
    · norm_num [rootBox, coordinates, Interval.Contains]
  obtain ⟨_, hCell, hPoint⟩ := exists_leaf (trees positive i) (rootBox i 0) hRoot (all_leaves positive i)
  exact (checked_cell hPoint).2 hCell

end Bolza.KYBall.KYNativeZFrontierLowerT

#print axioms Bolza.KYBall.KYNativeZFrontierLowerT.checked_upper_arc
