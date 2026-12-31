/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierUpperTLeft01
import Bolza.KYBall.KYNativeZFrontierUpperTLeft11
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31
import Bolza.KYBall.KYNativeZFrontierUpperTRight01
import Bolza.KYBall.KYNativeZFrontierUpperTRight11
import Bolza.KYBall.KYNativeZFrontierUpperTRight21
import Bolza.KYBall.KYNativeZFrontierUpperTRight31
import Mathlib.Tactic.FinCases

/-! Cover the upper t-ellipse for real q in the upper half of the unit interval. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierUpperT

open Set S33PsiIntervalArithmetic
open KYNativeZFrontierPartition (coordinates rootBox AllLeaves exists_leaf)
open KYNativeZFrontierCell (checkCell checked_cell)
open KYNativeZFrontierJetCheck (check tUpper)
open KYNativeZEllipseArc (arc)
open private quarters_cover from Bolza.KYBall.KYNativeZFrontierPartition

private def trees (positive : Bool) : Fin 4 → SplitTree :=
  if positive then
    ![KYNativeZFrontierUpperTRight01.tree, KYNativeZFrontierUpperTRight11.tree,
      KYNativeZFrontierUpperTRight21.tree, KYNativeZFrontierUpperTRight31.tree]
  else
    ![KYNativeZFrontierUpperTLeft01.tree, KYNativeZFrontierUpperTLeft11.tree,
      KYNativeZFrontierUpperTLeft21.tree, KYNativeZFrontierUpperTLeft31.tree]

set_option maxHeartbeats 800000 in
-- The eight cases use the checked split-tree proofs.
private theorem all_leaves (positive : Bool) (i : Fin 4) :
    AllLeaves (fun cell => checkCell true positive tUpper cell = true) (rootBox i 1)
      (trees positive i) := by
  cases positive <;> fin_cases i
  · exact KYNativeZFrontierUpperTLeft01.allLeaves
  · exact KYNativeZFrontierUpperTLeft11.allLeaves
  · exact KYNativeZFrontierUpperTLeft21.allLeaves
  · exact KYNativeZFrontierUpperTLeft31.allLeaves
  · exact KYNativeZFrontierUpperTRight01.allLeaves
  · exact KYNativeZFrontierUpperTRight11.allLeaves
  · exact KYNativeZFrontierUpperTRight21.allLeaves
  · exact KYNativeZFrontierUpperTRight31.allLeaves

theorem checked_upper_arc {u q : ℝ} (positive : Bool) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ Q T, Q.Contains (q : ℂ) ∧ T.Contains (arc 3 positive u) ∧ check Q T tUpper = true := by
  obtain ⟨i, hi⟩ := quarters_cover hu
  have hRoot : (rootBox i 1).Contains (coordinates u q) := by
    intro k
    fin_cases k
    · simpa [rootBox, coordinates, Interval.Contains] using hi
    · simpa [rootBox, coordinates, Interval.Contains] using hq
    · norm_num [rootBox, coordinates, Interval.Contains]
  obtain ⟨_, hCell, hPoint⟩ := exists_leaf (trees positive i) (rootBox i 1) hRoot (all_leaves positive i)
  exact (checked_cell hPoint).2 hCell

end Bolza.KYBall.KYNativeZFrontierUpperT

#print axioms Bolza.KYBall.KYNativeZFrontierUpperT.checked_upper_arc
