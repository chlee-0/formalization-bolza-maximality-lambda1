/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierNegativeQLeft00
import Bolza.KYBall.KYNativeZFrontierNegativeQLeft01
import Bolza.KYBall.KYNativeZFrontierNegativeQLeft10
import Bolza.KYBall.KYNativeZFrontierNegativeQLeft11
import Bolza.KYBall.KYNativeZFrontierNegativeQLeft20
import Bolza.KYBall.KYNativeZFrontierNegativeQLeft21
import Bolza.KYBall.KYNativeZFrontierNegativeQLeft30
import Bolza.KYBall.KYNativeZFrontierNegativeQLeft31
import Mathlib.Tactic.FinCases

/-! Negative side of the upper radius-two ellipse and the entire real t interval. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierNegativeQ

open Set S33PsiIntervalArithmetic
open KYNativeZFrontierPartition (rootBox AllLeaves square_covered)
open KYNativeZFrontierCell (checkCell checked_cell)
open KYNativeZFrontierJetCheck (check qMinus)
open KYNativeZEllipseArc (arc)

private def trees : Fin 4 → Fin 2 → SplitTree :=
  ![
    ![KYNativeZFrontierNegativeQLeft00.tree, KYNativeZFrontierNegativeQLeft01.tree],
    ![KYNativeZFrontierNegativeQLeft10.tree, KYNativeZFrontierNegativeQLeft11.tree],
    ![KYNativeZFrontierNegativeQLeft20.tree, KYNativeZFrontierNegativeQLeft21.tree],
    ![KYNativeZFrontierNegativeQLeft30.tree, KYNativeZFrontierNegativeQLeft31.tree]
  ]

set_option maxHeartbeats 800000 in
-- The eight cases use the checked split-tree proofs.
private theorem checkedTrees (i : Fin 4) (j : Fin 2) :
    AllLeaves (fun cell => checkCell false false qMinus cell = true)
      (rootBox i j) (trees i j) := by
  fin_cases i <;> fin_cases j
  · exact KYNativeZFrontierNegativeQLeft00.allLeaves
  · exact KYNativeZFrontierNegativeQLeft01.allLeaves
  · exact KYNativeZFrontierNegativeQLeft10.allLeaves
  · exact KYNativeZFrontierNegativeQLeft11.allLeaves
  · exact KYNativeZFrontierNegativeQLeft20.allLeaves
  · exact KYNativeZFrontierNegativeQLeft21.allLeaves
  · exact KYNativeZFrontierNegativeQLeft30.allLeaves
  · exact KYNativeZFrontierNegativeQLeft31.allLeaves

theorem checked_upper_arc {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ Q T, Q.Contains (arc 2 false u) ∧ T.Contains (t : ℂ) ∧ check Q T qMinus = true := by
  obtain ⟨_, hCheck, hMem⟩ := square_covered trees checkedTrees hu ht
  exact (checked_cell hMem).1 hCheck

end Bolza.KYBall.KYNativeZFrontierNegativeQ

#print axioms Bolza.KYBall.KYNativeZFrontierNegativeQ.checked_upper_arc
