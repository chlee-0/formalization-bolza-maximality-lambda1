/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierPositiveQRight00
import Bolza.KYBall.KYNativeZFrontierPositiveQRight01
import Bolza.KYBall.KYNativeZFrontierPositiveQRight10
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11
import Bolza.KYBall.KYNativeZFrontierPositiveQRight20
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21
import Bolza.KYBall.KYNativeZFrontierPositiveQRight30
import Bolza.KYBall.KYNativeZFrontierPositiveQRight31
import Mathlib.Tactic.FinCases

/-! Positive side of the upper radius-two ellipse and the entire real t interval. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQ

open Set S33PsiIntervalArithmetic
open KYNativeZFrontierPartition (rootBox AllLeaves square_covered)
open KYNativeZFrontierCell (checkCell checked_cell)
open KYNativeZFrontierJetCheck (check qPlus)
open KYNativeZEllipseArc (arc)

private def trees : Fin 4 → Fin 2 → SplitTree :=
  ![
    ![KYNativeZFrontierPositiveQRight00.tree, KYNativeZFrontierPositiveQRight01.tree],
    ![KYNativeZFrontierPositiveQRight10.tree, KYNativeZFrontierPositiveQRight11.tree],
    ![KYNativeZFrontierPositiveQRight20.tree, KYNativeZFrontierPositiveQRight21.tree],
    ![KYNativeZFrontierPositiveQRight30.tree, KYNativeZFrontierPositiveQRight31.tree]
  ]

set_option maxHeartbeats 800000 in
-- The eight cases use the checked split-tree proofs.
private theorem checkedTrees (i : Fin 4) (j : Fin 2) :
    AllLeaves (fun cell => checkCell false true qPlus cell = true)
      (rootBox i j) (trees i j) := by
  fin_cases i <;> fin_cases j
  · exact KYNativeZFrontierPositiveQRight00.allLeaves
  · exact KYNativeZFrontierPositiveQRight01.allLeaves
  · exact KYNativeZFrontierPositiveQRight10.allLeaves
  · exact KYNativeZFrontierPositiveQRight11.allLeaves
  · exact KYNativeZFrontierPositiveQRight20.allLeaves
  · exact KYNativeZFrontierPositiveQRight21.allLeaves
  · exact KYNativeZFrontierPositiveQRight30.allLeaves
  · exact KYNativeZFrontierPositiveQRight31.allLeaves

theorem checked_upper_arc {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ Q T, Q.Contains (arc 2 true u) ∧ T.Contains (t : ℂ) ∧ check Q T qPlus = true := by
  obtain ⟨_, hCheck, hMem⟩ := square_covered trees checkedTrees hu ht
  exact (checked_cell hMem).1 hCheck

end Bolza.KYBall.KYNativeZFrontierPositiveQ

#print axioms Bolza.KYBall.KYNativeZFrontierPositiveQ.checked_upper_arc
