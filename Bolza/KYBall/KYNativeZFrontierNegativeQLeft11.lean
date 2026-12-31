/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierCell

/-! Upper-arc frontier data, case `jet -1`,
root `q-1:1:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierNegativeQLeft11

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qMinus)

private def base : Box := rootBox 1 1

def tree : SplitTree :=
  (.bisect 0 (.bisect 0 (.bisect 1 .leaf .leaf) (.bisect 1 .leaf .leaf)) (.bisect 0 (.bisect 1 .leaf .leaf) (.bisect 1 .leaf .leaf)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_000 : checkCell false false qMinus (((base.half 0 true).half 0 true).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_001 : checkCell false false qMinus (((base.half 0 true).half 0 true).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_002 : checkCell false false qMinus (((base.half 0 true).half 0 false).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_003 : checkCell false false qMinus (((base.half 0 true).half 0 false).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_004 : checkCell false false qMinus (((base.half 0 false).half 0 true).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_005 : checkCell false false qMinus (((base.half 0 false).half 0 true).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_006 : checkCell false false qMinus (((base.half 0 false).half 0 false).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_007 : checkCell false false qMinus (((base.half 0 false).half 0 false).half 1 false) = true := by
  decide +kernel

theorem allLeaves : AllLeaves (fun cell => checkCell false false qMinus cell = true)
    (rootBox 1 1) tree :=
  ⟨⟨⟨leaf_000, leaf_001⟩, ⟨leaf_002, leaf_003⟩⟩, ⟨⟨leaf_004, leaf_005⟩, ⟨leaf_006, leaf_007⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierNegativeQLeft11

#print axioms Bolza.KYBall.KYNativeZFrontierNegativeQLeft11.allLeaves
