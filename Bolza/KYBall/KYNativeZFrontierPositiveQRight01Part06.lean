/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierCell

/-! Upper-arc `jet -1` split tree, root `q+1:0:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQRight01Part06

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qPlus)

def base : Box := ((((rootBox 0 1).half 0 false).half 1 false).half 0 false)

def tree : SplitTree :=
  (.bisect 1 (.bisect 0 (.bisect 1 .leaf .leaf) (.bisect 1 .leaf .leaf)) (.bisect 0 (.bisect 1 (.bisect 0
    .leaf .leaf) (.bisect 0 .leaf .leaf)) (.bisect 1 (.bisect 0 .leaf .leaf) (.bisect 0 .leaf .leaf))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_00 : checkCell false true qPlus (((base.half 1 true).half 0 true).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_01 : checkCell false true qPlus (((base.half 1 true).half 0 true).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_02 : checkCell false true qPlus (((base.half 1 true).half 0 false).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_03 : checkCell false true qPlus (((base.half 1 true).half 0 false).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_04 : checkCell false true qPlus ((((base.half 1 false).half 0 true).half 1 true).half 0 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_05 : checkCell false true qPlus ((((base.half 1 false).half 0 true).half 1 true).half 0 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_06 : checkCell false true qPlus ((((base.half 1 false).half 0 true).half 1 false).half 0 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_07 : checkCell false true qPlus ((((base.half 1 false).half 0 true).half 1 false).half 0 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_08 : checkCell false true qPlus ((((base.half 1 false).half 0 false).half 1 true).half 0 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_09 : checkCell false true qPlus ((((base.half 1 false).half 0 false).half 1 true).half 0 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_10 : checkCell false true qPlus ((((base.half 1 false).half 0 false).half 1 false).half 0 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_11 : checkCell false true qPlus ((((base.half 1 false).half 0 false).half 1 false).half 0 false) = true := by
  decide +kernel

theorem allLeaves : AllLeaves (fun cell => checkCell false true qPlus cell = true) base tree :=
  ⟨⟨⟨leaf_00, leaf_01⟩, ⟨leaf_02, leaf_03⟩⟩, ⟨⟨⟨leaf_04, leaf_05⟩, ⟨leaf_06, leaf_07⟩⟩, ⟨⟨leaf_08,
    leaf_09⟩, ⟨leaf_10, leaf_11⟩⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierPositiveQRight01Part06
