/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierCell

/-! Upper-arc frontier data, case `jet -1`,
root `t-1:1:0`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierLowerTLeft10

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (tLower)

private def base : Box := rootBox 1 0

def tree : SplitTree :=
  (.bisect 1 (.bisect 1 (.bisect 1 (.bisect 1 .leaf .leaf) .leaf) (.bisect 1 .leaf (.bisect 0 .leaf .leaf))) (.bisect 1 (.bisect 0 (.bisect 1 .leaf .leaf) (.bisect 1 .leaf .leaf)) (.bisect 0 (.bisect 1 .leaf .leaf) (.bisect 0 .leaf .leaf))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_000 : checkCell true false tLower ((((base.half 1 true).half 1 true).half 1 true).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_001 : checkCell true false tLower ((((base.half 1 true).half 1 true).half 1 true).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_002 : checkCell true false tLower (((base.half 1 true).half 1 true).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_003 : checkCell true false tLower (((base.half 1 true).half 1 false).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_004 : checkCell true false tLower ((((base.half 1 true).half 1 false).half 1 false).half 0 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_005 : checkCell true false tLower ((((base.half 1 true).half 1 false).half 1 false).half 0 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_006 : checkCell true false tLower ((((base.half 1 false).half 1 true).half 0 true).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_007 : checkCell true false tLower ((((base.half 1 false).half 1 true).half 0 true).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_008 : checkCell true false tLower ((((base.half 1 false).half 1 true).half 0 false).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_009 : checkCell true false tLower ((((base.half 1 false).half 1 true).half 0 false).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_010 : checkCell true false tLower ((((base.half 1 false).half 1 false).half 0 true).half 1 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_011 : checkCell true false tLower ((((base.half 1 false).half 1 false).half 0 true).half 1 false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_012 : checkCell true false tLower ((((base.half 1 false).half 1 false).half 0 false).half 0 true) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem leaf_013 : checkCell true false tLower ((((base.half 1 false).half 1 false).half 0 false).half 0 false) = true := by
  decide +kernel

theorem allLeaves : AllLeaves (fun cell => checkCell true false tLower cell = true)
    (rootBox 1 0) tree :=
  ⟨⟨⟨⟨leaf_000, leaf_001⟩, leaf_002⟩, ⟨leaf_003, ⟨leaf_004, leaf_005⟩⟩⟩, ⟨⟨⟨leaf_006, leaf_007⟩, ⟨leaf_008, leaf_009⟩⟩, ⟨⟨leaf_010, leaf_011⟩, ⟨leaf_012, leaf_013⟩⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierLowerTLeft10

#print axioms Bolza.KYBall.KYNativeZFrontierLowerTLeft10.allLeaves
