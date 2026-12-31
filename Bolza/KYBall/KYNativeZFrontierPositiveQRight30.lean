/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierPositiveQRight30Part00
import Bolza.KYBall.KYNativeZFrontierPositiveQRight30Part01
import Bolza.KYBall.KYNativeZFrontierPositiveQRight30Part02

/-! Upper-arc `jet -1` split tree, root `q+1:3:0`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQRight30

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qPlus)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierPositiveQRight30Part00.tree
    KYNativeZFrontierPositiveQRight30Part01.tree) KYNativeZFrontierPositiveQRight30Part02.tree)

theorem allLeaves : AllLeaves (fun cell => checkCell false true qPlus cell = true) (rootBox 3 0) tree :=
  ⟨⟨KYNativeZFrontierPositiveQRight30Part00.allLeaves,
    KYNativeZFrontierPositiveQRight30Part01.allLeaves⟩,
    KYNativeZFrontierPositiveQRight30Part02.allLeaves⟩

end Bolza.KYBall.KYNativeZFrontierPositiveQRight30

#print axioms Bolza.KYBall.KYNativeZFrontierPositiveQRight30.allLeaves
