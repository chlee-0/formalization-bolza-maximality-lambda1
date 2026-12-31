/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierPositiveQRight31Part00
import Bolza.KYBall.KYNativeZFrontierPositiveQRight31Part01
import Bolza.KYBall.KYNativeZFrontierPositiveQRight31Part02
import Bolza.KYBall.KYNativeZFrontierPositiveQRight31Part03
import Bolza.KYBall.KYNativeZFrontierPositiveQRight31Part04

/-! Upper-arc `jet -1` split tree, root `q+1:3:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQRight31

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qPlus)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierPositiveQRight31Part00.tree (.bisect 0
    KYNativeZFrontierPositiveQRight31Part01.tree KYNativeZFrontierPositiveQRight31Part02.tree)) (.bisect
    1 KYNativeZFrontierPositiveQRight31Part03.tree KYNativeZFrontierPositiveQRight31Part04.tree))

theorem allLeaves : AllLeaves (fun cell => checkCell false true qPlus cell = true) (rootBox 3 1) tree :=
  ⟨⟨KYNativeZFrontierPositiveQRight31Part00.allLeaves,
    ⟨KYNativeZFrontierPositiveQRight31Part01.allLeaves,
    KYNativeZFrontierPositiveQRight31Part02.allLeaves⟩⟩,
    ⟨KYNativeZFrontierPositiveQRight31Part03.allLeaves,
    KYNativeZFrontierPositiveQRight31Part04.allLeaves⟩⟩

end Bolza.KYBall.KYNativeZFrontierPositiveQRight31

#print axioms Bolza.KYBall.KYNativeZFrontierPositiveQRight31.allLeaves
