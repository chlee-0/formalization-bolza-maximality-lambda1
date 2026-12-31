/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierPositiveQRight20Part00
import Bolza.KYBall.KYNativeZFrontierPositiveQRight20Part01
import Bolza.KYBall.KYNativeZFrontierPositiveQRight20Part02
import Bolza.KYBall.KYNativeZFrontierPositiveQRight20Part03
import Bolza.KYBall.KYNativeZFrontierPositiveQRight20Part04
import Bolza.KYBall.KYNativeZFrontierPositiveQRight20Part05
import Bolza.KYBall.KYNativeZFrontierPositiveQRight20Part06
import Bolza.KYBall.KYNativeZFrontierPositiveQRight20Part07

/-! Upper-arc `jet -1` split tree, root `q+1:2:0`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQRight20

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qPlus)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 (.bisect 0 KYNativeZFrontierPositiveQRight20Part00.tree
    KYNativeZFrontierPositiveQRight20Part01.tree) (.bisect 0 KYNativeZFrontierPositiveQRight20Part02.tree
    KYNativeZFrontierPositiveQRight20Part03.tree)) (.bisect 1 (.bisect 0
    KYNativeZFrontierPositiveQRight20Part04.tree KYNativeZFrontierPositiveQRight20Part05.tree) (.bisect 0
    KYNativeZFrontierPositiveQRight20Part06.tree KYNativeZFrontierPositiveQRight20Part07.tree)))

theorem allLeaves : AllLeaves (fun cell => checkCell false true qPlus cell = true) (rootBox 2 0) tree :=
  ⟨⟨⟨KYNativeZFrontierPositiveQRight20Part00.allLeaves,
    KYNativeZFrontierPositiveQRight20Part01.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight20Part02.allLeaves,
    KYNativeZFrontierPositiveQRight20Part03.allLeaves⟩⟩,
    ⟨⟨KYNativeZFrontierPositiveQRight20Part04.allLeaves,
    KYNativeZFrontierPositiveQRight20Part05.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight20Part06.allLeaves,
    KYNativeZFrontierPositiveQRight20Part07.allLeaves⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierPositiveQRight20

#print axioms Bolza.KYBall.KYNativeZFrontierPositiveQRight20.allLeaves
