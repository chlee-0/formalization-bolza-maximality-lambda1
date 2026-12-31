/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierPositiveQRight01Part00
import Bolza.KYBall.KYNativeZFrontierPositiveQRight01Part01
import Bolza.KYBall.KYNativeZFrontierPositiveQRight01Part02
import Bolza.KYBall.KYNativeZFrontierPositiveQRight01Part03
import Bolza.KYBall.KYNativeZFrontierPositiveQRight01Part04
import Bolza.KYBall.KYNativeZFrontierPositiveQRight01Part05
import Bolza.KYBall.KYNativeZFrontierPositiveQRight01Part06

/-! Upper-arc `jet -1` split tree, root `q+1:0:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQRight01

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qPlus)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierPositiveQRight01Part00.tree (.bisect 0
    KYNativeZFrontierPositiveQRight01Part01.tree KYNativeZFrontierPositiveQRight01Part02.tree)) (.bisect
    1 (.bisect 0 KYNativeZFrontierPositiveQRight01Part03.tree
    KYNativeZFrontierPositiveQRight01Part04.tree) (.bisect 0 KYNativeZFrontierPositiveQRight01Part05.tree
    KYNativeZFrontierPositiveQRight01Part06.tree)))

theorem allLeaves : AllLeaves (fun cell => checkCell false true qPlus cell = true) (rootBox 0 1) tree :=
  ⟨⟨KYNativeZFrontierPositiveQRight01Part00.allLeaves,
    ⟨KYNativeZFrontierPositiveQRight01Part01.allLeaves,
    KYNativeZFrontierPositiveQRight01Part02.allLeaves⟩⟩,
    ⟨⟨KYNativeZFrontierPositiveQRight01Part03.allLeaves,
    KYNativeZFrontierPositiveQRight01Part04.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight01Part05.allLeaves,
    KYNativeZFrontierPositiveQRight01Part06.allLeaves⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierPositiveQRight01

#print axioms Bolza.KYBall.KYNativeZFrontierPositiveQRight01.allLeaves
