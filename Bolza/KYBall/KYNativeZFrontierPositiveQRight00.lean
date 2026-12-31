/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierPositiveQRight00Part00
import Bolza.KYBall.KYNativeZFrontierPositiveQRight00Part01
import Bolza.KYBall.KYNativeZFrontierPositiveQRight00Part02
import Bolza.KYBall.KYNativeZFrontierPositiveQRight00Part03
import Bolza.KYBall.KYNativeZFrontierPositiveQRight00Part04
import Bolza.KYBall.KYNativeZFrontierPositiveQRight00Part05

/-! Upper-arc `jet -1` split tree, root `q+1:0:0`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQRight00

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qPlus)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierPositiveQRight00Part00.tree
    KYNativeZFrontierPositiveQRight00Part01.tree) (.bisect 1 (.bisect 0
    KYNativeZFrontierPositiveQRight00Part02.tree KYNativeZFrontierPositiveQRight00Part03.tree) (.bisect 0
    KYNativeZFrontierPositiveQRight00Part04.tree KYNativeZFrontierPositiveQRight00Part05.tree)))

theorem allLeaves : AllLeaves (fun cell => checkCell false true qPlus cell = true) (rootBox 0 0) tree :=
  ⟨⟨KYNativeZFrontierPositiveQRight00Part00.allLeaves,
    KYNativeZFrontierPositiveQRight00Part01.allLeaves⟩,
    ⟨⟨KYNativeZFrontierPositiveQRight00Part02.allLeaves,
    KYNativeZFrontierPositiveQRight00Part03.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight00Part04.allLeaves,
    KYNativeZFrontierPositiveQRight00Part05.allLeaves⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierPositiveQRight00

#print axioms Bolza.KYBall.KYNativeZFrontierPositiveQRight00.allLeaves
