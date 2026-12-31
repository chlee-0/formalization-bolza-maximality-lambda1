/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierPositiveQRight10Part00
import Bolza.KYBall.KYNativeZFrontierPositiveQRight10Part01
import Bolza.KYBall.KYNativeZFrontierPositiveQRight10Part02
import Bolza.KYBall.KYNativeZFrontierPositiveQRight10Part03
import Bolza.KYBall.KYNativeZFrontierPositiveQRight10Part04
import Bolza.KYBall.KYNativeZFrontierPositiveQRight10Part05
import Bolza.KYBall.KYNativeZFrontierPositiveQRight10Part06
import Bolza.KYBall.KYNativeZFrontierPositiveQRight10Part07

/-! Upper-arc `jet -1` split tree, root `q+1:1:0`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQRight10

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qPlus)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 (.bisect 0 KYNativeZFrontierPositiveQRight10Part00.tree
    KYNativeZFrontierPositiveQRight10Part01.tree) (.bisect 0 KYNativeZFrontierPositiveQRight10Part02.tree
    KYNativeZFrontierPositiveQRight10Part03.tree)) (.bisect 1 (.bisect 0
    KYNativeZFrontierPositiveQRight10Part04.tree KYNativeZFrontierPositiveQRight10Part05.tree) (.bisect 0
    KYNativeZFrontierPositiveQRight10Part06.tree KYNativeZFrontierPositiveQRight10Part07.tree)))

theorem allLeaves : AllLeaves (fun cell => checkCell false true qPlus cell = true) (rootBox 1 0) tree :=
  ⟨⟨⟨KYNativeZFrontierPositiveQRight10Part00.allLeaves,
    KYNativeZFrontierPositiveQRight10Part01.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight10Part02.allLeaves,
    KYNativeZFrontierPositiveQRight10Part03.allLeaves⟩⟩,
    ⟨⟨KYNativeZFrontierPositiveQRight10Part04.allLeaves,
    KYNativeZFrontierPositiveQRight10Part05.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight10Part06.allLeaves,
    KYNativeZFrontierPositiveQRight10Part07.allLeaves⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierPositiveQRight10

#print axioms Bolza.KYBall.KYNativeZFrontierPositiveQRight10.allLeaves
