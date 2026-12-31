/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part00
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part01
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part02
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part03
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part04
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part05
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part06
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part07
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part08
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part09
import Bolza.KYBall.KYNativeZFrontierPositiveQRight21Part10

/-! Upper-arc `jet -1` split tree, root `q+1:2:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQRight21

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qPlus)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 (.bisect 0 KYNativeZFrontierPositiveQRight21Part00.tree
    KYNativeZFrontierPositiveQRight21Part01.tree) (.bisect 0 (.bisect 1
    KYNativeZFrontierPositiveQRight21Part02.tree KYNativeZFrontierPositiveQRight21Part03.tree) (.bisect 1
    KYNativeZFrontierPositiveQRight21Part04.tree KYNativeZFrontierPositiveQRight21Part05.tree))) (.bisect
    1 (.bisect 0 KYNativeZFrontierPositiveQRight21Part06.tree
    KYNativeZFrontierPositiveQRight21Part07.tree) (.bisect 0 (.bisect 1
    KYNativeZFrontierPositiveQRight21Part08.tree KYNativeZFrontierPositiveQRight21Part09.tree)
    KYNativeZFrontierPositiveQRight21Part10.tree)))

theorem allLeaves : AllLeaves (fun cell => checkCell false true qPlus cell = true) (rootBox 2 1) tree :=
  ⟨⟨⟨KYNativeZFrontierPositiveQRight21Part00.allLeaves,
    KYNativeZFrontierPositiveQRight21Part01.allLeaves⟩,
    ⟨⟨KYNativeZFrontierPositiveQRight21Part02.allLeaves,
    KYNativeZFrontierPositiveQRight21Part03.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight21Part04.allLeaves,
    KYNativeZFrontierPositiveQRight21Part05.allLeaves⟩⟩⟩,
    ⟨⟨KYNativeZFrontierPositiveQRight21Part06.allLeaves,
    KYNativeZFrontierPositiveQRight21Part07.allLeaves⟩,
    ⟨⟨KYNativeZFrontierPositiveQRight21Part08.allLeaves,
    KYNativeZFrontierPositiveQRight21Part09.allLeaves⟩,
    KYNativeZFrontierPositiveQRight21Part10.allLeaves⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierPositiveQRight21

#print axioms Bolza.KYBall.KYNativeZFrontierPositiveQRight21.allLeaves
