/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part00
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part01
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part02
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part03
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part04
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part05
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part06
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part07
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part08
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part09
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part10
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part11
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part12
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part13
import Bolza.KYBall.KYNativeZFrontierPositiveQRight11Part14

/-! Upper-arc `jet -1` split tree, root `q+1:1:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierPositiveQRight11

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (qPlus)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 (.bisect 0 KYNativeZFrontierPositiveQRight11Part00.tree (.bisect 1
    KYNativeZFrontierPositiveQRight11Part01.tree KYNativeZFrontierPositiveQRight11Part02.tree)) (.bisect
    0 (.bisect 1 KYNativeZFrontierPositiveQRight11Part03.tree
    KYNativeZFrontierPositiveQRight11Part04.tree) (.bisect 1 KYNativeZFrontierPositiveQRight11Part05.tree
    KYNativeZFrontierPositiveQRight11Part06.tree))) (.bisect 1 (.bisect 0 (.bisect 1
    KYNativeZFrontierPositiveQRight11Part07.tree KYNativeZFrontierPositiveQRight11Part08.tree) (.bisect 1
    KYNativeZFrontierPositiveQRight11Part09.tree KYNativeZFrontierPositiveQRight11Part10.tree)) (.bisect
    0 (.bisect 1 KYNativeZFrontierPositiveQRight11Part11.tree
    KYNativeZFrontierPositiveQRight11Part12.tree) (.bisect 1 KYNativeZFrontierPositiveQRight11Part13.tree
    KYNativeZFrontierPositiveQRight11Part14.tree))))

theorem allLeaves : AllLeaves (fun cell => checkCell false true qPlus cell = true) (rootBox 1 1) tree :=
  ⟨⟨⟨KYNativeZFrontierPositiveQRight11Part00.allLeaves,
    ⟨KYNativeZFrontierPositiveQRight11Part01.allLeaves,
    KYNativeZFrontierPositiveQRight11Part02.allLeaves⟩⟩,
    ⟨⟨KYNativeZFrontierPositiveQRight11Part03.allLeaves,
    KYNativeZFrontierPositiveQRight11Part04.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight11Part05.allLeaves,
    KYNativeZFrontierPositiveQRight11Part06.allLeaves⟩⟩⟩,
    ⟨⟨⟨KYNativeZFrontierPositiveQRight11Part07.allLeaves,
    KYNativeZFrontierPositiveQRight11Part08.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight11Part09.allLeaves,
    KYNativeZFrontierPositiveQRight11Part10.allLeaves⟩⟩,
    ⟨⟨KYNativeZFrontierPositiveQRight11Part11.allLeaves,
    KYNativeZFrontierPositiveQRight11Part12.allLeaves⟩,
    ⟨KYNativeZFrontierPositiveQRight11Part13.allLeaves,
    KYNativeZFrontierPositiveQRight11Part14.allLeaves⟩⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierPositiveQRight11

#print axioms Bolza.KYBall.KYNativeZFrontierPositiveQRight11.allLeaves
