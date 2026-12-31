/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part00
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part01
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part02
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part03
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part04
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part05
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part06
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part07
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part08
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part09
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part10
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part11
import Bolza.KYBall.KYNativeZFrontierUpperTRight21Part12

/-! Upper-arc `jet -1` split tree, root `t+1:2:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierUpperTRight21

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (tUpper)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTRight21Part00.tree (.bisect 0 (.bisect 1
    KYNativeZFrontierUpperTRight21Part01.tree (.bisect 0 KYNativeZFrontierUpperTRight21Part02.tree
    KYNativeZFrontierUpperTRight21Part03.tree)) (.bisect 1 KYNativeZFrontierUpperTRight21Part04.tree
    (.bisect 0 KYNativeZFrontierUpperTRight21Part05.tree KYNativeZFrontierUpperTRight21Part06.tree))))
    (.bisect 1 KYNativeZFrontierUpperTRight21Part07.tree (.bisect 0 (.bisect 1
    KYNativeZFrontierUpperTRight21Part08.tree (.bisect 0 KYNativeZFrontierUpperTRight21Part09.tree
    KYNativeZFrontierUpperTRight21Part10.tree)) (.bisect 1 KYNativeZFrontierUpperTRight21Part11.tree
    KYNativeZFrontierUpperTRight21Part12.tree))))

theorem allLeaves : AllLeaves (fun cell => checkCell true true tUpper cell = true) (rootBox 2 1) tree :=
  ⟨⟨KYNativeZFrontierUpperTRight21Part00.allLeaves, ⟨⟨KYNativeZFrontierUpperTRight21Part01.allLeaves,
    ⟨KYNativeZFrontierUpperTRight21Part02.allLeaves, KYNativeZFrontierUpperTRight21Part03.allLeaves⟩⟩,
    ⟨KYNativeZFrontierUpperTRight21Part04.allLeaves, ⟨KYNativeZFrontierUpperTRight21Part05.allLeaves,
    KYNativeZFrontierUpperTRight21Part06.allLeaves⟩⟩⟩⟩, ⟨KYNativeZFrontierUpperTRight21Part07.allLeaves,
    ⟨⟨KYNativeZFrontierUpperTRight21Part08.allLeaves, ⟨KYNativeZFrontierUpperTRight21Part09.allLeaves,
    KYNativeZFrontierUpperTRight21Part10.allLeaves⟩⟩, ⟨KYNativeZFrontierUpperTRight21Part11.allLeaves,
    KYNativeZFrontierUpperTRight21Part12.allLeaves⟩⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierUpperTRight21

#print axioms Bolza.KYBall.KYNativeZFrontierUpperTRight21.allLeaves
