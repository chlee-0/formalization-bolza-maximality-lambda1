/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part00
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part01
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part02
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part03
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part04
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part05
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part06
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part07
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part08
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part09
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part10
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part11
import Bolza.KYBall.KYNativeZFrontierUpperTRight11Part12

/-! Upper-arc `jet -1` split tree, root `t+1:1:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierUpperTRight11

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (tUpper)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTRight11Part00.tree (.bisect 0 (.bisect 1
    KYNativeZFrontierUpperTRight11Part01.tree KYNativeZFrontierUpperTRight11Part02.tree) (.bisect 1
    KYNativeZFrontierUpperTRight11Part03.tree (.bisect 0 KYNativeZFrontierUpperTRight11Part04.tree
    KYNativeZFrontierUpperTRight11Part05.tree)))) (.bisect 1 KYNativeZFrontierUpperTRight11Part06.tree
    (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTRight11Part07.tree (.bisect 0
    KYNativeZFrontierUpperTRight11Part08.tree KYNativeZFrontierUpperTRight11Part09.tree)) (.bisect 1
    KYNativeZFrontierUpperTRight11Part10.tree (.bisect 0 KYNativeZFrontierUpperTRight11Part11.tree
    KYNativeZFrontierUpperTRight11Part12.tree)))))

theorem allLeaves : AllLeaves (fun cell => checkCell true true tUpper cell = true) (rootBox 1 1) tree :=
  ⟨⟨KYNativeZFrontierUpperTRight11Part00.allLeaves, ⟨⟨KYNativeZFrontierUpperTRight11Part01.allLeaves,
    KYNativeZFrontierUpperTRight11Part02.allLeaves⟩, ⟨KYNativeZFrontierUpperTRight11Part03.allLeaves,
    ⟨KYNativeZFrontierUpperTRight11Part04.allLeaves, KYNativeZFrontierUpperTRight11Part05.allLeaves⟩⟩⟩⟩,
    ⟨KYNativeZFrontierUpperTRight11Part06.allLeaves, ⟨⟨KYNativeZFrontierUpperTRight11Part07.allLeaves,
    ⟨KYNativeZFrontierUpperTRight11Part08.allLeaves, KYNativeZFrontierUpperTRight11Part09.allLeaves⟩⟩,
    ⟨KYNativeZFrontierUpperTRight11Part10.allLeaves, ⟨KYNativeZFrontierUpperTRight11Part11.allLeaves,
    KYNativeZFrontierUpperTRight11Part12.allLeaves⟩⟩⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierUpperTRight11

#print axioms Bolza.KYBall.KYNativeZFrontierUpperTRight11.allLeaves
