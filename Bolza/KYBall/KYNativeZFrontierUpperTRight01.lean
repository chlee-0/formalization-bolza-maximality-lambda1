/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierUpperTRight01Part00
import Bolza.KYBall.KYNativeZFrontierUpperTRight01Part01
import Bolza.KYBall.KYNativeZFrontierUpperTRight01Part02
import Bolza.KYBall.KYNativeZFrontierUpperTRight01Part03
import Bolza.KYBall.KYNativeZFrontierUpperTRight01Part04
import Bolza.KYBall.KYNativeZFrontierUpperTRight01Part05
import Bolza.KYBall.KYNativeZFrontierUpperTRight01Part06
import Bolza.KYBall.KYNativeZFrontierUpperTRight01Part07

/-! Upper-arc `jet -1` split tree, root `t+1:0:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierUpperTRight01

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (tUpper)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTRight01Part00.tree (.bisect 0
    KYNativeZFrontierUpperTRight01Part01.tree KYNativeZFrontierUpperTRight01Part02.tree)) (.bisect 1
    KYNativeZFrontierUpperTRight01Part03.tree (.bisect 0 (.bisect 1
    KYNativeZFrontierUpperTRight01Part04.tree KYNativeZFrontierUpperTRight01Part05.tree) (.bisect 1
    KYNativeZFrontierUpperTRight01Part06.tree KYNativeZFrontierUpperTRight01Part07.tree))))

theorem allLeaves : AllLeaves (fun cell => checkCell true true tUpper cell = true) (rootBox 0 1) tree :=
  ⟨⟨KYNativeZFrontierUpperTRight01Part00.allLeaves, ⟨KYNativeZFrontierUpperTRight01Part01.allLeaves,
    KYNativeZFrontierUpperTRight01Part02.allLeaves⟩⟩, ⟨KYNativeZFrontierUpperTRight01Part03.allLeaves,
    ⟨⟨KYNativeZFrontierUpperTRight01Part04.allLeaves, KYNativeZFrontierUpperTRight01Part05.allLeaves⟩,
    ⟨KYNativeZFrontierUpperTRight01Part06.allLeaves, KYNativeZFrontierUpperTRight01Part07.allLeaves⟩⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierUpperTRight01

#print axioms Bolza.KYBall.KYNativeZFrontierUpperTRight01.allLeaves
