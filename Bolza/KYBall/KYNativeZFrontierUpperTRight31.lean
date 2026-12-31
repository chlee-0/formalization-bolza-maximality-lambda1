/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part00
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part01
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part02
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part03
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part04
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part05
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part06
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part07
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part08
import Bolza.KYBall.KYNativeZFrontierUpperTRight31Part09

/-! Upper-arc `jet -1` split tree, root `t+1:3:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierUpperTRight31

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (tUpper)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTRight31Part00.tree (.bisect 0 (.bisect 1
    KYNativeZFrontierUpperTRight31Part01.tree KYNativeZFrontierUpperTRight31Part02.tree) (.bisect 1
    KYNativeZFrontierUpperTRight31Part03.tree KYNativeZFrontierUpperTRight31Part04.tree))) (.bisect 1
    KYNativeZFrontierUpperTRight31Part05.tree (.bisect 0 (.bisect 1
    KYNativeZFrontierUpperTRight31Part06.tree KYNativeZFrontierUpperTRight31Part07.tree) (.bisect 1
    KYNativeZFrontierUpperTRight31Part08.tree KYNativeZFrontierUpperTRight31Part09.tree))))

theorem allLeaves : AllLeaves (fun cell => checkCell true true tUpper cell = true) (rootBox 3 1) tree :=
  ⟨⟨KYNativeZFrontierUpperTRight31Part00.allLeaves, ⟨⟨KYNativeZFrontierUpperTRight31Part01.allLeaves,
    KYNativeZFrontierUpperTRight31Part02.allLeaves⟩, ⟨KYNativeZFrontierUpperTRight31Part03.allLeaves,
    KYNativeZFrontierUpperTRight31Part04.allLeaves⟩⟩⟩, ⟨KYNativeZFrontierUpperTRight31Part05.allLeaves,
    ⟨⟨KYNativeZFrontierUpperTRight31Part06.allLeaves, KYNativeZFrontierUpperTRight31Part07.allLeaves⟩,
    ⟨KYNativeZFrontierUpperTRight31Part08.allLeaves, KYNativeZFrontierUpperTRight31Part09.allLeaves⟩⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierUpperTRight31

#print axioms Bolza.KYBall.KYNativeZFrontierUpperTRight31.allLeaves
