/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part00
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part01
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part02
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part03
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part04
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part05
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part06
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part07
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part08
import Bolza.KYBall.KYNativeZFrontierUpperTLeft31Part09

/-! Upper-arc `jet -1` split tree, root `t-1:3:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierUpperTLeft31

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (tUpper)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTLeft31Part00.tree (.bisect 0 (.bisect 1
    KYNativeZFrontierUpperTLeft31Part01.tree KYNativeZFrontierUpperTLeft31Part02.tree) (.bisect 1
    KYNativeZFrontierUpperTLeft31Part03.tree KYNativeZFrontierUpperTLeft31Part04.tree))) (.bisect 1
    KYNativeZFrontierUpperTLeft31Part05.tree (.bisect 0 (.bisect 1
    KYNativeZFrontierUpperTLeft31Part06.tree KYNativeZFrontierUpperTLeft31Part07.tree) (.bisect 1
    KYNativeZFrontierUpperTLeft31Part08.tree KYNativeZFrontierUpperTLeft31Part09.tree))))

theorem allLeaves : AllLeaves (fun cell => checkCell true false tUpper cell = true) (rootBox 3 1) tree :=
  ⟨⟨KYNativeZFrontierUpperTLeft31Part00.allLeaves, ⟨⟨KYNativeZFrontierUpperTLeft31Part01.allLeaves,
    KYNativeZFrontierUpperTLeft31Part02.allLeaves⟩, ⟨KYNativeZFrontierUpperTLeft31Part03.allLeaves,
    KYNativeZFrontierUpperTLeft31Part04.allLeaves⟩⟩⟩, ⟨KYNativeZFrontierUpperTLeft31Part05.allLeaves,
    ⟨⟨KYNativeZFrontierUpperTLeft31Part06.allLeaves, KYNativeZFrontierUpperTLeft31Part07.allLeaves⟩,
    ⟨KYNativeZFrontierUpperTLeft31Part08.allLeaves, KYNativeZFrontierUpperTLeft31Part09.allLeaves⟩⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierUpperTLeft31

#print axioms Bolza.KYBall.KYNativeZFrontierUpperTLeft31.allLeaves
