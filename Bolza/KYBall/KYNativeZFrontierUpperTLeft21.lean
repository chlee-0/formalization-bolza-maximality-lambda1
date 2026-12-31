/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21Part00
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21Part01
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21Part02
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21Part03
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21Part04
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21Part05
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21Part06
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21Part07
import Bolza.KYBall.KYNativeZFrontierUpperTLeft21Part08

/-! Upper-arc `jet -1` split tree, root `t-1:2:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierUpperTLeft21

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (tUpper)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTLeft21Part00.tree (.bisect 0
    KYNativeZFrontierUpperTLeft21Part01.tree (.bisect 1 KYNativeZFrontierUpperTLeft21Part02.tree
    KYNativeZFrontierUpperTLeft21Part03.tree))) (.bisect 1 KYNativeZFrontierUpperTLeft21Part04.tree
    (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTLeft21Part05.tree
    KYNativeZFrontierUpperTLeft21Part06.tree) (.bisect 1 KYNativeZFrontierUpperTLeft21Part07.tree
    KYNativeZFrontierUpperTLeft21Part08.tree))))

theorem allLeaves : AllLeaves (fun cell => checkCell true false tUpper cell = true) (rootBox 2 1) tree :=
  ⟨⟨KYNativeZFrontierUpperTLeft21Part00.allLeaves, ⟨KYNativeZFrontierUpperTLeft21Part01.allLeaves,
    ⟨KYNativeZFrontierUpperTLeft21Part02.allLeaves, KYNativeZFrontierUpperTLeft21Part03.allLeaves⟩⟩⟩,
    ⟨KYNativeZFrontierUpperTLeft21Part04.allLeaves, ⟨⟨KYNativeZFrontierUpperTLeft21Part05.allLeaves,
    KYNativeZFrontierUpperTLeft21Part06.allLeaves⟩, ⟨KYNativeZFrontierUpperTLeft21Part07.allLeaves,
    KYNativeZFrontierUpperTLeft21Part08.allLeaves⟩⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierUpperTLeft21

#print axioms Bolza.KYBall.KYNativeZFrontierUpperTLeft21.allLeaves
