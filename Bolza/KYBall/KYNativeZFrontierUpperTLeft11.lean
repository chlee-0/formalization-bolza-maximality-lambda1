/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierUpperTLeft11Part00
import Bolza.KYBall.KYNativeZFrontierUpperTLeft11Part01
import Bolza.KYBall.KYNativeZFrontierUpperTLeft11Part02
import Bolza.KYBall.KYNativeZFrontierUpperTLeft11Part03
import Bolza.KYBall.KYNativeZFrontierUpperTLeft11Part04
import Bolza.KYBall.KYNativeZFrontierUpperTLeft11Part05

/-! Upper-arc `jet -1` split tree, root `t-1:1:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierUpperTLeft11

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (tUpper)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTLeft11Part00.tree (.bisect 0
    KYNativeZFrontierUpperTLeft11Part01.tree KYNativeZFrontierUpperTLeft11Part02.tree)) (.bisect 1
    KYNativeZFrontierUpperTLeft11Part03.tree (.bisect 0 KYNativeZFrontierUpperTLeft11Part04.tree
    KYNativeZFrontierUpperTLeft11Part05.tree)))

theorem allLeaves : AllLeaves (fun cell => checkCell true false tUpper cell = true) (rootBox 1 1) tree :=
  ⟨⟨KYNativeZFrontierUpperTLeft11Part00.allLeaves, ⟨KYNativeZFrontierUpperTLeft11Part01.allLeaves,
    KYNativeZFrontierUpperTLeft11Part02.allLeaves⟩⟩, ⟨KYNativeZFrontierUpperTLeft11Part03.allLeaves,
    ⟨KYNativeZFrontierUpperTLeft11Part04.allLeaves, KYNativeZFrontierUpperTLeft11Part05.allLeaves⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierUpperTLeft11

#print axioms Bolza.KYBall.KYNativeZFrontierUpperTLeft11.allLeaves
