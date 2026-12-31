/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierUpperTLeft01Part00
import Bolza.KYBall.KYNativeZFrontierUpperTLeft01Part01
import Bolza.KYBall.KYNativeZFrontierUpperTLeft01Part02
import Bolza.KYBall.KYNativeZFrontierUpperTLeft01Part03
import Bolza.KYBall.KYNativeZFrontierUpperTLeft01Part04
import Bolza.KYBall.KYNativeZFrontierUpperTLeft01Part05

/-! Upper-arc `jet -1` split tree, root `t-1:0:1`. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierUpperTLeft01

open S33PsiIntervalArithmetic (Box SplitTree)
open KYNativeZFrontierPartition (AllLeaves rootBox)
open KYNativeZFrontierCell (checkCell)
open KYNativeZFrontierJetCheck (tUpper)

def tree : SplitTree :=
  (.bisect 0 (.bisect 1 KYNativeZFrontierUpperTLeft01Part00.tree (.bisect 1
    KYNativeZFrontierUpperTLeft01Part01.tree KYNativeZFrontierUpperTLeft01Part02.tree)) (.bisect 1
    KYNativeZFrontierUpperTLeft01Part03.tree (.bisect 1 KYNativeZFrontierUpperTLeft01Part04.tree
    KYNativeZFrontierUpperTLeft01Part05.tree)))

theorem allLeaves : AllLeaves (fun cell => checkCell true false tUpper cell = true) (rootBox 0 1) tree :=
  ⟨⟨KYNativeZFrontierUpperTLeft01Part00.allLeaves, ⟨KYNativeZFrontierUpperTLeft01Part01.allLeaves,
    KYNativeZFrontierUpperTLeft01Part02.allLeaves⟩⟩, ⟨KYNativeZFrontierUpperTLeft01Part03.allLeaves,
    ⟨KYNativeZFrontierUpperTLeft01Part04.allLeaves, KYNativeZFrontierUpperTLeft01Part05.allLeaves⟩⟩⟩

end Bolza.KYBall.KYNativeZFrontierUpperTLeft01

#print axioms Bolza.KYBall.KYNativeZFrontierUpperTLeft01.allLeaves
