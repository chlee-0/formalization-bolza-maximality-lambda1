/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZSevenNodes
import Bolza.PaperSkeleton.KYGlobal.NativeInputs

/-! Certified inputs for the intrinsic KY theorem at the fixed Bolza witness. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.OctagonPositiveBallInputs

open MarkedWitness (witness)

/-- The existing seven sums supply the eight native KY inputs. -/
theorem inputs : KYBall.Inputs.KYInputs KYBall.MarkedFrameTypes.markedGeometry witness.cover :=
  NativeInputs.inputs_of_seven_sums KYBall.KYNativeZSevenNodes.seven_sums_checked

end Bolza.PaperSkeleton.KYGlobal.OctagonPositiveBallInputs

#print axioms Bolza.PaperSkeleton.KYGlobal.OctagonPositiveBallInputs.inputs
