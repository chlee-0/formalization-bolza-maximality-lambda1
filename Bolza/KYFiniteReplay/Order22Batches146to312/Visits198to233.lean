/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches146to312.Data
import Bolza.KYFiniteReplay.Order22PrefixChunks

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Batches146to312.Visits198to233

open Bolza.KYFiniteReplay.Order22Batches146to312.Data
open Order22OpeningCheck (compareResult)

open Order22PrefixChunks (stackAfter append_run)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
set_option Elab.async false

private def stack216 := stackAfter (visits198to233.take 19) pending197

private theorem run198to216 :
    ReplayIntegerCheck.run Order22Data.data (visits198to233.take 19) pending197 =
      some (stack216, leaves198to233.take 15) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private theorem run217to233 :
    ReplayIntegerCheck.run Order22Data.data (visits198to233.drop 19) stack216 =
      some (pending233, leaves198to233.drop 15) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

theorem gate :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits198to233 pending197)
      pending233 leaves198to233 = true := by
  have h := append_run run198to216 run217to233
  change ReplayIntegerCheck.run Order22Data.data visits198to233 pending197 =
    some (pending233, leaves198to233) at h
  rw [h] <;> decide +kernel

end Bolza.KYFiniteReplay.Order22Batches146to312.Visits198to233

#print axioms Bolza.KYFiniteReplay.Order22Batches146to312.Visits198to233.gate
