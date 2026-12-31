/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches146to312.Data
import Bolza.KYFiniteReplay.Order22PrefixChunks

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Batches146to312.Visits234to270

open Bolza.KYFiniteReplay.Order22Batches146to312.Data
open Order22OpeningCheck (compareResult)

open Order22PrefixChunks (stackAfter append_run)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
set_option Elab.async false

private def stack249 := stackAfter (visits234to270.take 16) pending233

private theorem run234to249 :
    ReplayIntegerCheck.run Order22Data.data (visits234to270.take 16) pending233 =
      some (stack249, leaves234to270.take 11) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private def stack261 := stackAfter ((visits234to270.drop 16).take 12) stack249

private theorem run250to261 :
    ReplayIntegerCheck.run Order22Data.data ((visits234to270.drop 16).take 12) stack249 =
      some (stack261, (leaves234to270.drop 11).take 8) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private theorem run262to270 :
    ReplayIntegerCheck.run Order22Data.data (visits234to270.drop 28) stack261 =
      some (pending270, leaves234to270.drop 19) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

theorem gate :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits234to270 pending233)
      pending270 leaves234to270 = true := by
  have h := append_run (append_run run234to249 run250to261) run262to270
  change ReplayIntegerCheck.run Order22Data.data visits234to270 pending233 =
    some (pending270, leaves234to270) at h
  rw [h] <;> decide +kernel

end Bolza.KYFiniteReplay.Order22Batches146to312.Visits234to270

#print axioms Bolza.KYFiniteReplay.Order22Batches146to312.Visits234to270.gate
