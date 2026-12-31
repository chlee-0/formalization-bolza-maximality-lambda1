/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches146to312.Data
import Bolza.KYFiniteReplay.Order22PrefixChunks

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Batches146to312.Visits271to312

open Bolza.KYFiniteReplay.Order22Batches146to312.Data
open Order22OpeningCheck (compareResult)

open Order22PrefixChunks (stackAfter append_run)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
set_option Elab.async false

private def stack284 := stackAfter (visits271to312.take 14) pending270

private theorem run271to284 :
    ReplayIntegerCheck.run Order22Data.data (visits271to312.take 14) pending270 =
      some (stack284, leaves271to312.take 10) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private def stack296 := stackAfter ((visits271to312.drop 14).take 12) stack284

private theorem run285to296 :
    ReplayIntegerCheck.run Order22Data.data ((visits271to312.drop 14).take 12) stack284 =
      some (stack296, (leaves271to312.drop 10).take 9) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private theorem run297to312 :
    ReplayIntegerCheck.run Order22Data.data (visits271to312.drop 26) stack296 =
      some (pending312, leaves271to312.drop 19) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

theorem gate :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits271to312 pending270)
      pending312 leaves271to312 = true := by
  have h := append_run (append_run run271to284 run285to296) run297to312
  change ReplayIntegerCheck.run Order22Data.data visits271to312 pending270 =
    some (pending312, leaves271to312) at h
  rw [h] <;> decide +kernel

end Bolza.KYFiniteReplay.Order22Batches146to312.Visits271to312

#print axioms Bolza.KYFiniteReplay.Order22Batches146to312.Visits271to312.gate
