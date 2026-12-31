/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches146to312.Data
import Bolza.KYFiniteReplay.Order22PrefixChunks

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Batches146to312.Visits146to197

open Bolza.KYFiniteReplay.Order22Batches146to312.Data
open Order22OpeningCheck (compareResult)

open Order22PrefixChunks (stackAfter append_run)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
set_option Elab.async false

private def stack169 := stackAfter (visits146to197.take 24) pending145

private theorem run146to169 :
    ReplayIntegerCheck.run Order22Data.data (visits146to197.take 24) pending145 =
      some (stack169, leaves146to197.take 14) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private theorem run170to197 :
    ReplayIntegerCheck.run Order22Data.data (visits146to197.drop 24) stack169 =
      some (pending197, leaves146to197.drop 14) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

theorem gate :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits146to197 pending145)
      pending197 leaves146to197 = true := by
  have h := append_run run146to169 run170to197
  change ReplayIntegerCheck.run Order22Data.data visits146to197 pending145 =
    some (pending197, leaves146to197) at h
  rw [h] <;> decide +kernel

end Bolza.KYFiniteReplay.Order22Batches146to312.Visits146to197

#print axioms Bolza.KYFiniteReplay.Order22Batches146to312.Visits146to197.gate
