/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches313to463.Data
import Bolza.KYFiniteReplay.Order22PrefixChunks

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Batches313to463.Visits313to346

open Bolza.KYFiniteReplay.Order22Batches313to463.Data
open Order22OpeningCheck (compareResult)

open Order22PrefixChunks (stackAfter append_run)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
set_option Elab.async false

private def stack326 := stackAfter (visits313to346.take 14) pending312

private theorem run313to326 :
    ReplayIntegerCheck.run Order22Data.data (visits313to346.take 14) pending312 =
      some (stack326, leaves313to346.take 11) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private def stack336 := stackAfter ((visits313to346.drop 14).take 10) stack326

private theorem run327to336 :
    ReplayIntegerCheck.run Order22Data.data ((visits313to346.drop 14).take 10) stack326 =
      some (stack336, (leaves313to346.drop 11).take 9) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private theorem run337to346 :
    ReplayIntegerCheck.run Order22Data.data (visits313to346.drop 24) stack336 =
      some (pending346, leaves313to346.drop 20) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

theorem gate :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits313to346 pending312)
      pending346 leaves313to346 = true := by
  have h := append_run (append_run run313to326 run327to336) run337to346
  change ReplayIntegerCheck.run Order22Data.data visits313to346 pending312 =
    some (pending346, leaves313to346) at h
  rw [h] <;> decide +kernel

end Bolza.KYFiniteReplay.Order22Batches313to463.Visits313to346

#print axioms Bolza.KYFiniteReplay.Order22Batches313to463.Visits313to346.gate
