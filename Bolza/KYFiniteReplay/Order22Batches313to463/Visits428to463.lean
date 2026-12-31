/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches313to463.Data
import Bolza.KYFiniteReplay.Order22PrefixChunks

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Batches313to463.Visits428to463

open Bolza.KYFiniteReplay.Order22Batches313to463.Data
open Order22OpeningCheck (compareResult)

open Order22PrefixChunks (stackAfter append_run)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
set_option Elab.async false

private def stack451 := stackAfter (visits428to463.take 24) pending427

private theorem run428to451 :
    ReplayIntegerCheck.run Order22Data.data (visits428to463.take 24) pending427 =
      some (stack451, leaves428to463.take 17) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private theorem run452to463 :
    ReplayIntegerCheck.run Order22Data.data (visits428to463.drop 24) stack451 =
      some (pending463, leaves428to463.drop 17) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

theorem gate :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits428to463 pending427)
      pending463 leaves428to463 = true := by
  have h := append_run run428to451 run452to463
  change ReplayIntegerCheck.run Order22Data.data visits428to463 pending427 =
    some (pending463, leaves428to463) at h
  rw [h] <;> decide +kernel

end Bolza.KYFiniteReplay.Order22Batches313to463.Visits428to463

#print axioms Bolza.KYFiniteReplay.Order22Batches313to463.Visits428to463.gate
