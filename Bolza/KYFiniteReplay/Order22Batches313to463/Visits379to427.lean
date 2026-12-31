/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches313to463.Data
import Bolza.KYFiniteReplay.Order22PrefixChunks

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Batches313to463.Visits379to427

open Bolza.KYFiniteReplay.Order22Batches313to463.Data
open Order22OpeningCheck (compareResult)

open Order22PrefixChunks (stackAfter append_run)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
set_option Elab.async false

private def stack391 := stackAfter (visits379to427.take 13) pending378

private theorem run379to391 :
    ReplayIntegerCheck.run Order22Data.data (visits379to427.take 13) pending378 =
      some (stack391, leaves379to427.take 10) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private theorem run392to427 :
    ReplayIntegerCheck.run Order22Data.data (visits379to427.drop 13) stack391 =
      some (pending427, leaves379to427.drop 10) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

theorem gate :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits379to427 pending378)
      pending427 leaves379to427 = true := by
  have h := append_run run379to391 run392to427
  change ReplayIntegerCheck.run Order22Data.data visits379to427 pending378 =
    some (pending427, leaves379to427) at h
  rw [h] <;> decide +kernel

end Bolza.KYFiniteReplay.Order22Batches313to463.Visits379to427

#print axioms Bolza.KYFiniteReplay.Order22Batches313to463.Visits379to427.gate
