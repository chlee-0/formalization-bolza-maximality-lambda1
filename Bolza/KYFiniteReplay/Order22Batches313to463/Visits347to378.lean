/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches313to463.Data
import Bolza.KYFiniteReplay.Order22PrefixChunks

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Batches313to463.Visits347to378

open Bolza.KYFiniteReplay.Order22Batches313to463.Data
open Order22OpeningCheck (compareResult)

open Order22PrefixChunks (stackAfter append_run)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
set_option Elab.async false

private def stack354 := stackAfter (visits347to378.take 8) pending346

private theorem run347to354 :
    ReplayIntegerCheck.run Order22Data.data (visits347to378.take 8) pending346 =
      some (stack354, leaves347to378.take 7) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private def stack361 := stackAfter ((visits347to378.drop 8).take 7) stack354

private theorem run355to361 :
    ReplayIntegerCheck.run Order22Data.data ((visits347to378.drop 8).take 7) stack354 =
      some (stack361, (leaves347to378.drop 7).take 6) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private def stack369 := stackAfter ((visits347to378.drop 15).take 8) stack361

private theorem run362to369 :
    ReplayIntegerCheck.run Order22Data.data ((visits347to378.drop 15).take 8) stack361 =
      some (stack369, (leaves347to378.drop 13).take 6) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

private theorem run370to378 :
    ReplayIntegerCheck.run Order22Data.data (visits347to378.drop 23) stack369 =
      some (pending378, leaves347to378.drop 19) := by
  apply Order22OpeningCheck.compareResult_sound
  decide +kernel

theorem gate :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits347to378 pending346)
      pending378 leaves347to378 = true := by
  have h := append_run (append_run (append_run run347to354 run355to361) run362to369) run370to378
  change ReplayIntegerCheck.run Order22Data.data visits347to378 pending346 =
    some (pending378, leaves347to378) at h
  rw [h] <;> decide +kernel

end Bolza.KYFiniteReplay.Order22Batches313to463.Visits347to378

#print axioms Bolza.KYFiniteReplay.Order22Batches313to463.Visits347to378.gate
