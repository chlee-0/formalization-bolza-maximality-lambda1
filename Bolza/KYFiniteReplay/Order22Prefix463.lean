/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches313to463.Visits313to346
import Bolza.KYFiniteReplay.Order22Batches313to463.Visits347to378
import Bolza.KYFiniteReplay.Order22Batches313to463.Visits379to427
import Bolza.KYFiniteReplay.Order22Batches313to463.Visits428to463

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Prefix463

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult_sound)
open Order22Batches313to463.Data

def pending463 : List Cell := Order22Batches313to463.Data.pending463

def visits : List Visit :=
  ((((Order22Prefix312.visits ++ visits313to346) ++ visits347to378) ++ visits379to427) ++ visits428to463)

def leaves : List Box :=
  ((((Order22Prefix312.leaves ++ leaves313to346) ++ leaves347to378) ++ leaves379to427) ++ leaves428to463)

/-- Join the consecutive checked batches to the existing preorder prefix. -/
theorem checked_prefix463 (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data RootCover.roots pending463 visits leaves := by
  have segment313to346 : Segment problem Order22Data.data
      pending312 pending346 visits313to346 leaves313to346 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound Order22Batches313to463.Visits313to346.gate)
  have segment347to378 : Segment problem Order22Data.data
      pending346 pending378 visits347to378 leaves347to378 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound Order22Batches313to463.Visits347to378.gate)
  have segment379to427 : Segment problem Order22Data.data
      pending378 pending427 visits379to427 leaves379to427 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound Order22Batches313to463.Visits379to427.gate)
  have segment428to463 : Segment problem Order22Data.data
      pending427 pending463 visits428to463 leaves428to463 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound Order22Batches313to463.Visits428to463.gate)
  intro tail more h
  exact Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Order22Prefix312.checked_prefix312 problem physical) segment313to346) segment347to378) segment379to427) segment428to463 (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Prefix463

#print axioms Bolza.KYFiniteReplay.Order22Prefix463.checked_prefix463
