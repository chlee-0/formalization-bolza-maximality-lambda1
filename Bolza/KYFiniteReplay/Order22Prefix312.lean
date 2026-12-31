/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Batches146to312.Visits146to197
import Bolza.KYFiniteReplay.Order22Batches146to312.Visits198to233
import Bolza.KYFiniteReplay.Order22Batches146to312.Visits234to270
import Bolza.KYFiniteReplay.Order22Batches146to312.Visits271to312

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Prefix312

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult_sound)
open Order22Batches146to312.Data

def pending312 : List Cell := Order22Batches146to312.Data.pending312

def visits : List Visit :=
  ((((Order22Prefix145.visits ++ visits146to197) ++ visits198to233) ++ visits234to270) ++ visits271to312)

def leaves : List Box :=
  ((((Order22Prefix145.leaves ++ leaves146to197) ++ leaves198to233) ++ leaves234to270) ++ leaves271to312)

/-- Join the consecutive checked batches to the existing preorder prefix. -/
theorem checked_prefix312 (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data RootCover.roots pending312 visits leaves := by
  have segment146to197 : Segment problem Order22Data.data
      pending145 pending197 visits146to197 leaves146to197 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound Order22Batches146to312.Visits146to197.gate)
  have segment198to233 : Segment problem Order22Data.data
      pending197 pending233 visits198to233 leaves198to233 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound Order22Batches146to312.Visits198to233.gate)
  have segment234to270 : Segment problem Order22Data.data
      pending233 pending270 visits234to270 leaves234to270 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound Order22Batches146to312.Visits234to270.gate)
  have segment271to312 : Segment problem Order22Data.data
      pending270 pending312 visits271to312 leaves271to312 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound Order22Batches146to312.Visits271to312.gate)
  intro tail more h
  exact Segment.append
    (Segment.append
      (Segment.append
        (Segment.append
          (Order22Prefix145.checked_prefix145 problem physical) segment146to197) segment198to233) segment234to270) segment271to312 (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Prefix312

#print axioms Bolza.KYFiniteReplay.Order22Prefix312.checked_prefix312
