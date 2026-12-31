/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Tail.Visits464to646
import Bolza.KYFiniteReplay.Order22Tail.Visits647to803
import Bolza.KYFiniteReplay.Order22Tail.Visits804to974
import Bolza.KYFiniteReplay.Order22Tail.Visits975to1086
import Bolza.KYFiniteReplay.Order22Tail.Visits1087to1253
import Bolza.KYFiniteReplay.Order22Tail.Visits1254to1432

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Tail.Span464to1432

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Boundaries

def visits : List Visit :=
    Visits464to646.visits
    ++ Visits647to803.visits
    ++ Visits804to974.visits
    ++ Visits975to1086.visits
    ++ Visits1087to1253.visits
    ++ Visits1254to1432.visits

def leaves : List Box :=
    Visits464to646.leaves
    ++ Visits647to803.leaves
    ++ Visits804to974.leaves
    ++ Visits975to1086.leaves
    ++ Visits1087to1253.leaves
    ++ Visits1254to1432.leaves

set_option maxRecDepth 4096 in
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending463 pending1432 visits leaves := by
  unfold visits leaves
  exact (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Visits464to646.segment problem physical)
      (Visits647to803.segment problem physical))
      (Visits804to974.segment problem physical))
      (Visits975to1086.segment problem physical))
      (Visits1087to1253.segment problem physical))
      (Visits1254to1432.segment problem physical))

end Bolza.KYFiniteReplay.Order22Tail.Span464to1432

#print axioms Bolza.KYFiniteReplay.Order22Tail.Span464to1432.segment
