/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Tail.Visits4362to4584
import Bolza.KYFiniteReplay.Order22Tail.Visits4585to4811
import Bolza.KYFiniteReplay.Order22Tail.Visits4812to5097
import Bolza.KYFiniteReplay.Order22Tail.Visits5098to5254
import Bolza.KYFiniteReplay.Order22Tail.Visits5255to5566
import Bolza.KYFiniteReplay.Order22Tail.Visits5567to5983

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Tail.Span4362to5983

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Boundaries

def visits : List Visit :=
    Visits4362to4584.visits
    ++ Visits4585to4811.visits
    ++ Visits4812to5097.visits
    ++ Visits5098to5254.visits
    ++ Visits5255to5566.visits
    ++ Visits5567to5983.visits

def leaves : List Box :=
    Visits4362to4584.leaves
    ++ Visits4585to4811.leaves
    ++ Visits4812to5097.leaves
    ++ Visits5098to5254.leaves
    ++ Visits5255to5566.leaves
    ++ Visits5567to5983.leaves

set_option maxRecDepth 4096 in
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending4361 pending5983 visits leaves := by
  unfold visits leaves
  exact (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Visits4362to4584.segment problem physical)
      (Visits4585to4811.segment problem physical))
      (Visits4812to5097.segment problem physical))
      (Visits5098to5254.segment problem physical))
      (Visits5255to5566.segment problem physical))
      (Visits5567to5983.segment problem physical))

end Bolza.KYFiniteReplay.Order22Tail.Span4362to5983

#print axioms Bolza.KYFiniteReplay.Order22Tail.Span4362to5983.segment
