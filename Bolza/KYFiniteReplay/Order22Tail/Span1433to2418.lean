/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Tail.Visits1433to1573
import Bolza.KYFiniteReplay.Order22Tail.Visits1574to1687
import Bolza.KYFiniteReplay.Order22Tail.Visits1688to1925
import Bolza.KYFiniteReplay.Order22Tail.Visits1926to2103
import Bolza.KYFiniteReplay.Order22Tail.Visits2104to2255
import Bolza.KYFiniteReplay.Order22Tail.Visits2256to2418

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Tail.Span1433to2418

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Boundaries

def visits : List Visit :=
    Visits1433to1573.visits
    ++ Visits1574to1687.visits
    ++ Visits1688to1925.visits
    ++ Visits1926to2103.visits
    ++ Visits2104to2255.visits
    ++ Visits2256to2418.visits

def leaves : List Box :=
    Visits1433to1573.leaves
    ++ Visits1574to1687.leaves
    ++ Visits1688to1925.leaves
    ++ Visits1926to2103.leaves
    ++ Visits2104to2255.leaves
    ++ Visits2256to2418.leaves

set_option maxRecDepth 4096 in
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending1432 pending2418 visits leaves := by
  unfold visits leaves
  exact (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Visits1433to1573.segment problem physical)
      (Visits1574to1687.segment problem physical))
      (Visits1688to1925.segment problem physical))
      (Visits1926to2103.segment problem physical))
      (Visits2104to2255.segment problem physical))
      (Visits2256to2418.segment problem physical))

end Bolza.KYFiniteReplay.Order22Tail.Span1433to2418

#print axioms Bolza.KYFiniteReplay.Order22Tail.Span1433to2418.segment
