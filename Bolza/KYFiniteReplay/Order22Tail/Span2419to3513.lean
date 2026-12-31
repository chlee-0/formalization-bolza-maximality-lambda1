/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Tail.Visits2419to2601
import Bolza.KYFiniteReplay.Order22Tail.Visits2602to2791
import Bolza.KYFiniteReplay.Order22Tail.Visits2792to2981
import Bolza.KYFiniteReplay.Order22Tail.Visits2982to3127
import Bolza.KYFiniteReplay.Order22Tail.Visits3128to3325
import Bolza.KYFiniteReplay.Order22Tail.Visits3326to3513

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Tail.Span2419to3513

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Boundaries

def visits : List Visit :=
    Visits2419to2601.visits
    ++ Visits2602to2791.visits
    ++ Visits2792to2981.visits
    ++ Visits2982to3127.visits
    ++ Visits3128to3325.visits
    ++ Visits3326to3513.visits

def leaves : List Box :=
    Visits2419to2601.leaves
    ++ Visits2602to2791.leaves
    ++ Visits2792to2981.leaves
    ++ Visits2982to3127.leaves
    ++ Visits3128to3325.leaves
    ++ Visits3326to3513.leaves

set_option maxRecDepth 4096 in
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending2418 pending3513 visits leaves := by
  unfold visits leaves
  exact (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Visits2419to2601.segment problem physical)
      (Visits2602to2791.segment problem physical))
      (Visits2792to2981.segment problem physical))
      (Visits2982to3127.segment problem physical))
      (Visits3128to3325.segment problem physical))
      (Visits3326to3513.segment problem physical))

end Bolza.KYFiniteReplay.Order22Tail.Span2419to3513

#print axioms Bolza.KYFiniteReplay.Order22Tail.Span2419to3513.segment
