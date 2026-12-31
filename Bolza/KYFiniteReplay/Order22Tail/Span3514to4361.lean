/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Tail.Visits3514to3686
import Bolza.KYFiniteReplay.Order22Tail.Visits3687to3817
import Bolza.KYFiniteReplay.Order22Tail.Visits3818to3958
import Bolza.KYFiniteReplay.Order22Tail.Visits3959to4076
import Bolza.KYFiniteReplay.Order22Tail.Visits4077to4227
import Bolza.KYFiniteReplay.Order22Tail.Visits4228to4361

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Tail.Span3514to4361

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Boundaries

def visits : List Visit :=
    Visits3514to3686.visits
    ++ Visits3687to3817.visits
    ++ Visits3818to3958.visits
    ++ Visits3959to4076.visits
    ++ Visits4077to4227.visits
    ++ Visits4228to4361.visits

def leaves : List Box :=
    Visits3514to3686.leaves
    ++ Visits3687to3817.leaves
    ++ Visits3818to3958.leaves
    ++ Visits3959to4076.leaves
    ++ Visits4077to4227.leaves
    ++ Visits4228to4361.leaves

set_option maxRecDepth 4096 in
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending3513 pending4361 visits leaves := by
  unfold visits leaves
  exact (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Visits3514to3686.segment problem physical)
      (Visits3687to3817.segment problem physical))
      (Visits3818to3958.segment problem physical))
      (Visits3959to4076.segment problem physical))
      (Visits4077to4227.segment problem physical))
      (Visits4228to4361.segment problem physical))

end Bolza.KYFiniteReplay.Order22Tail.Span3514to4361

#print axioms Bolza.KYFiniteReplay.Order22Tail.Span3514to4361.segment
