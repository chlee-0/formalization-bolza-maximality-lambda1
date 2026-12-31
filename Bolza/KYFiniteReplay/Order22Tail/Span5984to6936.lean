/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Tail.Visits5984to6399
import Bolza.KYFiniteReplay.Order22Tail.Visits6400to6609
import Bolza.KYFiniteReplay.Order22Tail.Visits6610to6936

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Tail.Span5984to6936

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Boundaries

def visits : List Visit :=
    Visits5984to6399.visits
    ++ Visits6400to6609.visits
    ++ Visits6610to6936.visits

def leaves : List Box :=
    Visits5984to6399.leaves
    ++ Visits6400to6609.leaves
    ++ Visits6610to6936.leaves

set_option maxRecDepth 4096 in
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending5983 pending6936 visits leaves := by
  unfold visits leaves
  exact (Segment.append (Segment.append (Visits5984to6399.segment problem physical)
      (Visits6400to6609.segment problem physical))
      (Visits6610to6936.segment problem physical))

end Bolza.KYFiniteReplay.Order22Tail.Span5984to6936

#print axioms Bolza.KYFiniteReplay.Order22Tail.Span5984to6936.segment
