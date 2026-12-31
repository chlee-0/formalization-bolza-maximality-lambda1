/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Tail.PrefixJoin
import Bolza.KYFiniteReplay.Order22Tail.Span464to1432
import Bolza.KYFiniteReplay.Order22Tail.Span1433to2418
import Bolza.KYFiniteReplay.Order22Tail.Span2419to3513
import Bolza.KYFiniteReplay.Order22Tail.Span3514to4361
import Bolza.KYFiniteReplay.Order22Tail.Span4362to5983
import Bolza.KYFiniteReplay.Order22Tail.Span5984to6936

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22CompleteReplay

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22Tail.Boundaries

set_option maxRecDepth 8192 in
theorem checked (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Replay.Checked problem Order22Data.data RootCover.roots
      (Order22Prefix463.visits ++ Order22Tail.Span464to1432.visits ++
      Order22Tail.Span1433to2418.visits ++
      Order22Tail.Span2419to3513.visits ++
      Order22Tail.Span3514to4361.visits ++
      Order22Tail.Span4362to5983.visits ++
      Order22Tail.Span5984to6936.visits)
      (Order22Prefix463.leaves ++ Order22Tail.Span464to1432.leaves ++
      Order22Tail.Span1433to2418.leaves ++
      Order22Tail.Span2419to3513.leaves ++
      Order22Tail.Span3514to4361.leaves ++
      Order22Tail.Span4362to5983.leaves ++
      Order22Tail.Span5984to6936.leaves) := by
  have front : Segment problem Order22Data.data RootCover.roots pending463
      Order22Prefix463.visits Order22Prefix463.leaves := by
    rw [← Order22Tail.PrefixJoin.boundary463]
    exact Order22Prefix463.checked_prefix463 problem physical
  exact Segment.finish (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append front
      (Order22Tail.Span464to1432.segment problem physical))
      (Order22Tail.Span1433to2418.segment problem physical))
      (Order22Tail.Span2419to3513.segment problem physical))
      (Order22Tail.Span3514to4361.segment problem physical))
      (Order22Tail.Span4362to5983.segment problem physical))
      (Order22Tail.Span5984to6936.segment problem physical))

open Order22PhysicalComparison (problem tests)
open Analytic (Block BlockEnclosure)
open PaperSkeleton.Theta (ThetaFamily)
open PaperSkeleton.KYGlobal.ShortestMatching (FiniteComparison)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)

/-- The native comparison from the entire replay and physical block enclosures. -/
theorem finiteComparison {T : ThetaFamily} (hT : T.surface = closedDoubleFamily)
    (blocks : ∀ (i : Nat) (B : Block), Order22Data.data.blocks[i]? = some B →
      BlockEnclosure problem B) : FiniteComparison T tests :=
  Order22PhysicalComparison.finiteComparison hT blocks (checked problem (fun _ h => h))

end Bolza.KYFiniteReplay.Order22CompleteReplay

#print axioms Bolza.KYFiniteReplay.Order22CompleteReplay.checked
#print axioms Bolza.KYFiniteReplay.Order22CompleteReplay.finiteComparison
