/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Prefix463
import Bolza.KYFiniteReplay.Order22Tail.Boundaries
import Bolza.KYFiniteReplay.Order22PhysicalComparison

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Tail.PrefixJoin

open Basic (Problem)
open Analytic (Block BlockEnclosure)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.Theta (ThetaFamily)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible FiniteComparison)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open Replay (Checked Visit)
open ReplaySegment (Segment)
open Boundaries (pending463)
open Order22PhysicalComparison (problem tests)

theorem boundary463 : Order22Prefix463.pending463 = pending463 := by
  have h : Order22OpeningCheck.compareResult
      (some (Order22Prefix463.pending463, [])) pending463 [] = true := by
    decide +kernel
  exact congrArg Prod.fst (Option.some.inj (Order22OpeningCheck.compareResult_sound h))

/-- Attach a checked tail with empty final stack to the verified prefix. -/
theorem checked_of_tail (p : Problem)
    (physical : ∀ x, p.admissible x → Admissible x)
    {visits : List Visit} {leaves : List Box}
    (back : Segment p Order22Data.data pending463 [] visits leaves) :
    Checked p Order22Data.data RootCover.roots
      (Order22Prefix463.visits ++ visits) (Order22Prefix463.leaves ++ leaves) := by
  have front : Segment p Order22Data.data RootCover.roots pending463
      Order22Prefix463.visits Order22Prefix463.leaves := by
    rw [← boundary463]
    exact Order22Prefix463.checked_prefix463 p physical
  exact Segment.finish (Segment.append front back)

/-- The native comparison from the checked tail and physical block enclosures. -/
theorem finiteComparison_of_tail {T : ThetaFamily} (hT : T.surface = closedDoubleFamily)
    (blocks : ∀ (i : Nat) (B : Block), Order22Data.data.blocks[i]? = some B →
      BlockEnclosure problem B)
    {visits : List Visit} {leaves : List Box}
    (back : Segment problem Order22Data.data pending463 [] visits leaves) :
    FiniteComparison T tests :=
  Order22PhysicalComparison.finiteComparison hT blocks
    (checked_of_tail problem (fun _ h => h) back)

end Bolza.KYFiniteReplay.Order22Tail.PrefixJoin

#print axioms Bolza.KYFiniteReplay.Order22Tail.PrefixJoin.boundary463
#print axioms Bolza.KYFiniteReplay.Order22Tail.PrefixJoin.checked_of_tail
#print axioms Bolza.KYFiniteReplay.Order22Tail.PrefixJoin.finiteComparison_of_tail
