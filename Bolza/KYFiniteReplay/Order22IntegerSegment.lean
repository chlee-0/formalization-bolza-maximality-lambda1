/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22OpeningCheck
import Bolza.KYFiniteReplay.ReplayIntegerCheck

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22IntegerSegment

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)

/-! These visits follow the ten-visit prefix in the order-22 cutoff tree. -/

def visits11to23 : List Visit := [
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1319 / 4096, 1805 / 4096, 1805 / 4096]⟩,
  ⟨[], .trial 13 27 LeafCutoff.upper⟩,
  ⟨[], .trial 13 27 LeafCutoff.upper⟩,
  ⟨[], .trial 13 27 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .trial 13 63 LeafCutoff.upper⟩,
  ⟨[], .trial 13 92 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def visits24to31 : List Visit := [
  ⟨[.lower 0 (1244 / 4096)], .splitTwists ![1403 / 4096, 1805 / 4096, 1805 / 4096]⟩,
  ⟨[], .trial 13 27 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 11 LeafCutoff.upper⟩]

private def before : List Cell := TrialVisits910.pending

private def firstSplitCell : Cell := before[1]'(by decide +kernel)
private def firstChildren : List Cell :=
  TwistGeometry.children firstSplitCell ![1319 / 4096, 1805 / 4096, 1805 / 4096]

def pending23 : List Cell := before.drop 5
def leaves11to23 : List Box := firstChildren.map Cell.box

private def secondSplitCell : Cell := before[5]'(by decide +kernel)
private def secondChildren : List Cell :=
  TwistGeometry.children ((TwistGeometry.Trim.lower 0 (1244 / 4096)).apply secondSplitCell)
    ![1403 / 4096, 1805 / 4096, 1805 / 4096]

private def lengthCell : Cell := secondChildren[4]'(by decide +kernel)
private def lengthChildren : List Cell := LengthSplit.children lengthCell

def pending31 : List Cell :=
  lengthChildren.drop 2 ++ secondChildren.drop 5 ++ before.drop 6

def leaves24to31 : List Box :=
  ((secondChildren.take 4) ++ lengthChildren.take 2).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 600000000 in
theorem gate11to23 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits11to23 before)
      pending23 leaves11to23 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 600000000 in
theorem gate24to31 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits24to31 pending23)
      pending31 leaves24to31 = true := by
  decide +kernel

/-- The opening and the next two batches compose at their exact pending
cells, preserving all visits and leaves in order. -/
theorem checked_prefix31 (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data RootCover.roots pending31
      ((Order22Data.openingVisits ++ visits11to23) ++ visits24to31)
      ((Order22OpeningCheck.openingLeaves ++ leaves11to23) ++ leaves24to31) := by
  have first : Segment problem Order22Data.data before pending23 visits11to23 leaves11to23 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate11to23)
  have second : Segment problem Order22Data.data pending23 pending31 visits24to31 leaves24to31 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate24to31)
  intro tail more h
  exact Segment.append (Segment.append (Order22OpeningCheck.checked_prefix problem physical) first) second
    (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22IntegerSegment

#print axioms Bolza.KYFiniteReplay.Order22IntegerSegment.gate11to23
#print axioms Bolza.KYFiniteReplay.Order22IntegerSegment.gate24to31
#print axioms Bolza.KYFiniteReplay.Order22IntegerSegment.checked_prefix31
