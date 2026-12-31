/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22IntegerSegment

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22IntegerContinuation

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)

/-! Order-22 visits and boundary cells. -/

def visits32to44 : List Visit := [
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1482 / 4096, 1683 / 4096, 1683 / 4096]⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .trial 13 125 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .trial 13 123 LeafCutoff.upper⟩,
  ⟨[], .trial 13 109 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending44 : List Cell :=
  Order22IntegerSegment.pending31.drop 5

def leaves32to44 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![2, 3, 3]⟩, ![⟨1403 / 4096, 1482 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 3, 3]⟩, ![⟨1403 / 4096, 1482 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 3, 3]⟩, ![⟨1403 / 4096, 1482 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 3, 3]⟩, ![⟨1403 / 4096, 1482 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 600000000 in
theorem gate32to44 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits32to44 Order22IntegerSegment.pending31)
      pending44 leaves32to44 = true := by
  decide +kernel

def visits45to65 : List Visit := [
  ⟨[], .splitTwists ![1482 / 4096, 1683 / 4096, 1683 / 4096]⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1522 / 4096, 1622 / 4096, 1622 / 4096]⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .trial 13 142 LeafCutoff.upper⟩,
  ⟨[], .trial 13 142 LeafCutoff.upper⟩,
  ⟨[], .trial 13 109 LeafCutoff.upper⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .trial 13 125 LeafCutoff.upper⟩,
  ⟨[], .trial 13 109 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending65 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 800, ![7, 7, 7]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩] ++ pending44.drop 1

def leaves45to65 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1403 / 4096, 1482 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1403 / 4096, 1482 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1403 / 4096, 1482 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1403 / 4096, 1482 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 6, 6]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 6, 7]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 7, 7]⟩, ![⟨1482 / 4096, 1522 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 7, 7]⟩, ![⟨1482 / 4096, 1522 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 7, 7]⟩, ![⟨1482 / 4096, 1522 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 7, 7]⟩, ![⟨1482 / 4096, 1522 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 7, 7]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 7, 7]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 7, 7]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 7, 7]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 600000000 in
theorem gate45to65 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits45to65 pending44)
      pending65 leaves45to65 = true := by
  decide +kernel

open Order22IntegerSegment (visits11to23 visits24to31 leaves11to23 leaves24to31)

def visits : List Visit :=
  ((((Order22Data.openingVisits ++ visits11to23) ++ visits24to31) ++ visits32to44) ++ visits45to65)

def leaves : List Box :=
  ((((Order22OpeningCheck.openingLeaves ++ leaves11to23) ++ leaves24to31) ++ leaves32to44) ++
    leaves45to65)

/-- The next two batches continue the same preorder from visit 31. -/
theorem checked_prefix65 (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data RootCover.roots pending65 visits leaves := by
  have first : Segment problem Order22Data.data Order22IntegerSegment.pending31 pending44
      visits32to44 leaves32to44 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate32to44)
  have second : Segment problem Order22Data.data pending44 pending65 visits45to65 leaves45to65 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate45to65)
  intro tail more h
  exact Segment.append
    (Segment.append (Order22IntegerSegment.checked_prefix31 problem physical) first) second
    (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22IntegerContinuation

#print axioms Bolza.KYFiniteReplay.Order22IntegerContinuation.gate32to44
#print axioms Bolza.KYFiniteReplay.Order22IntegerContinuation.gate45to65
#print axioms Bolza.KYFiniteReplay.Order22IntegerContinuation.checked_prefix65
