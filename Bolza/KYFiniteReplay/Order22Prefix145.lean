/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22IntegerContinuation

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Prefix145

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)

/-! Order-22 visits and boundary cells. -/

def visits66to91 : List Visit := [
  ⟨[], .splitTwists ![1522 / 4096, 1622 / 4096, 1622 / 4096]⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 13 48 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 13 144 LeafCutoff.upper⟩,
  ⟨[], .trial 13 142 LeafCutoff.upper⟩,
  ⟨[], .trial 13 142 LeafCutoff.upper⟩,
  ⟨[], .trial 13 75 LeafCutoff.upper⟩,
  ⟨[], .trial 13 63 LeafCutoff.upper⟩,
  ⟨[], .trial 13 92 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .trial 13 63 LeafCutoff.upper⟩,
  ⟨[], .trial 13 92 LeafCutoff.upper⟩,
  ⟨[], .trial 13 111 LeafCutoff.upper⟩,
  ⟨[], .trial 13 43 LeafCutoff.upper⟩,
  ⟨[], .trial 13 127 LeafCutoff.upper⟩,
  ⟨[], .trial 13 43 LeafCutoff.upper⟩]

def pending91 : List Cell :=
  Order22IntegerContinuation.pending65.drop 10

def leaves66to91 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 800, ![7, 7, 7]⟩, ![⟨1482 / 4096, 1522 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![7, 7, 7]⟩, ![⟨1482 / 4096, 1522 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![7, 7, 7]⟩, ![⟨1482 / 4096, 1522 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![7, 7, 7]⟩, ![⟨1482 / 4096, 1522 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![14, 14, 14]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![14, 14, 15]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![14, 15, 15]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![15, 15, 15]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![7, 7, 7]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![7, 7, 7]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![7, 7, 7]⟩, ![⟨1522 / 4096, 1562 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩, ⟨1622 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 3, 3]⟩, ![⟨1482 / 4096, 1562 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 1, 1]⟩, ![⟨1403 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 1, 1]⟩, ![⟨1403 / 4096, 1562 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 1, 1]⟩, ![⟨1403 / 4096, 1562 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1077 / 4096, 1562 / 4096⟩, ⟨1077 / 4096, 1562 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1077 / 4096, 1562 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩, ⟨1077 / 4096, 1562 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 600000000 in
theorem gate66to91 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits66to91 Order22IntegerContinuation.pending65)
      pending91 leaves66to91 = true := by
  decide +kernel

def visits92to117 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .splitTwists ![1805 / 4096, 1805 / 4096, 1805 / 4096]⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 13 59 LeafCutoff.upper⟩,
  ⟨[], .trial 13 59 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 13 59 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1683 / 4096, 1683 / 4096, 1683 / 4096]⟩,
  ⟨[], .trial 13 146 LeafCutoff.upper⟩,
  ⟨[], .trial 13 127 LeafCutoff.upper⟩,
  ⟨[], .trial 13 43 LeafCutoff.upper⟩,
  ⟨[], .trial 13 1 LeafCutoff.upper⟩,
  ⟨[], .trial 13 146 LeafCutoff.upper⟩,
  ⟨[], .trial 13 127 LeafCutoff.upper⟩,
  ⟨[], .trial 13 43 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 13 0 LeafCutoff.upper⟩,
  ⟨[], .trial 13 0 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 13 67 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending117 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 800, ![3, 3, 3]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 0]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 0]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 0]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 0]⟩, ![⟨1805 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 0]⟩, ![⟨1805 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 0]⟩, ![⟨1805 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 0]⟩, ![⟨1805 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 1]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 1, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 1, 1]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 0, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 0, 1]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 1, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 1, 1]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩] ++ pending91.drop 1

def leaves92to117 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![0, 0, 0]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![0, 0, 1]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![0, 1, 1]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1562 / 4096, 1683 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1562 / 4096, 1683 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1683 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![2, 2, 2]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![2, 2, 3]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![2, 3, 3]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1805 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 600000000 in
theorem gate92to117 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits92to117 pending91)
      pending117 leaves92to117 = true := by
  decide +kernel

def visits118to145 : List Visit := [
  ⟨[], .splitTwists ![1744 / 4096, 1744 / 4096, 1744 / 4096]⟩,
  ⟨[], .trial 13 0 LeafCutoff.upper⟩,
  ⟨[], .trial 13 152 LeafCutoff.upper⟩,
  ⟨[], .trial 13 0 LeafCutoff.upper⟩,
  ⟨[], .trial 13 11 LeafCutoff.upper⟩,
  ⟨[], .trial 13 0 LeafCutoff.upper⟩,
  ⟨[], .trial 13 152 LeafCutoff.upper⟩,
  ⟨[], .trial 13 41 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 13 153 LeafCutoff.upper⟩,
  ⟨[], .trial 13 32 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 13 32 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 13 75 LeafCutoff.upper⟩,
  ⟨[], .trial 13 37 LeafCutoff.upper⟩,
  ⟨[], .trial 13 138 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 13 59 LeafCutoff.upper⟩,
  ⟨[], .trial 13 59 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 13 59 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1683 / 4096, 1926 / 4096, 1926 / 4096]⟩]

def pending145 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1562 / 4096, 1683 / 4096⟩, ⟨1805 / 4096, 1926 / 4096⟩, ⟨1805 / 4096, 1926 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1562 / 4096, 1683 / 4096⟩, ⟨1805 / 4096, 1926 / 4096⟩, ⟨1926 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1562 / 4096, 1683 / 4096⟩, ⟨1926 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 1926 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1562 / 4096, 1683 / 4096⟩, ⟨1926 / 4096, 2048 / 4096⟩, ⟨1926 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 1926 / 4096⟩, ⟨1805 / 4096, 1926 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 1926 / 4096⟩, ⟨1926 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1926 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 1926 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![1, 1, 1]⟩, ![⟨1683 / 4096, 1805 / 4096⟩, ⟨1926 / 4096, 2048 / 4096⟩, ⟨1926 / 4096, 2048 / 4096⟩]⟩] ++ pending117.drop 4

def leaves118to145 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 800, ![3, 3, 3]⟩, ![⟨1683 / 4096, 1744 / 4096⟩, ⟨1683 / 4096, 1744 / 4096⟩, ⟨1683 / 4096, 1744 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![3, 3, 3]⟩, ![⟨1683 / 4096, 1744 / 4096⟩, ⟨1683 / 4096, 1744 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![3, 3, 3]⟩, ![⟨1683 / 4096, 1744 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1744 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![3, 3, 3]⟩, ![⟨1683 / 4096, 1744 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![3, 3, 3]⟩, ![⟨1744 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1744 / 4096⟩, ⟨1683 / 4096, 1744 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![3, 3, 3]⟩, ![⟨1744 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1744 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![3, 3, 3]⟩, ![⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩, ⟨1683 / 4096, 1744 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![6, 6, 6]⟩, ![⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![6, 6, 7]⟩, ![⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![6, 7, 7]⟩, ![⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![7, 7, 7]⟩, ![⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩, ⟨1744 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 0]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 0, 0]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1562 / 4096, 1805 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![0, 0, 0]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![0, 0, 1]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![0, 1, 1]⟩, ![⟨1562 / 4096, 1805 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩, ⟨1805 / 4096, 2048 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 600000000 in
theorem gate118to145 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits118to145 pending117)
      pending145 leaves118to145 = true := by
  decide +kernel

def visits : List Visit :=
  ((Order22IntegerContinuation.visits ++ visits66to91) ++ visits92to117) ++ visits118to145

def leaves : List Box :=
  ((Order22IntegerContinuation.leaves ++ leaves66to91) ++ leaves92to117) ++ leaves118to145

/-- Extend the checked preorder through the three consecutive batches. -/
theorem checked_prefix145 (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data RootCover.roots pending145 visits leaves := by
  have first : Segment problem Order22Data.data Order22IntegerContinuation.pending65 pending91
      visits66to91 leaves66to91 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate66to91)
  have second : Segment problem Order22Data.data pending91 pending117 visits92to117 leaves92to117 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate92to117)
  have third : Segment problem Order22Data.data pending117 pending145 visits118to145 leaves118to145 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate118to145)
  intro tail more h
  exact Segment.append
    (Segment.append
      (Segment.append (Order22IntegerContinuation.checked_prefix65 problem physical) first) second)
    third (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Prefix145

#print axioms Bolza.KYFiniteReplay.Order22Prefix145.gate66to91
#print axioms Bolza.KYFiniteReplay.Order22Prefix145.gate92to117
#print axioms Bolza.KYFiniteReplay.Order22Prefix145.gate118to145
#print axioms Bolza.KYFiniteReplay.Order22Prefix145.checked_prefix145
