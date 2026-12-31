/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Tail.Boundaries
import Bolza.KYFiniteReplay.LeafCutoff
import Bolza.KYFiniteReplay.Order22Comparison
import Bolza.KYFiniteReplay.Order22Data
import Bolza.KYFiniteReplay.ReplayIntegerCheck

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Tail.Visits975to1086

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits975to985 : List Visit := [
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 123 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .trial 6 71 LeafCutoff.upper⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 6 67 LeafCutoff.upper⟩]

def pending985 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 4]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] ++ pending974.drop 7

def leaves975to985 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 4, 4]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 4, 5]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 5]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits986to999 : List Visit := [
  ⟨[], .splitTwists ![1542 / 4096, 1568 / 4096, 1568 / 4096]⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 123 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 6 147 LeafCutoff.upper⟩]

def pending999 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] ++ pending985.drop 1

def leaves986to999 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 8, 8]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 8, 9]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![6, 9, 9]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![7, 8, 8]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![7, 8, 9]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![7, 9, 9]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1000to1008 : List Visit := [
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .trial 6 41 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1542 / 4096, 1568 / 4096, 1568 / 4096]⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 123 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .trial 6 41 LeafCutoff.upper⟩]

def pending1008 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] ++ pending999.drop 4

def leaves1000to1008 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1009to1019 : List Visit := [
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .trial 6 54 LeafCutoff.upper⟩,
  ⟨[], .trial 6 75 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1542 / 4096, 1568 / 4096, 1568 / 4096]⟩,
  ⟨[], .trial 6 71 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .trial 6 123 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .trial 6 147 LeafCutoff.upper⟩,
  ⟨[], .trial 6 75 LeafCutoff.upper⟩]

def pending1019 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] ++ pending1008.drop 5

def leaves1009to1019 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1020to1028 : List Visit := [
  ⟨[], .trial 6 75 LeafCutoff.upper⟩,
  ⟨[], .trial 6 75 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1441 / 4096, 1515 / 4096, 1515 / 4096]⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1533 / 4096)], .trial 6 82 LeafCutoff.upper⟩]

def pending1028 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 6]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] ++ pending1019.drop 3

def leaves1020to1028 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 4, 6]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 4, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1533 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1029to1035 : List Visit := [
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1340 / 4096, 1568 / 4096, 1568 / 4096]⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩]

def pending1035 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] ++ pending1028.drop 5

def leaves1029to1035 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 6]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1036to1041 : List Visit := [
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 78 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩]

def pending1041 : List Cell :=
  pending1035.drop 6

def leaves1036to1041 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1042to1048 : List Visit := [
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 70 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1533 / 4096)], .trial 6 54 LeafCutoff.upper⟩]

def pending1048 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 6]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 7]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 7]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 7]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] ++ pending1041.drop 5

def leaves1042to1048 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 4, 6]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 4, 7]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1533 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1049to1055 : List Visit := [
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 54 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1542 / 4096, 1568 / 4096, 1568 / 4096]⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 54 LeafCutoff.upper⟩,
  ⟨[], .trial 6 54 LeafCutoff.upper⟩]

def pending1055 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] ++ pending1048.drop 3

def leaves1049to1055 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 6]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 7]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1441 / 4096, 1542 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1056to1061 : List Visit := [
  ⟨[], .trial 6 54 LeafCutoff.upper⟩,
  ⟨[], .trial 6 75 LeafCutoff.upper⟩,
  ⟨[], .trial 6 75 LeafCutoff.upper⟩,
  ⟨[], .trial 6 75 LeafCutoff.upper⟩,
  ⟨[], .trial 6 54 LeafCutoff.upper⟩,
  ⟨[], .trial 6 76 LeafCutoff.upper⟩]

def pending1061 : List Cell :=
  pending1055.drop 6

def leaves1056to1061 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 6]⟩, ![⟨1542 / 4096, 1643 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 7]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 6]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1062to1076 : List Visit := [
  ⟨[], .trial 6 54 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1441 / 4096, 1515 / 4096, 1515 / 4096]⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (1567 / 4096), .upper 2 (1567 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1340 / 4096, 1568 / 4096, 1568 / 4096]⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 123 LeafCutoff.upper⟩]

def pending1076 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 6]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] ++ pending1061.drop 3

def leaves1062to1076 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 7]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 6, 6]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 6, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 7, 7]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1567 / 4096⟩, ⟨1515 / 4096, 1567 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1077to1086 : List Visit := [
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .trial 6 88 LeafCutoff.upper⟩,
  ⟨[], .trial 6 78 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1340 / 4096, 1568 / 4096, 1568 / 4096]⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 78 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩]

def leaves1077to1086 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 7]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 7]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 7]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 7]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate975to985 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits975to985 pending974)
      pending985 leaves975to985 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate986to999 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits986to999 pending985)
      pending999 leaves986to999 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1000to1008 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1000to1008 pending999)
      pending1008 leaves1000to1008 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1009to1019 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1009to1019 pending1008)
      pending1019 leaves1009to1019 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1020to1028 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1020to1028 pending1019)
      pending1028 leaves1020to1028 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1029to1035 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1029to1035 pending1028)
      pending1035 leaves1029to1035 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1036to1041 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1036to1041 pending1035)
      pending1041 leaves1036to1041 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1042to1048 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1042to1048 pending1041)
      pending1048 leaves1042to1048 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1049to1055 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1049to1055 pending1048)
      pending1055 leaves1049to1055 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1056to1061 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1056to1061 pending1055)
      pending1061 leaves1056to1061 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1062to1076 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1062to1076 pending1061)
      pending1076 leaves1062to1076 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1077to1086 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1077to1086 pending1076)
      pending1086 leaves1077to1086 = true := by
  decide +kernel

def visits : List Visit := visits975to985 ++ visits986to999 ++ visits1000to1008 ++ visits1009to1019 ++ visits1020to1028 ++ visits1029to1035 ++ visits1036to1041 ++ visits1042to1048 ++ visits1049to1055 ++ visits1056to1061 ++ visits1062to1076 ++ visits1077to1086

def leaves : List Box := leaves975to985 ++ leaves986to999 ++ leaves1000to1008 ++ leaves1009to1019 ++ leaves1020to1028 ++ leaves1029to1035 ++ leaves1036to1041 ++ leaves1042to1048 ++ leaves1049to1055 ++ leaves1056to1061 ++ leaves1062to1076 ++ leaves1077to1086

/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending974 pending1086 visits leaves := by
  have step985 : Segment problem Order22Data.data
      pending974 pending985 visits975to985 leaves975to985 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate975to985)
  have step999 : Segment problem Order22Data.data
      pending985 pending999 visits986to999 leaves986to999 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate986to999)
  have step1008 : Segment problem Order22Data.data
      pending999 pending1008 visits1000to1008 leaves1000to1008 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1000to1008)
  have step1019 : Segment problem Order22Data.data
      pending1008 pending1019 visits1009to1019 leaves1009to1019 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1009to1019)
  have step1028 : Segment problem Order22Data.data
      pending1019 pending1028 visits1020to1028 leaves1020to1028 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1020to1028)
  have step1035 : Segment problem Order22Data.data
      pending1028 pending1035 visits1029to1035 leaves1029to1035 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1029to1035)
  have step1041 : Segment problem Order22Data.data
      pending1035 pending1041 visits1036to1041 leaves1036to1041 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1036to1041)
  have step1048 : Segment problem Order22Data.data
      pending1041 pending1048 visits1042to1048 leaves1042to1048 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1042to1048)
  have step1055 : Segment problem Order22Data.data
      pending1048 pending1055 visits1049to1055 leaves1049to1055 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1049to1055)
  have step1061 : Segment problem Order22Data.data
      pending1055 pending1061 visits1056to1061 leaves1056to1061 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1056to1061)
  have step1076 : Segment problem Order22Data.data
      pending1061 pending1076 visits1062to1076 leaves1062to1076 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1062to1076)
  have step1086 : Segment problem Order22Data.data
      pending1076 pending1086 visits1077to1086 leaves1077to1086 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1077to1086)
  intro tail more h
  exact Segment.append step985 (Segment.append step999 (Segment.append step1008 (Segment.append step1019 (Segment.append step1028 (Segment.append step1035 (Segment.append step1041 (Segment.append step1048 (Segment.append step1055 (Segment.append step1061 (Segment.append step1076 (step1086))))))))))) (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits975to1086

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits975to1086.segment
