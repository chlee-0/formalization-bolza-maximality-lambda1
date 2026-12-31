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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits3959to4076

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits3959to3965 : List Visit := [
  ⟨[.lower 0 (1078 / 4096)], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1448 / 4096), .upper 1 (1694 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1140 / 4096, 1635 / 4096, 1445 / 4096]⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1687 / 4096)], .trial 2 26 LeafCutoff.upper⟩]

def pending3965 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1635 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1635 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1635 / 4096, 1718 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1635 / 4096, 1718 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩] ++ pending3958.drop 3

def leaves3959to3965 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1078 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1694 / 4096⟩, ⟨1448 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1553 / 4096, 1635 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1553 / 4096, 1635 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1635 / 4096, 1718 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1635 / 4096, 1687 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3966to3972 : List Visit := [
  ⟨[], .trial 2 78 LeafCutoff.upper⟩,
  ⟨[], .trial 2 123 LeafCutoff.upper⟩,
  ⟨[], .trial 2 92 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1687 / 4096)], .trial 2 92 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending3972 : List Cell :=
  pending3965.drop 7

def leaves3966to3972 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1635 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1635 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1635 / 4096, 1718 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1635 / 4096, 1687 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1361 / 4096, 1417 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3973to3984 : List Visit := [
  ⟨[], .trial 2 78 LeafCutoff.upper⟩,
  ⟨[], .trial 2 78 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1458 / 4096), .upper 1 (1501 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1223 / 4096, 1553 / 4096, 1377 / 4096]⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending3984 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩] ++ pending3972.drop 6

def leaves3973to3984 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1361 / 4096, 1417 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1501 / 4096⟩, ⟨1458 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3985to3995 : List Visit := [
  ⟨[], .trial 2 21 LeafCutoff.upper⟩,
  ⟨[], .trial 2 123 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1387 / 4096)], .splitTwists ![1223 / 4096, 1553 / 4096, 1430 / 4096]⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 9 LeafCutoff.upper⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1684 / 4096)], .trial 2 21 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 54 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1684 / 4096)], .trial 2 54 LeafCutoff.upper⟩]

def pending3995 : List Cell :=
  pending3984.drop 3

def leaves3985to3995 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1684 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1684 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3996to4009 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .splitTwists ![1223 / 4096, 1553 / 4096, 1569 / 4096]⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .trial 2 9 LeafCutoff.upper⟩,
  ⟨[], .trial 2 28 LeafCutoff.upper⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .trial 2 76 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1527 / 4096)], .splitTwists ![1223 / 4096, 1553 / 4096, 1596 / 4096]⟩,
  ⟨[], .trial 2 43 LeafCutoff.upper⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .trial 2 21 LeafCutoff.upper⟩]

def pending4009 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1596 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1527 / 4096, 1596 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1596 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1527 / 4096, 1596 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1596 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 2, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 2, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩] ++ pending3995.drop 1

def leaves3996to4009 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1527 / 4096, 1596 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1596 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1527 / 4096, 1596 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4010to4020 : List Visit := [
  ⟨[], .trial 2 28 LeafCutoff.upper⟩,
  ⟨[], .trial 2 43 LeafCutoff.upper⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .trial 2 54 LeafCutoff.upper⟩,
  ⟨[], .trial 2 63 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1223 / 4096, 1553 / 4096, 1569 / 4096]⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1484 / 4096)], .trial 2 43 LeafCutoff.upper⟩,
  ⟨[], .trial 2 36 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1420 / 4096), .upper 2 (1506 / 4096)], .trial 2 85 LeafCutoff.upper⟩]

def pending4020 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] ++ pending4009.drop 6

def leaves4010to4020 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1596 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1527 / 4096, 1596 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1596 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1527 / 4096, 1596 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1596 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1484 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1420 / 4096⟩, ⟨1473 / 4096, 1506 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4021to4027 : List Visit := [
  ⟨[.lower 0 (1078 / 4096)], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1140 / 4096, 1470 / 4096, 1521 / 4096]⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩]

def pending4027 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] ++ pending4020.drop 3

def leaves4021to4027 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1078 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4028to4035 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1524 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1522 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending4035 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 800, ![11, 14, 17]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![11, 15, 16]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![11, 15, 17]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩] ++ pending4027.drop 3

def leaves4028to4035 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![10, 14, 16]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![10, 14, 17]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1524 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![10, 15, 16]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1522 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![11, 14, 16]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4036to4042 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1476 / 4096), .upper 2 (1478 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 38 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1477 / 4096), .upper 2 (1568 / 4096)], .trial 2 36 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩]

def pending4042 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] ++ pending4035.drop 6

def leaves4036to4042 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 800, ![11, 14, 17]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![11, 15, 16]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![11, 15, 17]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1476 / 4096⟩, ⟨1473 / 4096, 1478 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1477 / 4096⟩, ⟨1473 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4043to4051 : List Visit := [
  ⟨[.upper 1 (1480 / 4096)], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1477 / 4096)], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1078 / 4096)], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1547 / 4096)], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1542 / 4096)], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩]

def pending4051 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩] ++ pending4042.drop 8

def leaves4043to4051 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1480 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1477 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1078 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1547 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1542 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4052to4059 : List Visit := [
  ⟨[.lower 2 (1484 / 4096), .upper 1 (1569 / 4096), .upper 2 (1498 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1575 / 4096), .upper 2 (1492 / 4096)], .trial 2 66 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1078 / 4096)], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1659 / 4096), .upper 2 (1563 / 4096)], .trial 2 9 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1649 / 4096), .upper 2 (1558 / 4096)], .splitTwists ![1140 / 4096, 1601 / 4096, 1515 / 4096]⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1599 / 4096)], .trial 2 141 LeafCutoff.upper⟩]

def pending4059 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1601 / 4096, 1649 / 4096⟩, ⟨1473 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1601 / 4096, 1649 / 4096⟩, ⟨1515 / 4096, 1558 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1601 / 4096⟩, ⟨1473 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1601 / 4096⟩, ⟨1515 / 4096, 1558 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1601 / 4096, 1649 / 4096⟩, ⟨1473 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1601 / 4096, 1649 / 4096⟩, ⟨1515 / 4096, 1558 / 4096⟩]⟩] ++ pending4051.drop 6

def leaves4052to4059 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1569 / 4096⟩, ⟨1484 / 4096, 1498 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1575 / 4096⟩, ⟨1473 / 4096, 1492 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1078 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1659 / 4096⟩, ⟨1473 / 4096, 1563 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1553 / 4096, 1601 / 4096⟩, ⟨1473 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1553 / 4096, 1599 / 4096⟩, ⟨1515 / 4096, 1558 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4060to4069 : List Visit := [
  ⟨[.upper 2 (1513 / 4096)], .trial 2 123 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 2 123 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1599 / 4096)], .trial 2 123 LeafCutoff.upper⟩,
  ⟨[.upper 2 (1513 / 4096)], .trial 2 131 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 2 17 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 2 36 LeafCutoff.upper⟩]

def pending4069 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩] ++ pending4059.drop 9

def leaves4060to4069 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1601 / 4096, 1649 / 4096⟩, ⟨1473 / 4096, 1513 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1601 / 4096⟩, ⟨1473 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1599 / 4096⟩, ⟨1515 / 4096, 1558 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1601 / 4096, 1649 / 4096⟩, ⟨1473 / 4096, 1513 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 8]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4070to4076 : List Visit := [
  ⟨[.lower 2 (1484 / 4096)], .trial 2 43 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1305 / 4096, 1470 / 4096, 1521 / 4096]⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1523 / 4096)], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def leaves4070to4076 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1484 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1523 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3959to3965 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3959to3965 pending3958)
      pending3965 leaves3959to3965 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3966to3972 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3966to3972 pending3965)
      pending3972 leaves3966to3972 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3973to3984 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3973to3984 pending3972)
      pending3984 leaves3973to3984 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3985to3995 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3985to3995 pending3984)
      pending3995 leaves3985to3995 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3996to4009 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3996to4009 pending3995)
      pending4009 leaves3996to4009 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4010to4020 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4010to4020 pending4009)
      pending4020 leaves4010to4020 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4021to4027 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4021to4027 pending4020)
      pending4027 leaves4021to4027 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4028to4035 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4028to4035 pending4027)
      pending4035 leaves4028to4035 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4036to4042 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4036to4042 pending4035)
      pending4042 leaves4036to4042 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4043to4051 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4043to4051 pending4042)
      pending4051 leaves4043to4051 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4052to4059 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4052to4059 pending4051)
      pending4059 leaves4052to4059 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4060to4069 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4060to4069 pending4059)
      pending4069 leaves4060to4069 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4070to4076 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4070to4076 pending4069)
      pending4076 leaves4070to4076 = true := by
  decide +kernel

def visits : List Visit := visits3959to3965 ++ visits3966to3972 ++ visits3973to3984 ++ visits3985to3995 ++ visits3996to4009 ++ visits4010to4020 ++ visits4021to4027 ++ visits4028to4035 ++ visits4036to4042 ++ visits4043to4051 ++ visits4052to4059 ++ visits4060to4069 ++ visits4070to4076

def leaves : List Box := leaves3959to3965 ++ leaves3966to3972 ++ leaves3973to3984 ++ leaves3985to3995 ++ leaves3996to4009 ++ leaves4010to4020 ++ leaves4021to4027 ++ leaves4028to4035 ++ leaves4036to4042 ++ leaves4043to4051 ++ leaves4052to4059 ++ leaves4060to4069 ++ leaves4070to4076

/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending3958 pending4076 visits leaves := by
  have step3965 : Segment problem Order22Data.data
      pending3958 pending3965 visits3959to3965 leaves3959to3965 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3959to3965)
  have step3972 : Segment problem Order22Data.data
      pending3965 pending3972 visits3966to3972 leaves3966to3972 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3966to3972)
  have step3984 : Segment problem Order22Data.data
      pending3972 pending3984 visits3973to3984 leaves3973to3984 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3973to3984)
  have step3995 : Segment problem Order22Data.data
      pending3984 pending3995 visits3985to3995 leaves3985to3995 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3985to3995)
  have step4009 : Segment problem Order22Data.data
      pending3995 pending4009 visits3996to4009 leaves3996to4009 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3996to4009)
  have step4020 : Segment problem Order22Data.data
      pending4009 pending4020 visits4010to4020 leaves4010to4020 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4010to4020)
  have step4027 : Segment problem Order22Data.data
      pending4020 pending4027 visits4021to4027 leaves4021to4027 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4021to4027)
  have step4035 : Segment problem Order22Data.data
      pending4027 pending4035 visits4028to4035 leaves4028to4035 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4028to4035)
  have step4042 : Segment problem Order22Data.data
      pending4035 pending4042 visits4036to4042 leaves4036to4042 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4036to4042)
  have step4051 : Segment problem Order22Data.data
      pending4042 pending4051 visits4043to4051 leaves4043to4051 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4043to4051)
  have step4059 : Segment problem Order22Data.data
      pending4051 pending4059 visits4052to4059 leaves4052to4059 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4052to4059)
  have step4069 : Segment problem Order22Data.data
      pending4059 pending4069 visits4060to4069 leaves4060to4069 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4060to4069)
  have step4076 : Segment problem Order22Data.data
      pending4069 pending4076 visits4070to4076 leaves4070to4076 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4070to4076)
  intro tail more h
  exact Segment.append step3965 (Segment.append step3972 (Segment.append step3984 (Segment.append step3995 (Segment.append step4009 (Segment.append step4020 (Segment.append step4027 (Segment.append step4035 (Segment.append step4042 (Segment.append step4051 (Segment.append step4059 (Segment.append step4069 (step4076)))))))))))) (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits3959to4076

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits3959to4076.segment
