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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits4077to4227

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits4077to4083 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1523 / 4096)], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1420 / 4096), .upper 2 (1506 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1305 / 4096, 1470 / 4096, 1521 / 4096]⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending4083 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] ++ pending4076.drop 5

def leaves4077to4083 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1523 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1420 / 4096⟩, ⟨1473 / 4096, 1506 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4084to4089 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩]

def pending4089 : List Cell :=
  pending4083.drop 6

def leaves4084to4089 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4090to4096 : List Visit := [
  ⟨[], .splitTwists ![1305 / 4096, 1470 / 4096, 1521 / 4096]⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending4096 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] ++ pending4089.drop 1

def leaves4090to4096 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4097to4103 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 54 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1305 / 4096, 1470 / 4096, 1521 / 4096]⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩]

def pending4103 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] ++ pending4096.drop 3

def leaves4097to4103 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4104to4109 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1477 / 4096), .upper 2 (1568 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩]

def pending4109 : List Cell :=
  pending4103.drop 6

def leaves4104to4109 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1477 / 4096⟩, ⟨1473 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4110to4119 : List Visit := [
  ⟨[], .trial 2 123 LeafCutoff.upper⟩,
  ⟨[], .trial 2 109 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1484 / 4096), .upper 2 (1572 / 4096)], .trial 2 36 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1223 / 4096, 1553 / 4096, 1569 / 4096]⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .trial 2 28 LeafCutoff.upper⟩,
  ⟨[], .trial 2 141 LeafCutoff.upper⟩,
  ⟨[], .trial 2 110 LeafCutoff.upper⟩]

def pending4119 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] ++ pending4109.drop 6

def leaves4110to4119 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1484 / 4096⟩, ⟨1473 / 4096, 1572 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4120to4131 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1305 / 4096, 1470 / 4096, 1521 / 4096]⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 28 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending4131 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 6, 8]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 6, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 8]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩] ++ pending4119.drop 1

def leaves4120to4131 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 8]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1223 / 4096, 1305 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1305 / 4096, 1388 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 8]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4132to4144 : List Visit := [
  ⟨[.upper 1 (1541 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .trial 2 110 LeafCutoff.upper⟩,
  ⟨[], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1624 / 4096)], .splitTwists ![1223 / 4096, 1506 / 4096, 1569 / 4096]⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1515 / 4096), .upper 2 (1578 / 4096)], .trial 2 109 LeafCutoff.upper⟩]

def pending4144 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1506 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1506 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1506 / 4096, 1624 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1506 / 4096, 1624 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] ++ pending4131.drop 9

def leaves4132to4144 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1541 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 8]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 9]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1506 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1506 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1506 / 4096, 1624 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1506 / 4096, 1515 / 4096⟩, ⟨1569 / 4096, 1578 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4145to4162 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1502 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1393 / 4096), .upper 2 (1478 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (1450 / 4096), .upper 2 (1537 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 2 64 LeafCutoff.upper⟩,
  ⟨[], .trial 2 54 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1515 / 4096), .upper 2 (1578 / 4096)], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[], .trial 2 78 LeafCutoff.upper⟩,
  ⟨[], .trial 2 92 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1058 / 4096, 1718 / 4096, 1856 / 4096]⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .trial 2 63 LeafCutoff.upper⟩,
  ⟨[], .trial 2 111 LeafCutoff.upper⟩]

def pending4162 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩] ++ pending4144.drop 7

def leaves4145to4162 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 10]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1506 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 10]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1393 / 4096⟩, ⟨1473 / 4096, 1478 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 10]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1450 / 4096⟩, ⟨1473 / 4096, 1537 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1506 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1506 / 4096, 1624 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1506 / 4096, 1515 / 4096⟩, ⟨1569 / 4096, 1578 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4163to4177 : List Visit := [
  ⟨[], .trial 2 111 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .trial 2 63 LeafCutoff.upper⟩,
  ⟨[], .trial 2 111 LeafCutoff.upper⟩,
  ⟨[], .trial 2 111 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1718 / 4096, 1058 / 4096, 1473 / 4096]⟩,
  ⟨[], .trial 2 85 LeafCutoff.upper⟩,
  ⟨[], .trial 2 85 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1437 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 1 (1152 / 4096), .lower 2 (1361 / 4096)], .trial 2 68 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1458 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending4177 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1718 / 4096, 2048 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1718 / 4096, 2048 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1718 / 4096, 2048 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1718 / 4096, 2048 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩] ++ pending4162.drop 6

def leaves4163to4177 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1437 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1152 / 4096, 1388 / 4096⟩, ⟨1361 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1458 / 4096, 1473 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4178to4190 : List Visit := [
  ⟨[], .splitTwists ![1553 / 4096, 1223 / 4096, 1377 / 4096]⟩,
  ⟨[], .trial 2 84 LeafCutoff.upper⟩,
  ⟨[], .trial 2 106 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 84 LeafCutoff.upper⟩,
  ⟨[], .trial 2 87 LeafCutoff.upper⟩,
  ⟨[], .trial 2 80 LeafCutoff.upper⟩,
  ⟨[], .trial 2 147 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1387 / 4096)], .splitTwists ![1553 / 4096, 1223 / 4096, 1430 / 4096]⟩,
  ⟨[], .trial 2 84 LeafCutoff.upper⟩,
  ⟨[], .trial 2 84 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending4190 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩] ++ pending4177.drop 2

def leaves4178to4190 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4191to4202 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 84 LeafCutoff.upper⟩,
  ⟨[.upper 0 (1684 / 4096)], .trial 2 84 LeafCutoff.upper⟩,
  ⟨[], .trial 2 54 LeafCutoff.upper⟩,
  ⟨[.upper 0 (1684 / 4096)], .trial 2 54 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 2 71 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1527 / 4096)], .trial 2 71 LeafCutoff.upper⟩,
  ⟨[.lower 1 (1152 / 4096)], .trial 2 71 LeafCutoff.upper⟩,
  ⟨[], .trial 2 71 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending4202 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩] ++ pending4190.drop 6

def leaves4191to4202 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1553 / 4096, 1684 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1553 / 4096, 1684 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1527 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1152 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4203to4216 : List Visit := [
  ⟨[], .splitTwists ![1553 / 4096, 1223 / 4096, 1569 / 4096]⟩,
  ⟨[], .trial 2 106 LeafCutoff.upper⟩,
  ⟨[], .trial 2 88 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1470 / 4096, 1305 / 4096, 1521 / 4096]⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 88 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 75 LeafCutoff.upper⟩]

def pending4216 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 8]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 9]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 6, 8]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 6, 9]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 8]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 9]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] ++ pending4202.drop 1

def leaves4203to4216 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 8]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1388 / 4096, 1470 / 4096⟩, ⟨1223 / 4096, 1305 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1388 / 4096, 1470 / 4096⟩, ⟨1223 / 4096, 1305 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1388 / 4096, 1470 / 4096⟩, ⟨1305 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1388 / 4096, 1470 / 4096⟩, ⟨1305 / 4096, 1388 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1470 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1305 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1470 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1305 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1470 / 4096, 1553 / 4096⟩, ⟨1305 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1470 / 4096, 1553 / 4096⟩, ⟨1305 / 4096, 1388 / 4096⟩, ⟨1521 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4217to4227 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 88 LeafCutoff.upper⟩,
  ⟨[], .trial 2 87 LeafCutoff.upper⟩,
  ⟨[], .trial 2 99 LeafCutoff.upper⟩,
  ⟨[], .trial 2 99 LeafCutoff.upper⟩,
  ⟨[], .trial 2 75 LeafCutoff.upper⟩]

def leaves4217to4227 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 8]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 9]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 8]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 9]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1388 / 4096, 1553 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4077to4083 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4077to4083 pending4076)
      pending4083 leaves4077to4083 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4084to4089 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4084to4089 pending4083)
      pending4089 leaves4084to4089 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4090to4096 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4090to4096 pending4089)
      pending4096 leaves4090to4096 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4097to4103 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4097to4103 pending4096)
      pending4103 leaves4097to4103 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4104to4109 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4104to4109 pending4103)
      pending4109 leaves4104to4109 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4110to4119 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4110to4119 pending4109)
      pending4119 leaves4110to4119 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4120to4131 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4120to4131 pending4119)
      pending4131 leaves4120to4131 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4132to4144 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4132to4144 pending4131)
      pending4144 leaves4132to4144 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4145to4162 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4145to4162 pending4144)
      pending4162 leaves4145to4162 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4163to4177 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4163to4177 pending4162)
      pending4177 leaves4163to4177 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4178to4190 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4178to4190 pending4177)
      pending4190 leaves4178to4190 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4191to4202 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4191to4202 pending4190)
      pending4202 leaves4191to4202 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4203to4216 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4203to4216 pending4202)
      pending4216 leaves4203to4216 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4217to4227 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4217to4227 pending4216)
      pending4227 leaves4217to4227 = true := by
  decide +kernel

def visits : List Visit := visits4077to4083 ++ visits4084to4089 ++ visits4090to4096 ++ visits4097to4103 ++ visits4104to4109 ++ visits4110to4119 ++ visits4120to4131 ++ visits4132to4144 ++ visits4145to4162 ++ visits4163to4177 ++ visits4178to4190 ++ visits4191to4202 ++ visits4203to4216 ++ visits4217to4227

def leaves : List Box := leaves4077to4083 ++ leaves4084to4089 ++ leaves4090to4096 ++ leaves4097to4103 ++ leaves4104to4109 ++ leaves4110to4119 ++ leaves4120to4131 ++ leaves4132to4144 ++ leaves4145to4162 ++ leaves4163to4177 ++ leaves4178to4190 ++ leaves4191to4202 ++ leaves4203to4216 ++ leaves4217to4227

/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending4076 pending4227 visits leaves := by
  have step4083 : Segment problem Order22Data.data
      pending4076 pending4083 visits4077to4083 leaves4077to4083 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4077to4083)
  have step4089 : Segment problem Order22Data.data
      pending4083 pending4089 visits4084to4089 leaves4084to4089 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4084to4089)
  have step4096 : Segment problem Order22Data.data
      pending4089 pending4096 visits4090to4096 leaves4090to4096 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4090to4096)
  have step4103 : Segment problem Order22Data.data
      pending4096 pending4103 visits4097to4103 leaves4097to4103 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4097to4103)
  have step4109 : Segment problem Order22Data.data
      pending4103 pending4109 visits4104to4109 leaves4104to4109 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4104to4109)
  have step4119 : Segment problem Order22Data.data
      pending4109 pending4119 visits4110to4119 leaves4110to4119 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4110to4119)
  have step4131 : Segment problem Order22Data.data
      pending4119 pending4131 visits4120to4131 leaves4120to4131 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4120to4131)
  have step4144 : Segment problem Order22Data.data
      pending4131 pending4144 visits4132to4144 leaves4132to4144 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4132to4144)
  have step4162 : Segment problem Order22Data.data
      pending4144 pending4162 visits4145to4162 leaves4145to4162 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4145to4162)
  have step4177 : Segment problem Order22Data.data
      pending4162 pending4177 visits4163to4177 leaves4163to4177 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4163to4177)
  have step4190 : Segment problem Order22Data.data
      pending4177 pending4190 visits4178to4190 leaves4178to4190 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4178to4190)
  have step4202 : Segment problem Order22Data.data
      pending4190 pending4202 visits4191to4202 leaves4191to4202 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4191to4202)
  have step4216 : Segment problem Order22Data.data
      pending4202 pending4216 visits4203to4216 leaves4203to4216 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4203to4216)
  have step4227 : Segment problem Order22Data.data
      pending4216 pending4227 visits4217to4227 leaves4217to4227 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4217to4227)
  intro tail more h
  exact Segment.append step4083 (Segment.append step4089 (Segment.append step4096 (Segment.append step4103 (Segment.append step4109 (Segment.append step4119 (Segment.append step4131 (Segment.append step4144 (Segment.append step4162 (Segment.append step4177 (Segment.append step4190 (Segment.append step4202 (Segment.append step4216 (step4227))))))))))))) (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits4077to4227

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits4077to4227.segment
