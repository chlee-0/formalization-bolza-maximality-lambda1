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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits804to974

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits804to815 : List Visit := [
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (1567 / 4096), .upper 2 (1567 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩]

def pending815 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] ++ pending803.drop 5

def leaves804to815 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 6, 6]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 6, 7]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 7, 7]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1567 / 4096⟩, ⟨1515 / 4096, 1567 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 7]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits816to828 : List Visit := [
  ⟨[], .splitTwists ![1138 / 4096, 1568 / 4096, 1568 / 4096]⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1583 / 4096), .upper 2 (1583 / 4096)], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 123 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1583 / 4096), .upper 2 (1583 / 4096)], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![835 / 4096, 1409 / 4096, 1835 / 4096]⟩,
  ⟨[], .trial 6 135 LeafCutoff.upper⟩,
  ⟨[], .trial 6 135 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩]

def pending828 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩] ++ pending815.drop 2

def leaves816to828 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1037 / 4096, 1138 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1037 / 4096, 1138 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1037 / 4096, 1138 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1037 / 4096, 1138 / 4096⟩, ⟨1568 / 4096, 1583 / 4096⟩, ⟨1568 / 4096, 1583 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1138 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1138 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1138 / 4096, 1239 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨1138 / 4096, 1239 / 4096⟩, ⟨1568 / 4096, 1583 / 4096⟩, ⟨1568 / 4096, 1583 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩] : List Cell).map Cell.box

def visits829to839 : List Visit := [
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1037 / 4096)], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[.lower 0 (916 / 4096)], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩]

def pending839 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩] ++ pending828.drop 4

def leaves829to839 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 2]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨916 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩] : List Cell).map Cell.box

def visits840to849 : List Visit := [
  ⟨[], .splitTwists ![1037 / 4096, 1515 / 4096, 1728 / 4096]⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .trial 6 63 LeafCutoff.upper⟩,
  ⟨[], .trial 6 51 LeafCutoff.upper⟩,
  ⟨[], .trial 6 63 LeafCutoff.upper⟩,
  ⟨[], .trial 6 49 LeafCutoff.upper⟩]

def pending849 : List Cell :=
  pending839.drop 2

def leaves840to849 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩] : List Cell).map Cell.box

def visits850to863 : List Visit := [
  ⟨[], .splitTwists ![835 / 4096, 1835 / 4096, 1409 / 4096]⟩,
  ⟨[], .trial 6 58 LeafCutoff.upper⟩,
  ⟨[], .trial 6 9 LeafCutoff.upper⟩,
  ⟨[], .trial 6 58 LeafCutoff.upper⟩,
  ⟨[], .trial 6 9 LeafCutoff.upper⟩,
  ⟨[], .trial 6 58 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1484 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1037 / 4096)], .trial 6 14 LeafCutoff.upper⟩,
  ⟨[.lower 0 (916 / 4096)], .trial 6 14 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩]

def pending863 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩] ++ pending849.drop 1

def leaves850to863 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 2]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1484 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨916 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits864to878 : List Visit := [
  ⟨[], .splitTwists ![1037 / 4096, 1728 / 4096, 1515 / 4096]⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (917 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[.lower 0 (850 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1016 / 4096)], .trial 6 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (957 / 4096)], .trial 6 27 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (895 / 4096), .upper 1 (1641 / 4096), .upper 2 (1531 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 123 LeafCutoff.upper⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .trial 6 123 LeafCutoff.upper⟩]

def pending878 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] ++ pending863.drop 1

def leaves864to878 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 6, 6]⟩, ![⟨917 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 6, 7]⟩, ![⟨850 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1016 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 7]⟩, ![⟨957 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨895 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1641 / 4096⟩, ⟨1515 / 4096, 1531 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩] : List Cell).map Cell.box

def visits879to894 : List Visit := [
  ⟨[], .trial 6 92 LeafCutoff.upper⟩,
  ⟨[], .trial 6 92 LeafCutoff.upper⟩,
  ⟨[], .trial 6 58 LeafCutoff.upper⟩,
  ⟨[], .trial 6 124 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![835 / 4096, 1835 / 4096, 1835 / 4096]⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (819 / 4096)], .trial 6 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (653 / 4096)], .trial 6 27 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (1823 / 4096), .upper 2 (1823 / 4096)], .splitTwists ![633 / 4096, 1722 / 4096, 1722 / 4096]⟩,
  ⟨[], .trial 6 45 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1704 / 4096)], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[.upper 2 (1704 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[.lower 0 (431 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1704 / 4096)], .trial 6 48 LeafCutoff.upper⟩]

def pending894 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨633 / 4096, 835 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩, ⟨1622 / 4096, 1722 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨633 / 4096, 835 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 2]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩] ++ pending878.drop 5

def leaves879to894 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 2]⟩, ![⟨819 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 3]⟩, ![⟨653 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨431 / 4096, 633 / 4096⟩, ⟨1622 / 4096, 1722 / 4096⟩, ⟨1622 / 4096, 1722 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨431 / 4096, 633 / 4096⟩, ⟨1622 / 4096, 1704 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨431 / 4096, 633 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩, ⟨1622 / 4096, 1704 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨633 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1722 / 4096⟩, ⟨1622 / 4096, 1722 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨633 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1704 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩]⟩] : List Cell).map Cell.box

def visits895to915 : List Visit := [
  ⟨[.upper 2 (1704 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (779 / 4096)], .trial 6 4 LeafCutoff.upper⟩,
  ⟨[], .trial 6 15 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (819 / 4096)], .trial 6 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (653 / 4096)], .trial 6 27 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (431 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (779 / 4096)], .trial 6 111 LeafCutoff.upper⟩,
  ⟨[], .trial 6 6 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩]

def pending915 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 2]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩] ++ pending894.drop 10

def leaves895to915 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨633 / 4096, 835 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩, ⟨1622 / 4096, 1704 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨779 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 2]⟩, ![⟨819 / 4096, 835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 3]⟩, ![⟨653 / 4096, 835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨779 / 4096, 835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 2]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 3]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩] : List Cell).map Cell.box

def visits916to933 : List Visit := [
  ⟨[.upper 1 (1823 / 4096), .upper 2 (1823 / 4096)], .splitTwists ![1037 / 4096, 1722 / 4096, 1722 / 4096]⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1704 / 4096)], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[.upper 2 (1704 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1704 / 4096)], .trial 6 63 LeafCutoff.upper⟩,
  ⟨[.upper 2 (1704 / 4096)], .trial 6 92 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1037 / 4096)], .trial 6 142 LeafCutoff.upper⟩,
  ⟨[.lower 0 (916 / 4096)], .trial 6 14 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1037 / 4096, 1728 / 4096, 1728 / 4096]⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (917 / 4096)], .trial 6 142 LeafCutoff.upper⟩,
  ⟨[.lower 0 (850 / 4096), .upper 1 (1655 / 4096), .upper 2 (1654 / 4096)], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩]

def pending933 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 7]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 6]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 7, 7]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩] ++ pending915.drop 5

def leaves916to933 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1722 / 4096⟩, ⟨1622 / 4096, 1722 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1704 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩, ⟨1622 / 4096, 1704 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1722 / 4096⟩, ⟨1622 / 4096, 1722 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1704 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1722 / 4096, 1823 / 4096⟩, ⟨1622 / 4096, 1704 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨916 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 6, 6]⟩, ![⟨917 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 6, 7]⟩, ![⟨850 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1655 / 4096⟩, ⟨1622 / 4096, 1654 / 4096⟩]⟩] : List Cell).map Cell.box

def visits934to946 : List Visit := [
  ⟨[.lower 0 (1016 / 4096)], .trial 6 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (957 / 4096)], .trial 6 27 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (895 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 6 28 LeafCutoff.upper⟩,
  ⟨[], .trial 6 132 LeafCutoff.upper⟩,
  ⟨[], .trial 6 111 LeafCutoff.upper⟩,
  ⟨[], .trial 6 37 LeafCutoff.upper⟩,
  ⟨[], .trial 6 63 LeafCutoff.upper⟩,
  ⟨[], .trial 6 92 LeafCutoff.upper⟩,
  ⟨[], .trial 6 111 LeafCutoff.upper⟩,
  ⟨[], .trial 6 49 LeafCutoff.upper⟩,
  ⟨[], .trial 6 138 LeafCutoff.upper⟩]

def pending946 : List Cell :=
  pending933.drop 13

def leaves934to946 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 6]⟩, ![⟨1016 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 7]⟩, ![⟨957 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨835 / 4096, 1037 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1622 / 4096, 1728 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1037 / 4096, 1239 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩, ⟨1728 / 4096, 1835 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1622 / 4096, 1835 / 4096⟩]⟩] : List Cell).map Cell.box

def visits947to960 : List Visit := [
  ⟨[], .trial 6 111 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1643 / 4096, 1409 / 4096, 1409 / 4096]⟩,
  ⟨[], .trial 6 58 LeafCutoff.upper⟩,
  ⟨[], .trial 6 85 LeafCutoff.upper⟩,
  ⟨[], .trial 6 58 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1484 / 4096)], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 6 82 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1441 / 4096, 1515 / 4096, 1515 / 4096]⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩]

def pending960 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1441 / 4096, 1643 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 3]⟩, ![⟨1239 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 2]⟩, ![⟨1239 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 3]⟩, ![⟨1239 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1643 / 4096, 2048 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1643 / 4096, 2048 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1643 / 4096, 2048 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1643 / 4096, 2048 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩] ++ pending946.drop 2

def leaves947to960 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨835 / 4096, 1239 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩, ⟨1835 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1239 / 4096, 1643 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1239 / 4096, 1643 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1239 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1197 / 4096, 1409 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 2]⟩, ![⟨1239 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 3]⟩, ![⟨1239 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1484 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 3, 3]⟩, ![⟨1239 / 4096, 1643 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 2]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1409 / 4096, 1515 / 4096⟩]⟩] : List Cell).map Cell.box

def visits961to974 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .trial 6 43 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1340 / 4096, 1568 / 4096, 1568 / 4096]⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩,
  ⟨[], .trial 6 48 LeafCutoff.upper⟩]

def leaves961to974 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![2, 4, 4]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 4, 5]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 5, 5]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 4]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 4, 5]⟩, ![⟨1239 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1239 / 4096, 1340 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩, ⟨1568 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 5, 5]⟩, ![⟨1340 / 4096, 1441 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩, ⟨1515 / 4096, 1568 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate804to815 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits804to815 pending803)
      pending815 leaves804to815 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate816to828 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits816to828 pending815)
      pending828 leaves816to828 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate829to839 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits829to839 pending828)
      pending839 leaves829to839 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate840to849 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits840to849 pending839)
      pending849 leaves840to849 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate850to863 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits850to863 pending849)
      pending863 leaves850to863 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate864to878 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits864to878 pending863)
      pending878 leaves864to878 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate879to894 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits879to894 pending878)
      pending894 leaves879to894 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate895to915 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits895to915 pending894)
      pending915 leaves895to915 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate916to933 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits916to933 pending915)
      pending933 leaves916to933 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate934to946 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits934to946 pending933)
      pending946 leaves934to946 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate947to960 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits947to960 pending946)
      pending960 leaves947to960 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate961to974 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits961to974 pending960)
      pending974 leaves961to974 = true := by
  decide +kernel

def visits : List Visit := visits804to815 ++ visits816to828 ++ visits829to839 ++ visits840to849 ++ visits850to863 ++ visits864to878 ++ visits879to894 ++ visits895to915 ++ visits916to933 ++ visits934to946 ++ visits947to960 ++ visits961to974

def leaves : List Box := leaves804to815 ++ leaves816to828 ++ leaves829to839 ++ leaves840to849 ++ leaves850to863 ++ leaves864to878 ++ leaves879to894 ++ leaves895to915 ++ leaves916to933 ++ leaves934to946 ++ leaves947to960 ++ leaves961to974

/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending803 pending974 visits leaves := by
  have step815 : Segment problem Order22Data.data
      pending803 pending815 visits804to815 leaves804to815 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate804to815)
  have step828 : Segment problem Order22Data.data
      pending815 pending828 visits816to828 leaves816to828 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate816to828)
  have step839 : Segment problem Order22Data.data
      pending828 pending839 visits829to839 leaves829to839 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate829to839)
  have step849 : Segment problem Order22Data.data
      pending839 pending849 visits840to849 leaves840to849 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate840to849)
  have step863 : Segment problem Order22Data.data
      pending849 pending863 visits850to863 leaves850to863 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate850to863)
  have step878 : Segment problem Order22Data.data
      pending863 pending878 visits864to878 leaves864to878 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate864to878)
  have step894 : Segment problem Order22Data.data
      pending878 pending894 visits879to894 leaves879to894 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate879to894)
  have step915 : Segment problem Order22Data.data
      pending894 pending915 visits895to915 leaves895to915 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate895to915)
  have step933 : Segment problem Order22Data.data
      pending915 pending933 visits916to933 leaves916to933 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate916to933)
  have step946 : Segment problem Order22Data.data
      pending933 pending946 visits934to946 leaves934to946 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate934to946)
  have step960 : Segment problem Order22Data.data
      pending946 pending960 visits947to960 leaves947to960 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate947to960)
  have step974 : Segment problem Order22Data.data
      pending960 pending974 visits961to974 leaves961to974 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate961to974)
  intro tail more h
  exact Segment.append step815 (Segment.append step828 (Segment.append step839 (Segment.append step849 (Segment.append step863 (Segment.append step878 (Segment.append step894 (Segment.append step915 (Segment.append step933 (Segment.append step946 (Segment.append step960 (step974))))))))))) (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits804to974

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits804to974.segment
