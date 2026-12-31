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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits1574to1687

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits1574to1584 : List Visit := [
  ⟨[], .trial 3 48 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 41 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1500 / 4096, 1500 / 4096, 1500 / 4096]⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 48 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 129 LeafCutoff.upper⟩]

def pending1584 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] ++ pending1573.drop 5

def leaves1574to1584 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![18, 20, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 20, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 20, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1585to1595 : List Visit := [
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 75 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1500 / 4096, 1500 / 4096, 1500 / 4096]⟩,
  ⟨[], .trial 3 31 LeafCutoff.upper⟩,
  ⟨[], .trial 3 36 LeafCutoff.upper⟩,
  ⟨[], .trial 3 31 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .trial 3 31 LeafCutoff.upper⟩,
  ⟨[], .trial 3 130 LeafCutoff.upper⟩,
  ⟨[], .trial 3 41 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩]

def pending1595 : List Cell :=
  pending1584.drop 3

def leaves1585to1595 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 20]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 20]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 20]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 20]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 20]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 20]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 20]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 20]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1596to1602 : List Visit := [
  ⟨[], .splitTwists ![1500 / 4096, 1500 / 4096, 1500 / 4096]⟩,
  ⟨[], .trial 3 31 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .trial 3 123 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .trial 3 147 LeafCutoff.upper⟩,
  ⟨[], .trial 3 147 LeafCutoff.upper⟩]

def pending1602 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] ++ pending1595.drop 1

def leaves1596to1602 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1603to1614 : List Visit := [
  ⟨[], .trial 3 147 LeafCutoff.upper⟩,
  ⟨[], .trial 3 75 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1500 / 4096, 1500 / 4096, 1500 / 4096]⟩,
  ⟨[], .trial 3 31 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .trial 3 123 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .trial 3 147 LeafCutoff.upper⟩,
  ⟨[], .trial 3 147 LeafCutoff.upper⟩,
  ⟨[], .trial 3 147 LeafCutoff.upper⟩,
  ⟨[], .trial 3 75 LeafCutoff.upper⟩]

def pending1614 : List Cell :=
  pending1602.drop 4

def leaves1603to1614 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 21]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 21]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1615to1622 : List Visit := [
  ⟨[], .splitTwists ![1480 / 4096, 1480 / 4096, 1480 / 4096]⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 48 LeafCutoff.upper⟩]

def pending1622 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩] ++ pending1614.drop 1

def leaves1615to1622 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 20, 22]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 20, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 22]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1623to1629 : List Visit := [
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 48 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1460 / 4096, 1500 / 4096, 1500 / 4096]⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩]

def pending1629 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] ++ pending1622.drop 4

def leaves1623to1629 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1630to1635 : List Visit := [
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .trial 3 123 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .trial 3 36 LeafCutoff.upper⟩]

def pending1635 : List Cell :=
  pending1629.drop 6

def leaves1630to1635 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1636to1642 : List Visit := [
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .trial 3 71 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 104 LeafCutoff.upper⟩]

def pending1642 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 23]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 23]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 23]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩] ++ pending1635.drop 4

def leaves1636to1642 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 10, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 20, 22]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 20, 23]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 22]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1643to1649 : List Visit := [
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1500 / 4096, 1500 / 4096, 1500 / 4096]⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 48 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 41 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩]

def pending1649 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] ++ pending1642.drop 2

def leaves1643to1649 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![18, 21, 23]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1650to1656 : List Visit := [
  ⟨[], .trial 3 147 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .trial 3 75 LeafCutoff.upper⟩,
  ⟨[], .trial 3 43 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1500 / 4096, 1500 / 4096, 1500 / 4096]⟩,
  ⟨[], .trial 3 65 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩]

def pending1656 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] ++ pending1649.drop 5

def leaves1650to1656 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 20, 23]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1657to1662 : List Visit := [
  ⟨[], .trial 3 41 LeafCutoff.upper⟩,
  ⟨[], .trial 3 75 LeafCutoff.upper⟩,
  ⟨[], .trial 3 147 LeafCutoff.upper⟩,
  ⟨[], .trial 3 75 LeafCutoff.upper⟩,
  ⟨[], .trial 3 75 LeafCutoff.upper⟩,
  ⟨[], .trial 3 75 LeafCutoff.upper⟩]

def pending1662 : List Cell :=
  pending1656.drop 6

def leaves1657to1662 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 22]⟩, ![⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1663to1677 : List Visit := [
  ⟨[], .trial 3 40 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1480 / 4096, 1480 / 4096, 1480 / 4096]⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 3 71 LeafCutoff.upper⟩,
  ⟨[], .trial 3 71 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .trial 3 71 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1460 / 4096, 1500 / 4096, 1500 / 4096]⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩]

def pending1677 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 23, 22]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 23, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 11, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 11, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 11, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 11, 11]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩] ++ pending1662.drop 3

def leaves1663to1677 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![19, 21, 23]⟩, ![⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 11, 11]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 11, 11]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![9, 11, 11]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1440 / 4096, 1480 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 22, 22]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 22, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![18, 23, 23]⟩, ![⟨1440 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩] : List Cell).map Cell.box

def visits1678to1687 : List Visit := [
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .trial 3 51 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1460 / 4096, 1500 / 4096, 1500 / 4096]⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩,
  ⟨[], .distortion 3 LeafCutoff.upper⟩]

def leaves1678to1687 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 22]⟩, ![⟨1460 / 4096, 1480 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 23]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 23]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 23]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1480 / 4096, 1500 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 1600, ![19, 22, 23]⟩, ![⟨1440 / 4096, 1460 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩, ⟨1500 / 4096, 1521 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1574to1584 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1574to1584 pending1573)
      pending1584 leaves1574to1584 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1585to1595 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1585to1595 pending1584)
      pending1595 leaves1585to1595 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1596to1602 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1596to1602 pending1595)
      pending1602 leaves1596to1602 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1603to1614 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1603to1614 pending1602)
      pending1614 leaves1603to1614 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1615to1622 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1615to1622 pending1614)
      pending1622 leaves1615to1622 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1623to1629 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1623to1629 pending1622)
      pending1629 leaves1623to1629 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1630to1635 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1630to1635 pending1629)
      pending1635 leaves1630to1635 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1636to1642 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1636to1642 pending1635)
      pending1642 leaves1636to1642 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1643to1649 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1643to1649 pending1642)
      pending1649 leaves1643to1649 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1650to1656 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1650to1656 pending1649)
      pending1656 leaves1650to1656 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1657to1662 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1657to1662 pending1656)
      pending1662 leaves1657to1662 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1663to1677 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1663to1677 pending1662)
      pending1677 leaves1663to1677 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate1678to1687 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits1678to1687 pending1677)
      pending1687 leaves1678to1687 = true := by
  decide +kernel

def visits : List Visit := visits1574to1584 ++ visits1585to1595 ++ visits1596to1602 ++ visits1603to1614 ++ visits1615to1622 ++ visits1623to1629 ++ visits1630to1635 ++ visits1636to1642 ++ visits1643to1649 ++ visits1650to1656 ++ visits1657to1662 ++ visits1663to1677 ++ visits1678to1687

def leaves : List Box := leaves1574to1584 ++ leaves1585to1595 ++ leaves1596to1602 ++ leaves1603to1614 ++ leaves1615to1622 ++ leaves1623to1629 ++ leaves1630to1635 ++ leaves1636to1642 ++ leaves1643to1649 ++ leaves1650to1656 ++ leaves1657to1662 ++ leaves1663to1677 ++ leaves1678to1687

/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending1573 pending1687 visits leaves := by
  have step1584 : Segment problem Order22Data.data
      pending1573 pending1584 visits1574to1584 leaves1574to1584 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1574to1584)
  have step1595 : Segment problem Order22Data.data
      pending1584 pending1595 visits1585to1595 leaves1585to1595 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1585to1595)
  have step1602 : Segment problem Order22Data.data
      pending1595 pending1602 visits1596to1602 leaves1596to1602 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1596to1602)
  have step1614 : Segment problem Order22Data.data
      pending1602 pending1614 visits1603to1614 leaves1603to1614 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1603to1614)
  have step1622 : Segment problem Order22Data.data
      pending1614 pending1622 visits1615to1622 leaves1615to1622 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1615to1622)
  have step1629 : Segment problem Order22Data.data
      pending1622 pending1629 visits1623to1629 leaves1623to1629 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1623to1629)
  have step1635 : Segment problem Order22Data.data
      pending1629 pending1635 visits1630to1635 leaves1630to1635 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1630to1635)
  have step1642 : Segment problem Order22Data.data
      pending1635 pending1642 visits1636to1642 leaves1636to1642 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1636to1642)
  have step1649 : Segment problem Order22Data.data
      pending1642 pending1649 visits1643to1649 leaves1643to1649 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1643to1649)
  have step1656 : Segment problem Order22Data.data
      pending1649 pending1656 visits1650to1656 leaves1650to1656 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1650to1656)
  have step1662 : Segment problem Order22Data.data
      pending1656 pending1662 visits1657to1662 leaves1657to1662 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1657to1662)
  have step1677 : Segment problem Order22Data.data
      pending1662 pending1677 visits1663to1677 leaves1663to1677 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1663to1677)
  have step1687 : Segment problem Order22Data.data
      pending1677 pending1687 visits1678to1687 leaves1678to1687 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate1678to1687)
  intro tail more h
  exact Segment.append step1584 (Segment.append step1595 (Segment.append step1602 (Segment.append step1614 (Segment.append step1622 (Segment.append step1629 (Segment.append step1635 (Segment.append step1642 (Segment.append step1649 (Segment.append step1656 (Segment.append step1662 (Segment.append step1677 (step1687)))))))))))) (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits1574to1687

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits1574to1687.segment
