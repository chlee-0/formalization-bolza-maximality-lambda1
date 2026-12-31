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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits3687to3817

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits3687to3693 : List Visit := [
  ⟨[], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![512 / 4096, 1248 / 4096, 1894 / 4096]⟩,
  ⟨[], .trial 4 85 LeafCutoff.upper⟩,
  ⟨[], .trial 4 85 LeafCutoff.upper⟩,
  ⟨[], .trial 4 12 LeafCutoff.upper⟩,
  ⟨[], .trial 4 12 LeafCutoff.upper⟩]

def pending3693 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩] ++ pending3686.drop 3

def leaves3687to3693 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3694to3700 : List Visit := [
  ⟨[], .trial 4 85 LeafCutoff.upper⟩,
  ⟨[], .trial 4 85 LeafCutoff.upper⟩,
  ⟨[], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![512 / 4096, 1781 / 4096, 1588 / 4096]⟩,
  ⟨[], .trial 4 26 LeafCutoff.upper⟩,
  ⟨[], .trial 4 24 LeafCutoff.upper⟩]

def pending3700 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩] ++ pending3693.drop 5

def leaves3694to3700 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3701to3712 : List Visit := [
  ⟨[], .trial 4 26 LeafCutoff.upper⟩,
  ⟨[], .trial 4 24 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1576 / 4096)], .trial 4 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 2 (1505 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 0 (775 / 4096), .lower 2 (1508 / 4096)], .trial 4 27 LeafCutoff.upper⟩,
  ⟨[.lower 0 (600 / 4096)], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 0 (610 / 4096), .upper 1 (1759 / 4096)], .splitTwists ![817 / 4096, 1637 / 4096, 1511 / 4096]⟩,
  ⟨[], .trial 4 26 LeafCutoff.upper⟩,
  ⟨[], .trial 4 26 LeafCutoff.upper⟩]

def pending3712 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨610 / 4096, 817 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨610 / 4096, 817 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨817 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨817 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨817 / 4096, 1024 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨817 / 4096, 1024 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 5]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩] ++ pending3700.drop 3

def leaves3701to3712 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 4]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1576 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨775 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1508 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨610 / 4096, 817 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨610 / 4096, 817 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3713to3719 : List Visit := [
  ⟨[], .trial 4 26 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1651 / 4096), .upper 2 (1523 / 4096)], .trial 4 26 LeafCutoff.upper⟩,
  ⟨[], .trial 4 82 LeafCutoff.upper⟩,
  ⟨[], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[], .trial 4 82 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1651 / 4096), .upper 2 (1523 / 4096)], .trial 4 82 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1526 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending3719 : List Cell :=
  pending3712.drop 7

def leaves3713to3719 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨610 / 4096, 817 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨610 / 4096, 817 / 4096⟩, ⟨1637 / 4096, 1651 / 4096⟩, ⟨1511 / 4096, 1523 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨817 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨817 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨817 / 4096, 1024 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨817 / 4096, 1024 / 4096⟩, ⟨1637 / 4096, 1651 / 4096⟩, ⟨1511 / 4096, 1523 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3720to3734 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 4 43 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1654 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1589 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (775 / 4096)], .trial 4 27 LeafCutoff.upper⟩,
  ⟨[.lower 0 (600 / 4096), .lower 2 (1592 / 4096), .upper 1 (1584 / 4096), .upper 2 (1660 / 4096)], .trial 4 27 LeafCutoff.upper⟩,
  ⟨[.lower 0 (610 / 4096), .upper 1 (1565 / 4096), .upper 2 (1641 / 4096)], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 4 42 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (1921 / 4096), .upper 2 (1671 / 4096)], .trial 4 57 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1654 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1589 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending3734 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 5]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 5]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩] ++ pending3719.drop 3

def leaves3720to3734 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 4]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨775 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 5]⟩, ![⟨600 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1584 / 4096⟩, ⟨1592 / 4096, 1660 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨610 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1565 / 4096⟩, ⟨1588 / 4096, 1641 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 4]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 1921 / 4096⟩, ⟨1588 / 4096, 1671 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3735to3748 : List Visit := [
  ⟨[.lower 0 (775 / 4096)], .trial 4 27 LeafCutoff.upper⟩,
  ⟨[.lower 0 (600 / 4096), .lower 2 (1592 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (610 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitTwists ![512 / 4096, 1781 / 4096, 1894 / 4096]⟩,
  ⟨[], .trial 4 12 LeafCutoff.upper⟩,
  ⟨[], .trial 4 12 LeafCutoff.upper⟩,
  ⟨[], .trial 4 12 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1820 / 4096), .upper 2 (1948 / 4096)], .trial 4 12 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (1701 / 4096)], .trial 4 46 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩]

def pending3748 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 5]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 5]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩] ++ pending3734.drop 5

def leaves3735to3748 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨775 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨1781 / 4096, 1820 / 4096⟩, ⟨1894 / 4096, 1948 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 4]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1701 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3749to3766 : List Visit := [
  ⟨[.lower 0 (775 / 4096)], .trial 4 27 LeafCutoff.upper⟩,
  ⟨[.lower 0 (600 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (610 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 4 49 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (775 / 4096)], .trial 4 111 LeafCutoff.upper⟩,
  ⟨[.lower 0 (600 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (610 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1820 / 4096), .upper 2 (1948 / 4096)], .trial 4 49 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1536 / 4096, 1248 / 4096, 1588 / 4096]⟩,
  ⟨[], .trial 4 85 LeafCutoff.upper⟩,
  ⟨[], .trial 4 85 LeafCutoff.upper⟩]

def pending3766 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩] ++ pending3748.drop 8

def leaves3749to3766 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨775 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨775 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨512 / 4096, 1024 / 4096⟩, ⟨1781 / 4096, 1820 / 4096⟩, ⟨1894 / 4096, 1948 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3767to3772 : List Visit := [
  ⟨[], .trial 4 68 LeafCutoff.upper⟩,
  ⟨[], .trial 4 70 LeafCutoff.upper⟩,
  ⟨[], .trial 4 85 LeafCutoff.upper⟩,
  ⟨[], .trial 4 85 LeafCutoff.upper⟩,
  ⟨[], .trial 4 68 LeafCutoff.upper⟩,
  ⟨[], .trial 4 90 LeafCutoff.upper⟩]

def pending3772 : List Cell :=
  pending3766.drop 6

def leaves3767to3772 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨982 / 4096, 1248 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1248 / 4096, 1515 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3773to3792 : List Visit := [
  ⟨[], .trial 4 72 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1536 / 4096, 1781 / 4096, 1588 / 4096]⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1576 / 4096)], .trial 4 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 2 (1505 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 2 (1508 / 4096)], .trial 4 43 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.upper 1 (1759 / 4096)], .splitTwists ![1280 / 4096, 1637 / 4096, 1511 / 4096]⟩,
  ⟨[], .trial 4 82 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (1575 / 4096), .upper 2 (1569 / 4096)], .trial 4 82 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1551 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1516 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1518 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩]

def pending3792 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 5]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩] ++ pending3772.drop 2

def leaves3773to3792 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨982 / 4096, 1515 / 4096⟩, ⟨1741 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 4]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1576 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1508 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![2, 6, 8]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1515 / 4096, 1575 / 4096⟩, ⟨1511 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![3, 6, 8]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3793to3799 : List Visit := [
  ⟨[], .trial 4 82 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1651 / 4096), .upper 2 (1523 / 4096)], .trial 4 82 LeafCutoff.upper⟩,
  ⟨[], .trial 4 54 LeafCutoff.upper⟩,
  ⟨[], .trial 4 78 LeafCutoff.upper⟩,
  ⟨[], .trial 4 54 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1651 / 4096), .upper 2 (1523 / 4096)], .trial 4 92 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1526 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending3799 : List Cell :=
  pending3792.drop 7

def leaves3793to3799 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1637 / 4096, 1651 / 4096⟩, ⟨1511 / 4096, 1523 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1637 / 4096⟩, ⟨1511 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1637 / 4096, 1759 / 4096⟩, ⟨1435 / 4096, 1511 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1637 / 4096, 1651 / 4096⟩, ⟨1511 / 4096, 1523 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3800to3810 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 4 43 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1654 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1589 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitTwists ![1280 / 4096, 1648 / 4096, 1664 / 4096]⟩,
  ⟨[], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[], .trial 4 48 LeafCutoff.upper⟩,
  ⟨[], .trial 4 28 LeafCutoff.upper⟩,
  ⟨[], .trial 4 48 LeafCutoff.upper⟩]

def pending3810 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1648 / 4096⟩, ⟨1664 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1648 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1664 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1648 / 4096, 1781 / 4096⟩, ⟨1664 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 5]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 5]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩] ++ pending3799.drop 1

def leaves3800to3810 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![0, 2, 4]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1515 / 4096, 1648 / 4096⟩, ⟨1588 / 4096, 1664 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1515 / 4096, 1648 / 4096⟩, ⟨1664 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1648 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1664 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1024 / 4096, 1280 / 4096⟩, ⟨1648 / 4096, 1781 / 4096⟩, ⟨1664 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1648 / 4096⟩, ⟨1588 / 4096, 1664 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3811to3817 : List Visit := [
  ⟨[], .trial 4 63 LeafCutoff.upper⟩,
  ⟨[], .trial 4 54 LeafCutoff.upper⟩,
  ⟨[], .trial 4 63 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1592 / 4096), .upper 1 (1584 / 4096), .upper 2 (1660 / 4096)], .trial 4 43 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1565 / 4096), .upper 2 (1641 / 4096)], .trial 4 37 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 4 92 LeafCutoff.upper⟩]

def leaves3811to3817 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1648 / 4096⟩, ⟨1664 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1648 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1664 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 4]⟩, ![⟨1280 / 4096, 1536 / 4096⟩, ⟨1648 / 4096, 1781 / 4096⟩, ⟨1664 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 2, 5]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1584 / 4096⟩, ⟨1592 / 4096, 1660 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![1, 3, 4]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1515 / 4096, 1565 / 4096⟩, ⟨1588 / 4096, 1641 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3687to3693 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3687to3693 pending3686)
      pending3693 leaves3687to3693 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3694to3700 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3694to3700 pending3693)
      pending3700 leaves3694to3700 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3701to3712 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3701to3712 pending3700)
      pending3712 leaves3701to3712 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3713to3719 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3713to3719 pending3712)
      pending3719 leaves3713to3719 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3720to3734 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3720to3734 pending3719)
      pending3734 leaves3720to3734 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3735to3748 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3735to3748 pending3734)
      pending3748 leaves3735to3748 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3749to3766 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3749to3766 pending3748)
      pending3766 leaves3749to3766 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3767to3772 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3767to3772 pending3766)
      pending3772 leaves3767to3772 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3773to3792 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3773to3792 pending3772)
      pending3792 leaves3773to3792 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3793to3799 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3793to3799 pending3792)
      pending3799 leaves3793to3799 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3800to3810 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3800to3810 pending3799)
      pending3810 leaves3800to3810 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3811to3817 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3811to3817 pending3810)
      pending3817 leaves3811to3817 = true := by
  decide +kernel

def visits : List Visit := visits3687to3693 ++ visits3694to3700 ++ visits3701to3712 ++ visits3713to3719 ++ visits3720to3734 ++ visits3735to3748 ++ visits3749to3766 ++ visits3767to3772 ++ visits3773to3792 ++ visits3793to3799 ++ visits3800to3810 ++ visits3811to3817

def leaves : List Box := leaves3687to3693 ++ leaves3694to3700 ++ leaves3701to3712 ++ leaves3713to3719 ++ leaves3720to3734 ++ leaves3735to3748 ++ leaves3749to3766 ++ leaves3767to3772 ++ leaves3773to3792 ++ leaves3793to3799 ++ leaves3800to3810 ++ leaves3811to3817

/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending3686 pending3817 visits leaves := by
  have step3693 : Segment problem Order22Data.data
      pending3686 pending3693 visits3687to3693 leaves3687to3693 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3687to3693)
  have step3700 : Segment problem Order22Data.data
      pending3693 pending3700 visits3694to3700 leaves3694to3700 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3694to3700)
  have step3712 : Segment problem Order22Data.data
      pending3700 pending3712 visits3701to3712 leaves3701to3712 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3701to3712)
  have step3719 : Segment problem Order22Data.data
      pending3712 pending3719 visits3713to3719 leaves3713to3719 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3713to3719)
  have step3734 : Segment problem Order22Data.data
      pending3719 pending3734 visits3720to3734 leaves3720to3734 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3720to3734)
  have step3748 : Segment problem Order22Data.data
      pending3734 pending3748 visits3735to3748 leaves3735to3748 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3735to3748)
  have step3766 : Segment problem Order22Data.data
      pending3748 pending3766 visits3749to3766 leaves3749to3766 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3749to3766)
  have step3772 : Segment problem Order22Data.data
      pending3766 pending3772 visits3767to3772 leaves3767to3772 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3767to3772)
  have step3792 : Segment problem Order22Data.data
      pending3772 pending3792 visits3773to3792 leaves3773to3792 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3773to3792)
  have step3799 : Segment problem Order22Data.data
      pending3792 pending3799 visits3793to3799 leaves3793to3799 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3793to3799)
  have step3810 : Segment problem Order22Data.data
      pending3799 pending3810 visits3800to3810 leaves3800to3810 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3800to3810)
  have step3817 : Segment problem Order22Data.data
      pending3810 pending3817 visits3811to3817 leaves3811to3817 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3811to3817)
  intro tail more h
  exact Segment.append step3693 (Segment.append step3700 (Segment.append step3712 (Segment.append step3719 (Segment.append step3734 (Segment.append step3748 (Segment.append step3766 (Segment.append step3772 (Segment.append step3792 (Segment.append step3799 (Segment.append step3810 (step3817))))))))))) (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits3687to3817

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits3687to3817.segment
