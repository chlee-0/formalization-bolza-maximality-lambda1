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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits4585to4811

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits4585to4622 : List Visit := [
  ⟨[.upper 1 (1557 / 4096), .upper 2 (1434 / 4096)], .trial 1 66 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1374 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1491 / 4096), .upper 2 (1491 / 4096)], .splitLengths⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (971 / 4096)], .splitTwists ![1072 / 4096, 1474 / 4096, 1474 / 4096]⟩,
  ⟨[], .trial 1 33 LeafCutoff.upper⟩,
  ⟨[], .trial 1 36 LeafCutoff.upper⟩,
  ⟨[], .trial 1 33 LeafCutoff.upper⟩,
  ⟨[.lower 0 (971 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1386 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (947 / 4096)], .splitLengths⟩,
  ⟨[.lower 0 (1055 / 4096)], .splitTwists ![1114 / 4096, 1457 / 4096, 1457 / 4096]⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .trial 1 151 LeafCutoff.upper⟩,
  ⟨[], .trial 1 3 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1555 / 4096), .upper 2 (1555 / 4096)], .splitLengths⟩,
  ⟨[.lower 0 (1106 / 4096), .upper 1 (1522 / 4096), .upper 2 (1522 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1081 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1055 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1094 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending4622 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1114 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1114 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1114 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1114 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 9, 8]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 9, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 8]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 8]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩] ++ pending4584.drop 9

def leaves4585to4622 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨1072 / 4096, 1173 / 4096⟩, ⟨1516 / 4096, 1557 / 4096⟩, ⟨1398 / 4096, 1434 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨971 / 4096, 1072 / 4096⟩, ⟨1457 / 4096, 1474 / 4096⟩, ⟨1457 / 4096, 1474 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨971 / 4096, 1072 / 4096⟩, ⟨1457 / 4096, 1474 / 4096⟩, ⟨1474 / 4096, 1491 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨971 / 4096, 1072 / 4096⟩, ⟨1474 / 4096, 1491 / 4096⟩, ⟨1457 / 4096, 1474 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨1072 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1474 / 4096⟩, ⟨1457 / 4096, 1474 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨1072 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1474 / 4096⟩, ⟨1474 / 4096, 1491 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨1072 / 4096, 1173 / 4096⟩, ⟨1474 / 4096, 1491 / 4096⟩, ⟨1457 / 4096, 1474 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1055 / 4096, 1114 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1055 / 4096, 1114 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1055 / 4096, 1114 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![12, 16, 16]⟩, ![⟨1106 / 4096, 1114 / 4096⟩, ⟨1457 / 4096, 1522 / 4096⟩, ⟨1457 / 4096, 1522 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4623to4639 : List Visit := [
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1555 / 4096), .upper 2 (1555 / 4096)], .splitLengths⟩,
  ⟨[.upper 1 (1522 / 4096), .upper 2 (1522 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1142 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1118 / 4096), .upper 1 (1476 / 4096), .upper 2 (1476 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1002 / 4096), .upper 1 (1535 / 4096), .upper 2 (1531 / 4096)], .splitTwists ![1087 / 4096, 1437 / 4096, 1435 / 4096]⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1428 / 4096)], .trial 1 14 LeafCutoff.upper⟩,
  ⟨[.upper 2 (1426 / 4096)], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1002 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending4639 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1087 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1437 / 4096⟩, ⟨1339 / 4096, 1435 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1087 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1437 / 4096⟩, ⟨1435 / 4096, 1531 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1087 / 4096, 1173 / 4096⟩, ⟨1437 / 4096, 1535 / 4096⟩, ⟨1339 / 4096, 1435 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1087 / 4096, 1173 / 4096⟩, ⟨1437 / 4096, 1535 / 4096⟩, ⟨1435 / 4096, 1531 / 4096⟩]⟩] ++ pending4622.drop 5

def leaves4623to4639 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1114 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1114 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1114 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![12, 16, 16]⟩, ![⟨1114 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1522 / 4096⟩, ⟨1457 / 4096, 1522 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![13, 16, 16]⟩, ![⟨1142 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1555 / 4096⟩, ⟨1457 / 4096, 1555 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![13, 16, 17]⟩, ![⟨1118 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1476 / 4096⟩, ⟨1457 / 4096, 1476 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1002 / 4096, 1087 / 4096⟩, ⟨1339 / 4096, 1437 / 4096⟩, ⟨1339 / 4096, 1435 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1002 / 4096, 1087 / 4096⟩, ⟨1339 / 4096, 1428 / 4096⟩, ⟨1435 / 4096, 1531 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1002 / 4096, 1087 / 4096⟩, ⟨1437 / 4096, 1535 / 4096⟩, ⟨1339 / 4096, 1426 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4640to4649 : List Visit := [
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1428 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 2 (1426 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (1395 / 4096), .upper 2 (1395 / 4096)], .trial 1 68 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1130 / 4096)], .trial 1 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1082 / 4096)], .splitTwists ![1127 / 4096, 1457 / 4096, 1457 / 4096]⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩]

def pending4649 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1082 / 4096, 1127 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1082 / 4096, 1127 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1127 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1127 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1127 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1127 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩] ++ pending4639.drop 8

def leaves4640to4649 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1087 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1437 / 4096⟩, ⟨1339 / 4096, 1435 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1087 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1428 / 4096⟩, ⟨1435 / 4096, 1531 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1087 / 4096, 1173 / 4096⟩, ⟨1437 / 4096, 1535 / 4096⟩, ⟨1339 / 4096, 1426 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 9, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1395 / 4096⟩, ⟨1339 / 4096, 1395 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 8]⟩, ![⟨1130 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1082 / 4096, 1127 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1082 / 4096, 1127 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4650to4657 : List Visit := [
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1462 / 4096), .upper 2 (1462 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1462 / 4096), .upper 2 (1462 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1031 / 4096), .upper 1 (1447 / 4096), .upper 2 (1447 / 4096)], .distortion 1 LeafCutoff.upper⟩]

def pending4657 : List Cell :=
  pending4649.drop 8

def leaves4650to4657 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1082 / 4096, 1127 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1082 / 4096, 1127 / 4096⟩, ⟨1457 / 4096, 1462 / 4096⟩, ⟨1457 / 4096, 1462 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1127 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1127 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1127 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1127 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1462 / 4096⟩, ⟨1457 / 4096, 1462 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 9]⟩, ![⟨1031 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1447 / 4096⟩, ⟨1339 / 4096, 1447 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4658to4672 : List Visit := [
  ⟨[.lower 0 (824 / 4096), .upper 1 (1451 / 4096), .upper 2 (1447 / 4096)], .splitTwists ![998 / 4096, 1395 / 4096, 1393 / 4096]⟩,
  ⟨[], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1392 / 4096)], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[.upper 2 (1391 / 4096)], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[.lower 0 (824 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1392 / 4096)], .splitLengths⟩,
  ⟨[.upper 1 (1342 / 4096), .upper 2 (1396 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1433 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1397 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1031 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1398 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩]

def pending4672 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1395 / 4096, 1451 / 4096⟩, ⟨1339 / 4096, 1393 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1395 / 4096, 1451 / 4096⟩, ⟨1393 / 4096, 1447 / 4096⟩]⟩] ++ pending4657.drop 1

def leaves4658to4672 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1339 / 4096, 1395 / 4096⟩, ⟨1339 / 4096, 1393 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1339 / 4096, 1392 / 4096⟩, ⟨1393 / 4096, 1447 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1395 / 4096, 1451 / 4096⟩, ⟨1339 / 4096, 1391 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1395 / 4096⟩, ⟨1339 / 4096, 1393 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 10]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1342 / 4096⟩, ⟨1393 / 4096, 1396 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1031 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1392 / 4096⟩, ⟨1393 / 4096, 1447 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4673to4706 : List Visit := [
  ⟨[.upper 2 (1391 / 4096)], .splitLengths⟩,
  ⟨[.lower 2 (1387 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 2 (1349 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 0 (1031 / 4096), .lower 2 (1350 / 4096), .upper 1 (1439 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1362 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1502 / 4096)], .splitTwists ![736 / 4096, 1302 / 4096, 1811 / 4096]⟩,
  ⟨[], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (733 / 4096), .upper 1 (1383 / 4096), .upper 2 (1686 / 4096)], .trial 1 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (558 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (299 / 4096), .lower 1 (1308 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (681 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1336 / 4096), .upper 2 (1881 / 4096)], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (1280 / 4096), .upper 2 (1721 / 4096)], .trial 1 97 LeafCutoff.upper⟩,
  ⟨[.lower 1 (1192 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.separating 1)⟩,
  ⟨[.lower 0 (947 / 4096), .lower 1 (1196 / 4096)], .trial 1 149 LeafCutoff.upper⟩,
  ⟨[.lower 0 (824 / 4096), .upper 1 (1232 / 4096), .upper 2 (1783 / 4096)], .splitTwists ![998 / 4096, 1167 / 4096, 1679 / 4096]⟩,
  ⟨[], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1161 / 4096)], .trial 1 135 LeafCutoff.upper⟩]

def pending4706 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1167 / 4096, 1232 / 4096⟩, ⟨1575 / 4096, 1679 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1167 / 4096, 1232 / 4096⟩, ⟨1679 / 4096, 1783 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1167 / 4096⟩, ⟨1575 / 4096, 1679 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1167 / 4096⟩, ⟨1679 / 4096, 1783 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1167 / 4096, 1232 / 4096⟩, ⟨1575 / 4096, 1679 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1167 / 4096, 1232 / 4096⟩, ⟨1679 / 4096, 1783 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩, ⟨1811 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1811 / 4096, 2048 / 4096⟩]⟩] ++ pending4672.drop 5

def leaves4673to4706 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1031 / 4096, 1173 / 4096⟩, ⟨1395 / 4096, 1439 / 4096⟩, ⟨1350 / 4096, 1391 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩, ⟨1811 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨733 / 4096, 736 / 4096⟩, ⟨1302 / 4096, 1383 / 4096⟩, ⟨1575 / 4096, 1686 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1302 / 4096, 1336 / 4096⟩, ⟨1811 / 4096, 1881 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1280 / 4096, 1302 / 4096⟩, ⟨1575 / 4096, 1721 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1196 / 4096, 1302 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1103 / 4096, 1167 / 4096⟩, ⟨1575 / 4096, 1679 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1103 / 4096, 1161 / 4096⟩, ⟨1679 / 4096, 1783 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4707to4733 : List Visit := [
  ⟨[.upper 2 (1670 / 4096)], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[.lower 0 (824 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 1 106 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1161 / 4096)], .trial 1 88 LeafCutoff.upper⟩,
  ⟨[.upper 2 (1670 / 4096)], .splitLengths⟩,
  ⟨[.lower 1 (1195 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 1)⟩,
  ⟨[.lower 1 (1212 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1031 / 4096)], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1214 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1170 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1230 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 1 128 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (1383 / 4096), .upper 2 (1686 / 4096)], .trial 1 106 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1308 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (947 / 4096)], .splitLengths⟩,
  ⟨[.lower 0 (1055 / 4096), .upper 1 (1439 / 4096), .upper 2 (1771 / 4096)], .trial 1 51 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1002 / 4096), .upper 1 (1304 / 4096), .upper 2 (1577 / 4096)], .trial 1 128 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (947 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending4733 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 8]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 8]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩] ++ pending4706.drop 10

def leaves4707to4733 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1167 / 4096, 1232 / 4096⟩, ⟨1575 / 4096, 1670 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1167 / 4096⟩, ⟨1575 / 4096, 1679 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1161 / 4096⟩, ⟨1679 / 4096, 1783 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1031 / 4096, 1173 / 4096⟩, ⟨1167 / 4096, 1232 / 4096⟩, ⟨1575 / 4096, 1670 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩, ⟨1811 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1383 / 4096⟩, ⟨1575 / 4096, 1686 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1055 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1439 / 4096⟩, ⟨1575 / 4096, 1771 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1002 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1304 / 4096⟩, ⟨1575 / 4096, 1577 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4734to4752 : List Visit := [
  ⟨[.lower 0 (1130 / 4096)], .trial 1 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1082 / 4096), .upper 1 (1355 / 4096), .upper 2 (1645 / 4096)], .trial 1 28 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1031 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (824 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1336 / 4096), .upper 2 (1881 / 4096)], .trial 1 63 LeafCutoff.upper⟩,
  ⟨[.upper 2 (1502 / 4096)], .splitTwists ![736 / 4096, 1811 / 4096, 1302 / 4096]⟩,
  ⟨[], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[], .trial 1 23 LeafCutoff.upper⟩,
  ⟨[], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1881 / 4096), .upper 2 (1336 / 4096)], .trial 1 57 LeafCutoff.upper⟩,
  ⟨[], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (1686 / 4096), .upper 2 (1383 / 4096)], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1386 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (1308 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending4752 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1811 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1811 / 4096, 2048 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩]⟩] ++ pending4733.drop 9

def leaves4734to4752 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 8]⟩, ![⟨1130 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1082 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1355 / 4096⟩, ⟨1575 / 4096, 1645 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1302 / 4096, 1336 / 4096⟩, ⟨1811 / 4096, 1881 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1811 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1811 / 4096, 1881 / 4096⟩, ⟨1302 / 4096, 1336 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 1686 / 4096⟩, ⟨1302 / 4096, 1383 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4753to4774 : List Visit := [
  ⟨[.lower 0 (947 / 4096)], .splitLengths⟩,
  ⟨[.lower 0 (1055 / 4096), .upper 1 (1771 / 4096), .upper 2 (1439 / 4096)], .trial 1 123 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1002 / 4096), .lower 2 (1336 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (947 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1130 / 4096)], .trial 1 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1082 / 4096), .upper 1 (1652 / 4096), .upper 2 (1358 / 4096)], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1031 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (824 / 4096), .lower 2 (1312 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1881 / 4096), .upper 2 (1336 / 4096)], .trial 1 57 LeafCutoff.upper⟩,
  ⟨[.lower 0 (299 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitTwists ![1610 / 4096, 1339 / 4096, 1339 / 4096]⟩,
  ⟨[], .trial 1 84 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (1280 / 4096)], .trial 1 85 LeafCutoff.upper⟩,
  ⟨[.lower 1 (1192 / 4096), .lower 2 (1386 / 4096), .upper 1 (1302 / 4096), .upper 2 (1512 / 4096)], .trial 1 85 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1308 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending4774 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 4]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 5]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1610 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1610 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1610 / 4096, 2048 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1610 / 4096, 2048 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩] ++ pending4752.drop 8

def leaves4753to4774 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1055 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 1771 / 4096⟩, ⟨1302 / 4096, 1439 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 8]⟩, ![⟨1130 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 1811 / 4096⟩, ⟨1302 / 4096, 1502 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1082 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 1652 / 4096⟩, ⟨1302 / 4096, 1358 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1811 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1302 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1811 / 4096, 1881 / 4096⟩, ⟨1302 / 4096, 1336 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1280 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 5]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1192 / 4096, 1302 / 4096⟩, ⟨1386 / 4096, 1512 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4775to4786 : List Visit := [
  ⟨[.lower 1 (1196 / 4096)], .splitTwists ![1391 / 4096, 1267 / 4096, 1457 / 4096]⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .trial 1 99 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .trial 1 99 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1391 / 4096, 1221 / 4096, 1457 / 4096]⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .trial 1 71 LeafCutoff.upper⟩]

def pending4786 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩] ++ pending4774.drop 2

def leaves4775to4786 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1196 / 4096, 1267 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1196 / 4096, 1267 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1267 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1267 / 4096, 1339 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1196 / 4096, 1267 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1196 / 4096, 1267 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1267 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1267 / 4096, 1339 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4787to4794 : List Visit := [
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1330 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .trial 1 84 LeafCutoff.upper⟩,
  ⟨[], .trial 1 71 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1330 / 4096)], .trial 1 90 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1230 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending4794 : List Cell :=
  pending4786.drop 8

def leaves4787to4794 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1221 / 4096, 1330 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1221 / 4096, 1330 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4795to4811 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1280 / 4096)], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (1308 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1196 / 4096)], .splitTwists ![1391 / 4096, 1457 / 4096, 1267 / 4096]⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[], .trial 1 54 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1312 / 4096), .upper 1 (1483 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (1230 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def leaves4795to4811 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1280 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1196 / 4096, 1267 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1267 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1196 / 4096, 1267 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1173 / 4096, 1391 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1267 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1196 / 4096, 1267 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1267 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1196 / 4096, 1267 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨1391 / 4096, 1610 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1267 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨1173 / 4096, 1610 / 4096⟩, ⟨1339 / 4096, 1483 / 4096⟩, ⟨1312 / 4096, 1339 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4585to4622 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4585to4622 pending4584)
      pending4622 leaves4585to4622 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4623to4639 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4623to4639 pending4622)
      pending4639 leaves4623to4639 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4640to4649 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4640to4649 pending4639)
      pending4649 leaves4640to4649 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4650to4657 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4650to4657 pending4649)
      pending4657 leaves4650to4657 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4658to4672 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4658to4672 pending4657)
      pending4672 leaves4658to4672 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4673to4706 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4673to4706 pending4672)
      pending4706 leaves4673to4706 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4707to4733 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4707to4733 pending4706)
      pending4733 leaves4707to4733 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4734to4752 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4734to4752 pending4733)
      pending4752 leaves4734to4752 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4753to4774 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4753to4774 pending4752)
      pending4774 leaves4753to4774 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4775to4786 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4775to4786 pending4774)
      pending4786 leaves4775to4786 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4787to4794 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4787to4794 pending4786)
      pending4794 leaves4787to4794 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4795to4811 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4795to4811 pending4794)
      pending4811 leaves4795to4811 = true := by
  decide +kernel

def visits : List Visit := visits4585to4622 ++ visits4623to4639 ++ visits4640to4649 ++ visits4650to4657 ++ visits4658to4672 ++ visits4673to4706 ++ visits4707to4733 ++ visits4734to4752 ++ visits4753to4774 ++ visits4775to4786 ++ visits4787to4794 ++ visits4795to4811

def leaves : List Box := leaves4585to4622 ++ leaves4623to4639 ++ leaves4640to4649 ++ leaves4650to4657 ++ leaves4658to4672 ++ leaves4673to4706 ++ leaves4707to4733 ++ leaves4734to4752 ++ leaves4753to4774 ++ leaves4775to4786 ++ leaves4787to4794 ++ leaves4795to4811

/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending4584 pending4811 visits leaves := by
  have step4622 : Segment problem Order22Data.data
      pending4584 pending4622 visits4585to4622 leaves4585to4622 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4585to4622)
  have step4639 : Segment problem Order22Data.data
      pending4622 pending4639 visits4623to4639 leaves4623to4639 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4623to4639)
  have step4649 : Segment problem Order22Data.data
      pending4639 pending4649 visits4640to4649 leaves4640to4649 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4640to4649)
  have step4657 : Segment problem Order22Data.data
      pending4649 pending4657 visits4650to4657 leaves4650to4657 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4650to4657)
  have step4672 : Segment problem Order22Data.data
      pending4657 pending4672 visits4658to4672 leaves4658to4672 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4658to4672)
  have step4706 : Segment problem Order22Data.data
      pending4672 pending4706 visits4673to4706 leaves4673to4706 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4673to4706)
  have step4733 : Segment problem Order22Data.data
      pending4706 pending4733 visits4707to4733 leaves4707to4733 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4707to4733)
  have step4752 : Segment problem Order22Data.data
      pending4733 pending4752 visits4734to4752 leaves4734to4752 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4734to4752)
  have step4774 : Segment problem Order22Data.data
      pending4752 pending4774 visits4753to4774 leaves4753to4774 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4753to4774)
  have step4786 : Segment problem Order22Data.data
      pending4774 pending4786 visits4775to4786 leaves4775to4786 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4775to4786)
  have step4794 : Segment problem Order22Data.data
      pending4786 pending4794 visits4787to4794 leaves4787to4794 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4787to4794)
  have step4811 : Segment problem Order22Data.data
      pending4794 pending4811 visits4795to4811 leaves4795to4811 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4795to4811)
  intro tail more h
  exact Segment.append step4622 (Segment.append step4639 (Segment.append step4649 (Segment.append step4657 (Segment.append step4672 (Segment.append step4706 (Segment.append step4733 (Segment.append step4752 (Segment.append step4774 (Segment.append step4786 (Segment.append step4794 (step4811))))))))))) (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits4585to4811

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits4585to4811.segment
