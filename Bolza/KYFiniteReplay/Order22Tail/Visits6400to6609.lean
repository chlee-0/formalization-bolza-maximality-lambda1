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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits6400to6609

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits6400to6409 : List Visit := [
  ⟨[], .trial 7 85 LeafCutoff.upper⟩,
  ⟨[.upper 2 (-1723 / 4096)], .splitTwists ![1024 / 4096, -1024 / 4096, -1886 / 4096]⟩,
  ⟨[], .trial 11 27 LeafCutoff.upper⟩,
  ⟨[], .trial 11 27 LeafCutoff.upper⟩,
  ⟨[], .trial 11 27 LeafCutoff.upper⟩,
  ⟨[], .trial 11 27 LeafCutoff.upper⟩,
  ⟨[], .trial 11 118 LeafCutoff.upper⟩,
  ⟨[], .trial 11 61 LeafCutoff.upper⟩,
  ⟨[], .trial 11 85 LeafCutoff.upper⟩,
  ⟨[], .trial 11 61 LeafCutoff.upper⟩]

def pending6409 : List Cell :=
  pending6399.drop 2

def leaves6400to6409 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨1224 / 4096, 2048 / 4096⟩, ⟨-1225 / 4096, -401 / 4096⟩, ⟨-1813 / 4096, -1577 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-2048 / 4096, -1024 / 4096⟩, ⟨-2048 / 4096, -1886 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-2048 / 4096, -1024 / 4096⟩, ⟨-1886 / 4096, -1723 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, -1886 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨-1886 / 4096, -1723 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1024 / 4096⟩, ⟨-2048 / 4096, -1886 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1024 / 4096⟩, ⟨-1886 / 4096, -1723 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, -1886 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨-1886 / 4096, -1723 / 4096⟩]⟩] : List Cell).map Cell.box

def visits6410to6416 : List Visit := [
  ⟨[.upper 1 (-982 / 4096), .upper 2 (-1435 / 4096)], .splitTwists ![1024 / 4096, -1515 / 4096, -1742 / 4096]⟩,
  ⟨[], .trial 4 24 LeafCutoff.upper⟩,
  ⟨[], .trial 4 117 LeafCutoff.upper⟩,
  ⟨[], .trial 4 117 LeafCutoff.upper⟩,
  ⟨[], .trial 4 117 LeafCutoff.upper⟩,
  ⟨[], .trial 4 117 LeafCutoff.upper⟩,
  ⟨[], .trial 4 117 LeafCutoff.upper⟩]

def pending6416 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1515 / 4096, -982 / 4096⟩, ⟨-2048 / 4096, -1742 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1515 / 4096, -982 / 4096⟩, ⟨-1742 / 4096, -1435 / 4096⟩]⟩] ++ pending6409.drop 1

def leaves6410to6416 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-2048 / 4096, -1515 / 4096⟩, ⟨-2048 / 4096, -1742 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-2048 / 4096, -1515 / 4096⟩, ⟨-1742 / 4096, -1435 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-1515 / 4096, -982 / 4096⟩, ⟨-2048 / 4096, -1742 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-1515 / 4096, -982 / 4096⟩, ⟨-1742 / 4096, -1435 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1515 / 4096⟩, ⟨-2048 / 4096, -1742 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1515 / 4096⟩, ⟨-1742 / 4096, -1435 / 4096⟩]⟩] : List Cell).map Cell.box

def visits6417to6461 : List Visit := [
  ⟨[], .trial 4 117 LeafCutoff.upper⟩,
  ⟨[], .trial 4 117 LeafCutoff.upper⟩,
  ⟨[.upper 1 (-698 / 4096), .upper 2 (-1603 / 4096), .lower 1 (-1271 / 4096)], .trial 8 85 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (729 / 4096), .upper 1 (-729 / 4096), .upper 2 (-1282 / 4096)], .trial 2 117 LeafCutoff.upper⟩,
  ⟨[.lower 0 (261 / 4096), .upper 1 (-261 / 4096), .upper 2 (-1476 / 4096), .upper 0 (1664 / 4096), .lower 1 (-1664 / 4096)], .trial 5 117 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (-1430 / 4096), .upper 2 (-1430 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-1350 / 4096), .upper 2 (-1521 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-1448 / 4096), .upper 2 (-1448 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (611 / 4096), .upper 1 (-1433 / 4096), .upper 2 (-1433 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (506 / 4096), .upper 1 (-1394 / 4096), .upper 2 (-1480 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (375 / 4096), .upper 1 (-1443 / 4096), .upper 2 (-1443 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (829 / 4096), .upper 1 (-1434 / 4096), .upper 2 (-1434 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (793 / 4096), .upper 1 (-1415 / 4096), .upper 2 (-1458 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (757 / 4096), .upper 1 (-1440 / 4096), .upper 2 (-1440 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (916 / 4096), .upper 1 (-1435 / 4096), .upper 2 (-1435 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (900 / 4096), .upper 1 (-1425 / 4096), .upper 2 (-1447 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (884 / 4096), .upper 1 (-1437 / 4096), .upper 2 (-1437 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (941 / 4096), .upper 1 (-1426 / 4096), .upper 2 (-1426 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (926 / 4096), .upper 1 (-1416 / 4096), .upper 2 (-1438 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (910 / 4096), .upper 1 (-1429 / 4096), .upper 2 (-1429 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (851 / 4096), .upper 1 (-1397 / 4096), .upper 2 (-1441 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (817 / 4096), .upper 1 (-1422 / 4096), .upper 2 (-1422 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (676 / 4096), .upper 1 (-1357 / 4096), .upper 2 (-1446 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (586 / 4096), .upper 1 (-1408 / 4096), .upper 2 (-1408 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-1274 / 4096), .upper 2 (-1455 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-1380 / 4096), .upper 2 (-1380 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-1085 / 4096), .upper 2 (-1470 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-1321 / 4096), .upper 2 (-1321 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending6461 : List Cell :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩] : List Cell) ++
    pending6416.drop 9

def leaves6417to6461 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1515 / 4096, -982 / 4096⟩, ⟨-2048 / 4096, -1742 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1515 / 4096, -982 / 4096⟩, ⟨-1742 / 4096, -1435 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-1271 / 4096, -698 / 4096⟩, ⟨-2048 / 4096, -1603 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -729 / 4096⟩, ⟨-2048 / 4096, -1282 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 1664 / 4096⟩, ⟨-1664 / 4096, -261 / 4096⟩, ⟨-2048 / 4096, -1476 / 4096⟩]⟩] : List Cell).map Cell.box

def visits6462to6514 : List Visit := [
  ⟨[.lower 0 (299 / 4096), .upper 1 (-1103 / 4096), .upper 2 (-1103 / 4096)], .trial 1 117 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (290 / 4096), .upper 1 (-1097 / 4096), .upper 2 (-1475 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-991 / 4096), .upper 2 (-1551 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-1224 / 4096), .upper 2 (-1405 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-1134 / 4096), .upper 2 (-1487 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (821 / 4096), .upper 1 (-1101 / 4096), .upper 2 (-1476 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (751 / 4096), .upper 1 (-1050 / 4096), .upper 2 (-1516 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (754 / 4096), .upper 1 (-1167 / 4096), .upper 2 (-1442 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (677 / 4096), .upper 1 (-1121 / 4096), .upper 2 (-1483 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (976 / 4096), .upper 1 (-1102 / 4096), .upper 2 (-1476 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (947 / 4096), .upper 1 (-1077 / 4096), .upper 2 (-1496 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (949 / 4096), .upper 1 (-1136 / 4096), .upper 2 (-1459 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (919 / 4096), .upper 1 (-1113 / 4096), .upper 2 (-1480 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1042 / 4096), .upper 1 (-1103 / 4096), .upper 2 (-1476 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1029 / 4096), .upper 1 (-1091 / 4096), .upper 2 (-1487 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1030 / 4096), .upper 1 (-1120 / 4096), .upper 2 (-1468 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1017 / 4096), .upper 1 (-1108 / 4096), .upper 2 (-1478 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1061 / 4096), .upper 1 (-1091 / 4096), .upper 2 (-1468 / 4096), .lower 1 (-1108 / 4096), .lower 2 (-1489 / 4096), .upper 0 (1142 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1048 / 4096), .upper 1 (-1079 / 4096), .upper 2 (-1478 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1049 / 4096), .upper 1 (-1109 / 4096), .upper 2 (-1460 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1036 / 4096), .upper 1 (-1097 / 4096), .upper 2 (-1470 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (990 / 4096), .upper 1 (-1054 / 4096), .upper 2 (-1480 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (991 / 4096), .upper 1 (-1114 / 4096), .upper 2 (-1443 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (963 / 4096), .upper 1 (-1090 / 4096), .upper 2 (-1464 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (858 / 4096), .upper 1 (-1001 / 4096), .upper 2 (-1484 / 4096), .lower 1 (-1005 / 4096), .lower 2 (-1489 / 4096), .upper 0 (1137 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (861 / 4096), .upper 1 (-1124 / 4096), .upper 2 (-1408 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (796 / 4096), .upper 1 (-1076 / 4096), .upper 2 (-1450 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (487 / 4096), .upper 1 (-886 / 4096), .upper 2 (-1490 / 4096), .lower 1 (-917 / 4096), .lower 2 (-1533 / 4096), .upper 0 (1180 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (498 / 4096), .upper 1 (-1142 / 4096), .upper 2 (-1335 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (172 / 4096), .upper 1 (-1046 / 4096), .upper 2 (-1423 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-1174 / 4096), .upper 2 (-1174 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (897 / 4096), .upper 1 (-897 / 4096), .upper 2 (-897 / 4096)], .trial 0 117 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1079 / 4096), .upper 1 (-1079 / 4096), .upper 2 (-1460 / 4096), .lower 1 (-1124 / 4096), .lower 2 (-1517 / 4096), .lower 2 (-1517 / 4096), .upper 0 (1124 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1067 / 4096), .upper 1 (-1067 / 4096), .upper 2 (-1470 / 4096), .lower 1 (-1092 / 4096), .lower 2 (-1502 / 4096), .lower 2 (-1502 / 4096), .upper 0 (1092 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1068 / 4096), .upper 1 (-1097 / 4096), .upper 2 (-1451 / 4096), .lower 1 (-1107 / 4096), .lower 2 (-1464 / 4096), .upper 0 (1141 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1055 / 4096), .upper 1 (-1085 / 4096), .upper 2 (-1462 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1086 / 4096), .upper 1 (-1086 / 4096), .upper 2 (-1443 / 4096), .lower 1 (-1124 / 4096), .lower 2 (-1490 / 4096), .lower 2 (-1490 / 4096), .upper 0 (1124 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1073 / 4096), .upper 1 (-1073 / 4096), .upper 2 (-1453 / 4096), .lower 1 (-1092 / 4096), .lower 2 (-1477 / 4096), .lower 2 (-1477 / 4096), .upper 0 (1092 / 4096)], .excludeGeometry .threePath⟩]

def pending6514 : List Cell :=
  ([
  ⟨⟨273 / 100, 13 / 800, ![16, 16, 25]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![16, 17, 24]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![16, 17, 25]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![17, 16, 24]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![17, 16, 25]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![17, 17, 24]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![17, 17, 25]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![8, 8, 13]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![8, 9, 12]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![8, 9, 13]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![9, 8, 12]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![9, 8, 13]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![9, 9, 12]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![9, 9, 13]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![4, 4, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![4, 5, 6]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![4, 5, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 4, 6]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 4, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 5, 6]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 5, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![2, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![2, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 2, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 2, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩] : List Cell) ++
    pending6416.drop 13

def leaves6462to6514 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1103 / 4096⟩, ⟨-2048 / 4096, -1103 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![2, 2, 2]⟩, ![⟨897 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -897 / 4096⟩, ⟨-2048 / 4096, -897 / 4096⟩]⟩] : List Cell).map Cell.box

def visits6515to6557 : List Visit := [
  ⟨[.lower 0 (1029 / 4096), .upper 1 (-1029 / 4096), .upper 2 (-1464 / 4096), .lower 1 (-1083 / 4096), .lower 2 (-1535 / 4096), .lower 2 (-1535 / 4096), .upper 0 (1083 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1030 / 4096), .upper 1 (-1091 / 4096), .upper 2 (-1426 / 4096), .lower 1 (-1114 / 4096), .lower 2 (-1454 / 4096), .upper 0 (1183 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1004 / 4096), .upper 1 (-1066 / 4096), .upper 2 (-1447 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1068 / 4096), .upper 1 (-1068 / 4096), .upper 2 (-1408 / 4096), .lower 1 (-1149 / 4096), .lower 2 (-1508 / 4096), .lower 2 (-1508 / 4096), .upper 0 (1149 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1042 / 4096), .upper 1 (-1042 / 4096), .upper 2 (-1430 / 4096), .lower 1 (-1084 / 4096), .lower 2 (-1483 / 4096), .lower 2 (-1483 / 4096), .upper 0 (1084 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (949 / 4096), .upper 1 (-949 / 4096), .upper 2 (-1451 / 4096), .lower 1 (-1067 / 4096), .lower 2 (-1614 / 4096), .lower 2 (-1614 / 4096), .upper 0 (1067 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (952 / 4096), .upper 1 (-1079 / 4096), .upper 2 (-1373 / 4096), .lower 1 (-1132 / 4096), .lower 2 (-1436 / 4096), .upper 0 (1276 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (894 / 4096), .upper 1 (-1029 / 4096), .upper 2 (-1417 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1080 / 4096), .upper 1 (-1080 / 4096), .upper 2 (-1373 / 4096), .lower 1 (-1152 / 4096), .lower 2 (-1458 / 4096), .lower 2 (-1458 / 4096), .upper 0 (1152 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1055 / 4096), .upper 1 (-1055 / 4096), .upper 2 (-1395 / 4096), .lower 1 (-1087 / 4096), .lower 2 (-1433 / 4096), .lower 2 (-1433 / 4096), .upper 0 (1087 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1056 / 4096), .upper 1 (-1114 / 4096), .upper 2 (-1355 / 4096), .lower 1 (-1121 / 4096), .lower 2 (-1363 / 4096), .upper 0 (1188 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1031 / 4096), .upper 1 (-1090 / 4096), .upper 2 (-1378 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1091 / 4096), .upper 1 (-1091 / 4096), .upper 2 (-1337 / 4096), .lower 1 (-1156 / 4096), .lower 2 (-1413 / 4096), .lower 2 (-1413 / 4096), .upper 0 (1156 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1067 / 4096), .upper 1 (-1067 / 4096), .upper 2 (-1360 / 4096), .lower 1 (-1091 / 4096), .lower 2 (-1388 / 4096), .lower 2 (-1388 / 4096), .upper 0 (1091 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (979 / 4096), .upper 1 (-979 / 4096), .upper 2 (-1383 / 4096), .lower 1 (-1071 / 4096), .lower 2 (-1500 / 4096), .lower 2 (-1500 / 4096), .upper 0 (1071 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (891 / 4096), .upper 1 (-891 / 4096), .upper 2 (-1490 / 4096), .lower 1 (-951 / 4096), .lower 2 (-1574 / 4096), .lower 2 (-1574 / 4096), .upper 0 (951 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (828 / 4096), .upper 1 (-828 / 4096), .upper 2 (-1527 / 4096), .lower 1 (-844 / 4096), .lower 2 (-1551 / 4096), .lower 2 (-1551 / 4096), .upper 0 (844 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (832 / 4096), .upper 1 (-976 / 4096), .upper 2 (-1458 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (765 / 4096), .upper 1 (-920 / 4096), .upper 2 (-1496 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (924 / 4096), .upper 1 (-924 / 4096), .upper 2 (-1425 / 4096), .lower 1 (-954 / 4096), .lower 2 (-1464 / 4096), .lower 2 (-1464 / 4096), .upper 0 (954 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (864 / 4096), .upper 1 (-864 / 4096), .upper 2 (-1464 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (896 / 4096), .upper 1 (-1145 / 4096), .upper 2 (-1336 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (835 / 4096), .upper 1 (-1099 / 4096), .upper 2 (-1382 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (837 / 4096), .upper 1 (-1205 / 4096), .upper 2 (-1299 / 4096), .upper 0 (1874 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (771 / 4096), .upper 1 (-1162 / 4096), .upper 2 (-1346 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (981 / 4096), .upper 1 (-1101 / 4096), .upper 2 (-1299 / 4096), .lower 1 (-1146 / 4096), .lower 2 (-1349 / 4096), .upper 0 (1285 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (926 / 4096), .upper 1 (-1053 / 4096), .upper 2 (-1347 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (927 / 4096), .upper 1 (-1164 / 4096), .upper 2 (-1261 / 4096), .upper 0 (1715 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (870 / 4096), .upper 1 (-1120 / 4096), .upper 2 (-1311 / 4096), .upper 0 (1917 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (620 / 4096), .upper 1 (-950 / 4096), .upper 2 (-1356 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending6557 : List Cell :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![5, 5, 6]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 5, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![2, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![2, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 2, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 2, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩] : List Cell) ++
    pending6416.drop 13

def leaves6515to6557 : List Box := []

def visits6558to6605 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1055 / 4096), .upper 1 (-1055 / 4096), .upper 2 (-1261 / 4096), .upper 0 (1946 / 4096), .lower 1 (-1946 / 4096), .lower 1 (-1221 / 4096), .lower 2 (-1450 / 4096), .lower 2 (-1450 / 4096), .upper 0 (1221 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1005 / 4096), .upper 1 (-1005 / 4096), .upper 2 (-1311 / 4096), .lower 1 (-1084 / 4096), .lower 2 (-1405 / 4096), .lower 2 (-1405 / 4096), .upper 0 (1084 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1006 / 4096), .upper 1 (-1121 / 4096), .upper 2 (-1222 / 4096), .upper 0 (1609 / 4096), .lower 1 (-1808 / 4096), .lower 1 (-1167 / 4096), .lower 2 (-1271 / 4096), .upper 0 (1304 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (955 / 4096), .upper 1 (-1075 / 4096), .upper 2 (-1274 / 4096), .upper 0 (1767 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1076 / 4096), .upper 1 (-1076 / 4096), .upper 2 (-1181 / 4096), .upper 0 (1530 / 4096), .lower 1 (-1530 / 4096), .lower 1 (-1248 / 4096), .lower 2 (-1364 / 4096), .lower 2 (-1364 / 4096), .upper 0 (1248 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1029 / 4096), .upper 1 (-1029 / 4096), .upper 2 (-1236 / 4096), .upper 0 (1668 / 4096), .lower 1 (-1668 / 4096), .lower 1 (-1105 / 4096), .lower 2 (-1321 / 4096), .lower 2 (-1321 / 4096), .upper 0 (1105 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (841 / 4096), .upper 1 (-841 / 4096), .upper 2 (-1285 / 4096), .lower 1 (-1060 / 4096), .lower 2 (-1571 / 4096), .lower 2 (-1571 / 4096), .upper 0 (1060 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (624 / 4096), .upper 1 (-1179 / 4096), .upper 2 (-1179 / 4096), .upper 0 (1800 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (425 / 4096), .upper 1 (-1091 / 4096), .upper 2 (-1284 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-1206 / 4096), .upper 2 (-1206 / 4096), .upper 0 (1563 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (955 / 4096), .upper 1 (-1181 / 4096), .upper 2 (-1181 / 4096), .upper 0 (1399 / 4096), .lower 1 (-1720 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (901 / 4096), .upper 1 (-1138 / 4096), .upper 2 (-1235 / 4096), .upper 0 (1508 / 4096), .lower 1 (-1939 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (844 / 4096), .upper 1 (-1195 / 4096), .upper 2 (-1195 / 4096), .upper 0 (1322 / 4096), .lower 1 (-1852 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1029 / 4096), .upper 1 (-1139 / 4096), .upper 2 (-1139 / 4096), .upper 0 (1337 / 4096), .lower 1 (-1470 / 4096), .lower 1 (-1201 / 4096), .lower 2 (-1201 / 4096), .upper 0 (1337 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (980 / 4096), .upper 1 (-1095 / 4096), .upper 2 (-1196 / 4096), .upper 0 (1439 / 4096), .lower 1 (-1598 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (929 / 4096), .upper 1 (-1155 / 4096), .upper 2 (-1155 / 4096), .upper 0 (1264 / 4096), .lower 1 (-1545 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (714 / 4096), .upper 1 (-1001 / 4096), .upper 2 (-1209 / 4096), .upper 0 (1944 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (559 / 4096), .upper 1 (-1127 / 4096), .upper 2 (-1127 / 4096), .upper 0 (1397 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1096 / 4096), .upper 1 (-1096 / 4096), .upper 2 (-1096 / 4096), .upper 0 (1286 / 4096), .lower 1 (-1286 / 4096), .lower 1 (-1286 / 4096), .lower 2 (-1286 / 4096), .lower 2 (-1286 / 4096), .upper 0 (1286 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1050 / 4096), .upper 1 (-1050 / 4096), .upper 2 (-1155 / 4096), .upper 0 (1384 / 4096), .lower 1 (-1384 / 4096), .lower 1 (-1137 / 4096), .lower 2 (-1246 / 4096), .lower 2 (-1246 / 4096), .upper 0 (1137 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1003 / 4096), .upper 1 (-1113 / 4096), .upper 2 (-1113 / 4096), .upper 0 (1217 / 4096), .lower 1 (-1341 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1069 / 4096), .upper 1 (-1069 / 4096), .upper 2 (-1069 / 4096), .upper 0 (1179 / 4096), .lower 1 (-1179 / 4096), .lower 1 (-1179 / 4096), .lower 2 (-1179 / 4096), .lower 2 (-1179 / 4096), .upper 0 (1179 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (901 / 4096), .upper 1 (-901 / 4096), .upper 2 (-1129 / 4096), .upper 0 (1733 / 4096), .lower 1 (-1733 / 4096), .lower 1 (-1118 / 4096), .lower 2 (-1374 / 4096), .lower 2 (-1374 / 4096), .upper 0 (1118 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (787 / 4096), .upper 1 (-1042 / 4096), .upper 2 (-1042 / 4096), .upper 0 (1291 / 4096), .lower 1 (-1646 / 4096), .lower 1 (-1057 / 4096), .lower 2 (-1057 / 4096), .upper 0 (1291 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (949 / 4096), .upper 1 (-949 / 4096), .upper 2 (-949 / 4096), .upper 0 (1224 / 4096), .lower 1 (-1224 / 4096), .lower 1 (-1224 / 4096), .lower 2 (-1224 / 4096), .lower 2 (-1224 / 4096), .upper 0 (1224 / 4096)], .excludeGeometry .threePath⟩]

def pending6605 : List Cell :=
  pending6416.drop 13

def leaves6558to6605 : List Box := []

def visits6606to6609 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1832 / 4096), .upper 0 (1173 / 4096), .lower 1 (-1173 / 4096)], .trial 14 59 LeafCutoff.upper⟩,
  ⟨[.upper 2 (-1916 / 4096), .upper 0 (725 / 4096), .lower 1 (-725 / 4096)], .trial 15 59 LeafCutoff.upper⟩]

def leaves6606to6609 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 4]⟩, ![⟨0 / 4096, 1173 / 4096⟩, ⟨-1173 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, -1832 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 5]⟩, ![⟨0 / 4096, 725 / 4096⟩, ⟨-725 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, -1916 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6400to6409 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6400to6409 pending6399)
      pending6409 leaves6400to6409 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6410to6416 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6410to6416 pending6409)
      pending6416 leaves6410to6416 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6417to6461 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6417to6461 pending6416)
      pending6461 leaves6417to6461 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6462to6514 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6462to6514 pending6461)
      pending6514 leaves6462to6514 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6515to6557 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6515to6557 pending6514)
      pending6557 leaves6515to6557 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6558to6605 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6558to6605 pending6557)
      pending6605 leaves6558to6605 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6606to6609 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6606to6609 pending6605)
      pending6609 leaves6606to6609 = true := by
  decide +kernel

def visits : List Visit := visits6400to6409 ++
  visits6410to6416 ++
  visits6417to6461 ++
  visits6462to6514 ++
  visits6515to6557 ++
  visits6558to6605 ++
  visits6606to6609

def leaves : List Box := leaves6400to6409 ++
  leaves6410to6416 ++
  leaves6417to6461 ++
  leaves6462to6514 ++
  leaves6515to6557 ++
  leaves6558to6605 ++
  leaves6606to6609

set_option maxRecDepth 4096 in
/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending6399 pending6609 visits leaves := by
  have step6409 : Segment problem Order22Data.data
      pending6399 pending6409 visits6400to6409 leaves6400to6409 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6400to6409)
  have step6416 : Segment problem Order22Data.data
      pending6409 pending6416 visits6410to6416 leaves6410to6416 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6410to6416)
  have step6461 : Segment problem Order22Data.data
      pending6416 pending6461 visits6417to6461 leaves6417to6461 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6417to6461)
  have step6514 : Segment problem Order22Data.data
      pending6461 pending6514 visits6462to6514 leaves6462to6514 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6462to6514)
  have step6557 : Segment problem Order22Data.data
      pending6514 pending6557 visits6515to6557 leaves6515to6557 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6515to6557)
  have step6605 : Segment problem Order22Data.data
      pending6557 pending6605 visits6558to6605 leaves6558to6605 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6558to6605)
  have step6609 : Segment problem Order22Data.data
      pending6605 pending6609 visits6606to6609 leaves6606to6609 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6606to6609)
  have joined : Segment problem Order22Data.data pending6399 pending6609 visits leaves := by
    intro tail more h
    unfold visits leaves
    exact Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append step6409 step6416)
        step6461)
        step6514)
        step6557)
        step6605)
        step6609 (tail := tail) (more := more) h
  intro tail more h
  exact joined (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits6400to6609

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits6400to6609.segment
