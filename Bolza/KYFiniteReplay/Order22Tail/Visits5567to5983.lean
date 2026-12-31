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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits5567to5983

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits5567to5612 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (1430 / 4096), .upper 2 (-1430 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1350 / 4096), .upper 2 (-1521 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1448 / 4096), .upper 2 (-1448 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (611 / 4096), .lower 1 (1433 / 4096), .upper 2 (-1433 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (506 / 4096), .lower 1 (1394 / 4096), .upper 2 (-1480 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (375 / 4096), .lower 1 (1443 / 4096), .upper 2 (-1443 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (829 / 4096), .lower 1 (1434 / 4096), .upper 2 (-1434 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (793 / 4096), .lower 1 (1415 / 4096), .upper 2 (-1458 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (757 / 4096), .lower 1 (1440 / 4096), .upper 2 (-1440 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (916 / 4096), .lower 1 (1435 / 4096), .upper 2 (-1435 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (900 / 4096), .lower 1 (1425 / 4096), .upper 2 (-1447 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (884 / 4096), .lower 1 (1437 / 4096), .upper 2 (-1437 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (941 / 4096), .lower 1 (1426 / 4096), .upper 2 (-1426 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (926 / 4096), .lower 1 (1416 / 4096), .upper 2 (-1438 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (910 / 4096), .lower 1 (1429 / 4096), .upper 2 (-1429 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (851 / 4096), .lower 1 (1397 / 4096), .upper 2 (-1441 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (817 / 4096), .lower 1 (1422 / 4096), .upper 2 (-1422 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (676 / 4096), .lower 1 (1357 / 4096), .upper 2 (-1446 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (586 / 4096), .lower 1 (1408 / 4096), .upper 2 (-1408 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1274 / 4096), .upper 2 (-1455 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1380 / 4096), .upper 2 (-1380 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1085 / 4096), .upper 2 (-1470 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1321 / 4096), .upper 2 (-1321 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (299 / 4096), .lower 1 (1103 / 4096), .upper 2 (-1103 / 4096)], .splitTwists ![1173 / 4096, 1575 / 4096, -1576 / 4096]⟩,
  ⟨[.upper 1 (1501 / 4096)], .trial 1 96 LeafCutoff.upper⟩,
  ⟨[], .trial 1 114 LeafCutoff.upper⟩,
  ⟨[.lower 0 (299 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (-1502 / 4096)], .trial 1 114 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1501 / 4096)], .trial 1 96 LeafCutoff.upper⟩,
  ⟨[], .trial 1 60 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (-1502 / 4096)], .trial 1 112 LeafCutoff.upper⟩]

def pending5612 : List Cell :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩] : List Cell) ++
    pending5566.drop 1

def leaves5567to5612 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1501 / 4096⟩, ⟨-2048 / 4096, -1576 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1575 / 4096⟩, ⟨-1576 / 4096, -1103 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩, ⟨-1502 / 4096, -1103 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1501 / 4096⟩, ⟨-2048 / 4096, -1576 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1575 / 4096⟩, ⟨-1576 / 4096, -1103 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 2048 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩, ⟨-1502 / 4096, -1103 / 4096⟩]⟩] : List Cell).map Cell.box

def visits5613to5669 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (290 / 4096), .lower 1 (1097 / 4096), .upper 2 (-1475 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (991 / 4096), .upper 2 (-1551 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1224 / 4096), .upper 2 (-1405 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1134 / 4096), .upper 2 (-1487 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (821 / 4096), .lower 1 (1101 / 4096), .upper 2 (-1476 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (751 / 4096), .lower 1 (1050 / 4096), .upper 2 (-1516 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (754 / 4096), .lower 1 (1167 / 4096), .upper 2 (-1442 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (677 / 4096), .lower 1 (1121 / 4096), .upper 2 (-1483 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (976 / 4096), .lower 1 (1102 / 4096), .upper 2 (-1476 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (947 / 4096), .lower 1 (1077 / 4096), .upper 2 (-1496 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (949 / 4096), .lower 1 (1136 / 4096), .upper 2 (-1459 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (919 / 4096), .lower 1 (1113 / 4096), .upper 2 (-1480 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1042 / 4096), .lower 1 (1103 / 4096), .upper 2 (-1476 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1029 / 4096), .lower 1 (1091 / 4096), .upper 2 (-1487 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1030 / 4096), .lower 1 (1120 / 4096), .upper 2 (-1468 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1017 / 4096), .lower 1 (1108 / 4096), .upper 2 (-1478 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1061 / 4096), .lower 1 (1091 / 4096), .upper 2 (-1468 / 4096), .upper 1 (1108 / 4096), .lower 2 (-1489 / 4096), .upper 0 (1142 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1048 / 4096), .lower 1 (1079 / 4096), .upper 2 (-1478 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1049 / 4096), .lower 1 (1109 / 4096), .upper 2 (-1460 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1036 / 4096), .lower 1 (1097 / 4096), .upper 2 (-1470 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (990 / 4096), .lower 1 (1054 / 4096), .upper 2 (-1480 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (991 / 4096), .lower 1 (1114 / 4096), .upper 2 (-1443 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (963 / 4096), .lower 1 (1090 / 4096), .upper 2 (-1464 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (858 / 4096), .lower 1 (1001 / 4096), .upper 2 (-1484 / 4096), .upper 1 (1005 / 4096), .lower 2 (-1489 / 4096), .upper 0 (1137 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (861 / 4096), .lower 1 (1124 / 4096), .upper 2 (-1408 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (796 / 4096), .lower 1 (1076 / 4096), .upper 2 (-1450 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (487 / 4096), .lower 1 (886 / 4096), .upper 2 (-1490 / 4096), .upper 1 (917 / 4096), .lower 2 (-1533 / 4096), .upper 0 (1180 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (498 / 4096), .lower 1 (1142 / 4096), .upper 2 (-1335 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (172 / 4096), .lower 1 (1046 / 4096), .upper 2 (-1423 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1174 / 4096), .upper 2 (-1174 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (897 / 4096), .lower 1 (897 / 4096), .upper 2 (-897 / 4096)], .trial 0 62 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1079 / 4096), .lower 1 (1079 / 4096), .upper 2 (-1460 / 4096), .upper 1 (1124 / 4096), .lower 2 (-1517 / 4096), .lower 2 (-1517 / 4096), .upper 0 (1124 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1067 / 4096), .lower 1 (1067 / 4096), .upper 2 (-1470 / 4096), .upper 1 (1092 / 4096), .lower 2 (-1502 / 4096), .lower 2 (-1502 / 4096), .upper 0 (1092 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1068 / 4096), .lower 1 (1097 / 4096), .upper 2 (-1451 / 4096), .upper 1 (1107 / 4096), .lower 2 (-1464 / 4096), .upper 0 (1141 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1055 / 4096), .lower 1 (1085 / 4096), .upper 2 (-1462 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1086 / 4096), .lower 1 (1086 / 4096), .upper 2 (-1443 / 4096), .upper 1 (1124 / 4096), .lower 2 (-1490 / 4096), .lower 2 (-1490 / 4096), .upper 0 (1124 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1073 / 4096), .lower 1 (1073 / 4096), .upper 2 (-1453 / 4096), .upper 1 (1092 / 4096), .lower 2 (-1477 / 4096), .lower 2 (-1477 / 4096), .upper 0 (1092 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1029 / 4096), .lower 1 (1029 / 4096), .upper 2 (-1464 / 4096), .upper 1 (1083 / 4096), .lower 2 (-1535 / 4096), .lower 2 (-1535 / 4096), .upper 0 (1083 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1030 / 4096), .lower 1 (1091 / 4096), .upper 2 (-1426 / 4096), .upper 1 (1114 / 4096), .lower 2 (-1454 / 4096), .upper 0 (1183 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1004 / 4096), .lower 1 (1066 / 4096), .upper 2 (-1447 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending5669 : List Cell :=
  ([
  ⟨⟨273 / 100, 13 / 800, ![17, 17, 24]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 800, ![17, 17, 25]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![8, 8, 13]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![8, 9, 12]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![8, 9, 13]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![9, 8, 12]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![9, 8, 13]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![9, 9, 12]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![9, 9, 13]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![4, 4, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![4, 5, 6]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![4, 5, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 4, 6]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 4, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 5, 6]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 5, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![2, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![2, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 2, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 2, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩] : List Cell) ++
    pending5566.drop 5

def leaves5613to5669 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![2, 2, 2]⟩, ![⟨897 / 4096, 2048 / 4096⟩, ⟨897 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -897 / 4096⟩]⟩] : List Cell).map Cell.box

def visits5670to5707 : List Visit := [
  ⟨[.lower 0 (1068 / 4096), .lower 1 (1068 / 4096), .upper 2 (-1408 / 4096), .upper 1 (1149 / 4096), .lower 2 (-1508 / 4096), .lower 2 (-1508 / 4096), .upper 0 (1149 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1042 / 4096), .lower 1 (1042 / 4096), .upper 2 (-1430 / 4096), .upper 1 (1084 / 4096), .lower 2 (-1483 / 4096), .lower 2 (-1483 / 4096), .upper 0 (1084 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (949 / 4096), .lower 1 (949 / 4096), .upper 2 (-1451 / 4096), .upper 1 (1067 / 4096), .lower 2 (-1614 / 4096), .lower 2 (-1614 / 4096), .upper 0 (1067 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (952 / 4096), .lower 1 (1079 / 4096), .upper 2 (-1373 / 4096), .upper 1 (1132 / 4096), .lower 2 (-1436 / 4096), .upper 0 (1276 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (894 / 4096), .lower 1 (1029 / 4096), .upper 2 (-1417 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1080 / 4096), .lower 1 (1080 / 4096), .upper 2 (-1373 / 4096), .upper 1 (1152 / 4096), .lower 2 (-1458 / 4096), .lower 2 (-1458 / 4096), .upper 0 (1152 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1055 / 4096), .lower 1 (1055 / 4096), .upper 2 (-1395 / 4096), .upper 1 (1087 / 4096), .lower 2 (-1433 / 4096), .lower 2 (-1433 / 4096), .upper 0 (1087 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1056 / 4096), .lower 1 (1114 / 4096), .upper 2 (-1355 / 4096), .upper 1 (1121 / 4096), .lower 2 (-1363 / 4096), .upper 0 (1188 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1031 / 4096), .lower 1 (1090 / 4096), .upper 2 (-1378 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1091 / 4096), .lower 1 (1091 / 4096), .upper 2 (-1337 / 4096), .upper 1 (1156 / 4096), .lower 2 (-1413 / 4096), .lower 2 (-1413 / 4096), .upper 0 (1156 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1067 / 4096), .lower 1 (1067 / 4096), .upper 2 (-1360 / 4096), .upper 1 (1091 / 4096), .lower 2 (-1388 / 4096), .lower 2 (-1388 / 4096), .upper 0 (1091 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (979 / 4096), .lower 1 (979 / 4096), .upper 2 (-1383 / 4096), .upper 1 (1071 / 4096), .lower 2 (-1500 / 4096), .lower 2 (-1500 / 4096), .upper 0 (1071 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (891 / 4096), .lower 1 (891 / 4096), .upper 2 (-1490 / 4096), .upper 1 (951 / 4096), .lower 2 (-1574 / 4096), .lower 2 (-1574 / 4096), .upper 0 (951 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (828 / 4096), .lower 1 (828 / 4096), .upper 2 (-1527 / 4096), .upper 1 (844 / 4096), .lower 2 (-1551 / 4096), .lower 2 (-1551 / 4096), .upper 0 (844 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (832 / 4096), .lower 1 (976 / 4096), .upper 2 (-1458 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (765 / 4096), .lower 1 (920 / 4096), .upper 2 (-1496 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (924 / 4096), .lower 1 (924 / 4096), .upper 2 (-1425 / 4096), .upper 1 (954 / 4096), .lower 2 (-1464 / 4096), .lower 2 (-1464 / 4096), .upper 0 (954 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (864 / 4096), .lower 1 (864 / 4096), .upper 2 (-1464 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (896 / 4096), .lower 1 (1145 / 4096), .upper 2 (-1336 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (835 / 4096), .lower 1 (1099 / 4096), .upper 2 (-1382 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (837 / 4096), .lower 1 (1205 / 4096), .upper 2 (-1299 / 4096), .upper 0 (1874 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (771 / 4096), .lower 1 (1162 / 4096), .upper 2 (-1346 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (981 / 4096), .lower 1 (1101 / 4096), .upper 2 (-1299 / 4096), .upper 1 (1146 / 4096), .lower 2 (-1349 / 4096), .upper 0 (1285 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (926 / 4096), .lower 1 (1053 / 4096), .upper 2 (-1347 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (927 / 4096), .lower 1 (1164 / 4096), .upper 2 (-1261 / 4096), .upper 0 (1715 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (870 / 4096), .lower 1 (1120 / 4096), .upper 2 (-1311 / 4096), .upper 0 (1917 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (620 / 4096), .lower 1 (950 / 4096), .upper 2 (-1356 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending5707 : List Cell :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![5, 5, 6]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![5, 5, 7]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![2, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![2, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 2, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 2, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩] : List Cell) ++
    pending5566.drop 5

def leaves5670to5707 : List Box := []

def visits5708to5755 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1055 / 4096), .lower 1 (1055 / 4096), .upper 2 (-1261 / 4096), .upper 0 (1946 / 4096), .upper 1 (1946 / 4096), .upper 1 (1221 / 4096), .lower 2 (-1450 / 4096), .lower 2 (-1450 / 4096), .upper 0 (1221 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1005 / 4096), .lower 1 (1005 / 4096), .upper 2 (-1311 / 4096), .upper 1 (1084 / 4096), .lower 2 (-1405 / 4096), .lower 2 (-1405 / 4096), .upper 0 (1084 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1006 / 4096), .lower 1 (1121 / 4096), .upper 2 (-1222 / 4096), .upper 0 (1609 / 4096), .upper 1 (1808 / 4096), .upper 1 (1167 / 4096), .lower 2 (-1271 / 4096), .upper 0 (1304 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (955 / 4096), .lower 1 (1075 / 4096), .upper 2 (-1274 / 4096), .upper 0 (1767 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1076 / 4096), .lower 1 (1076 / 4096), .upper 2 (-1181 / 4096), .upper 0 (1530 / 4096), .upper 1 (1530 / 4096), .upper 1 (1248 / 4096), .lower 2 (-1364 / 4096), .lower 2 (-1364 / 4096), .upper 0 (1248 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1029 / 4096), .lower 1 (1029 / 4096), .upper 2 (-1236 / 4096), .upper 0 (1668 / 4096), .upper 1 (1668 / 4096), .upper 1 (1105 / 4096), .lower 2 (-1321 / 4096), .lower 2 (-1321 / 4096), .upper 0 (1105 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (841 / 4096), .lower 1 (841 / 4096), .upper 2 (-1285 / 4096), .upper 1 (1060 / 4096), .lower 2 (-1571 / 4096), .lower 2 (-1571 / 4096), .upper 0 (1060 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (624 / 4096), .lower 1 (1179 / 4096), .upper 2 (-1179 / 4096), .upper 0 (1800 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (425 / 4096), .lower 1 (1091 / 4096), .upper 2 (-1284 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1206 / 4096), .upper 2 (-1206 / 4096), .upper 0 (1563 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (955 / 4096), .lower 1 (1181 / 4096), .upper 2 (-1181 / 4096), .upper 0 (1399 / 4096), .upper 1 (1720 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (901 / 4096), .lower 1 (1138 / 4096), .upper 2 (-1235 / 4096), .upper 0 (1508 / 4096), .upper 1 (1939 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (844 / 4096), .lower 1 (1195 / 4096), .upper 2 (-1195 / 4096), .upper 0 (1322 / 4096), .upper 1 (1852 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1029 / 4096), .lower 1 (1139 / 4096), .upper 2 (-1139 / 4096), .upper 0 (1337 / 4096), .upper 1 (1470 / 4096), .upper 1 (1201 / 4096), .lower 2 (-1201 / 4096), .upper 0 (1337 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (980 / 4096), .lower 1 (1095 / 4096), .upper 2 (-1196 / 4096), .upper 0 (1439 / 4096), .upper 1 (1598 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (929 / 4096), .lower 1 (1155 / 4096), .upper 2 (-1155 / 4096), .upper 0 (1264 / 4096), .upper 1 (1545 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (714 / 4096), .lower 1 (1001 / 4096), .upper 2 (-1209 / 4096), .upper 0 (1944 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (559 / 4096), .lower 1 (1127 / 4096), .upper 2 (-1127 / 4096), .upper 0 (1397 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1096 / 4096), .lower 1 (1096 / 4096), .upper 2 (-1096 / 4096), .upper 0 (1286 / 4096), .upper 1 (1286 / 4096), .upper 1 (1286 / 4096), .lower 2 (-1286 / 4096), .lower 2 (-1286 / 4096), .upper 0 (1286 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (1050 / 4096), .lower 1 (1050 / 4096), .upper 2 (-1155 / 4096), .upper 0 (1384 / 4096), .upper 1 (1384 / 4096), .upper 1 (1137 / 4096), .lower 2 (-1246 / 4096), .lower 2 (-1246 / 4096), .upper 0 (1137 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1003 / 4096), .lower 1 (1113 / 4096), .upper 2 (-1113 / 4096), .upper 0 (1217 / 4096), .upper 1 (1341 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1069 / 4096), .lower 1 (1069 / 4096), .upper 2 (-1069 / 4096), .upper 0 (1179 / 4096), .upper 1 (1179 / 4096), .upper 1 (1179 / 4096), .lower 2 (-1179 / 4096), .lower 2 (-1179 / 4096), .upper 0 (1179 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (901 / 4096), .lower 1 (901 / 4096), .upper 2 (-1129 / 4096), .upper 0 (1733 / 4096), .upper 1 (1733 / 4096), .upper 1 (1118 / 4096), .lower 2 (-1374 / 4096), .lower 2 (-1374 / 4096), .upper 0 (1118 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (787 / 4096), .lower 1 (1042 / 4096), .upper 2 (-1042 / 4096), .upper 0 (1291 / 4096), .upper 1 (1646 / 4096), .upper 1 (1057 / 4096), .lower 2 (-1057 / 4096), .upper 0 (1291 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (949 / 4096), .lower 1 (949 / 4096), .upper 2 (-949 / 4096), .upper 0 (1224 / 4096), .upper 1 (1224 / 4096), .upper 1 (1224 / 4096), .lower 2 (-1224 / 4096), .lower 2 (-1224 / 4096), .upper 0 (1224 / 4096)], .excludeGeometry .threePath⟩]

def pending5755 : List Cell :=
  pending5566.drop 5

def leaves5708to5755 : List Box := []

def visits5756to5796 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1832 / 4096), .upper 0 (1173 / 4096), .upper 1 (1173 / 4096)], .trial 14 59 LeafCutoff.upper⟩,
  ⟨[.upper 2 (-1916 / 4096), .upper 0 (725 / 4096), .upper 1 (725 / 4096)], .trial 15 59 LeafCutoff.upper⟩,
  ⟨[.lower 1 (58 / 4096), .upper 2 (-1727 / 4096), .upper 0 (1508 / 4096), .upper 1 (793 / 4096)], .trial 12 85 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (420 / 4096), .upper 2 (-1959 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (227 / 4096), .upper 2 (-1976 / 4096), .upper 1 (241 / 4096), .lower 2 (-2013 / 4096), .upper 0 (652 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (607 / 4096), .upper 2 (-1936 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (495 / 4096), .upper 2 (-1954 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (436 / 4096), .upper 2 (-1960 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (357 / 4096), .upper 2 (-1968 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (535 / 4096), .upper 2 (-1948 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (474 / 4096), .upper 2 (-1957 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (375 / 4096), .upper 2 (-1949 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (281 / 4096), .upper 2 (-1957 / 4096), .upper 1 (304 / 4096), .lower 2 (-2020 / 4096), .upper 0 (551 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (487 / 4096), .upper 2 (-1937 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (420 / 4096), .upper 2 (-1946 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1955 / 4096), .upper 1 (274 / 4096), .upper 0 (571 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (521 / 4096), .upper 2 (-1915 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (387 / 4096), .upper 2 (-1932 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1949 / 4096), .upper 1 (216 / 4096), .upper 0 (618 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (579 / 4096), .upper 2 (-1868 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (308 / 4096), .upper 2 (-1904 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1915 / 4096), .upper 1 (380 / 4096), .upper 0 (581 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1933 / 4096), .upper 1 (308 / 4096), .upper 0 (500 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (418 / 4096), .upper 2 (-1892 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (231 / 4096), .upper 2 (-1911 / 4096), .upper 1 (259 / 4096), .lower 2 (-1982 / 4096), .upper 0 (541 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1893 / 4096), .upper 1 (416 / 4096), .upper 0 (514 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1911 / 4096), .upper 1 (344 / 4096), .upper 0 (437 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (278 / 4096), .upper 2 (-1870 / 4096), .upper 1 (364 / 4096), .upper 0 (555 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1889 / 4096), .upper 1 (293 / 4096), .upper 0 (475 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1906 / 4096), .upper 1 (283 / 4096), .upper 0 (472 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (382 / 4096), .upper 2 (-1822 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1861 / 4096), .upper 1 (194 / 4096), .upper 0 (554 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1619 / 4096), .upper 0 (1009 / 4096), .upper 1 (1009 / 4096)], .trial 9 48 LeafCutoff.upper⟩]

def pending5796 : List Cell :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 5]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![0, 0, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![0, 1, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![0, 1, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![1, 0, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![1, 0, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![1, 1, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![1, 1, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩] : List Cell) ++
    pending5566.drop 6

def leaves5756to5796 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 4]⟩, ![⟨0 / 4096, 1173 / 4096⟩, ⟨0 / 4096, 1173 / 4096⟩, ⟨-2048 / 4096, -1832 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 5]⟩, ![⟨0 / 4096, 725 / 4096⟩, ⟨0 / 4096, 725 / 4096⟩, ⟨-2048 / 4096, -1916 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 4]⟩, ![⟨0 / 4096, 1508 / 4096⟩, ⟨58 / 4096, 793 / 4096⟩, ⟨-2048 / 4096, -1727 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 4]⟩, ![⟨0 / 4096, 1009 / 4096⟩, ⟨0 / 4096, 1009 / 4096⟩, ⟨-2048 / 4096, -1619 / 4096⟩]⟩] : List Cell).map Cell.box

def visits5797to5865 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1823 / 4096), .upper 1 (505 / 4096), .upper 0 (505 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1862 / 4096), .upper 1 (355 / 4096), .upper 0 (355 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1775 / 4096), .upper 1 (402 / 4096), .upper 0 (589 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1817 / 4096), .upper 1 (261 / 4096), .upper 0 (432 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1726 / 4096), .upper 1 (480 / 4096), .upper 0 (480 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1770 / 4096), .upper 1 (334 / 4096), .upper 0 (334 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.upper 2 (-2020 / 4096), .upper 1 (186 / 4096), .upper 0 (378 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-2044 / 4096), .upper 1 (60 / 4096), .upper 0 (238 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1980 / 4096), .upper 1 (253 / 4096), .upper 0 (253 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-2006 / 4096), .upper 1 (123 / 4096), .upper 0 (123 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-2029 / 4096), .upper 1 (121 / 4096), .upper 0 (121 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1896 / 4096), .upper 1 (170 / 4096), .upper 0 (557 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1953 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1809 / 4096), .upper 1 (312 / 4096), .upper 0 (312 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1874 / 4096), .upper 1 (56 / 4096), .lower 2 (-2004 / 4096), .lower 2 (-2004 / 4096), .upper 0 (56 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (852 / 4096), .upper 2 (-1613 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (518 / 4096), .upper 2 (-1722 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1151 / 4096), .upper 2 (-1488 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (947 / 4096), .upper 2 (-1613 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (872 / 4096), .upper 2 (-1617 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (733 / 4096), .upper 2 (-1675 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1035 / 4096), .upper 2 (-1558 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (925 / 4096), .upper 2 (-1619 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (120 / 4096), .lower 1 (752 / 4096), .upper 2 (-1560 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (588 / 4096), .upper 2 (-1622 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (940 / 4096), .upper 2 (-1499 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (819 / 4096), .upper 2 (-1565 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1622 / 4096), .upper 1 (425 / 4096), .upper 0 (815 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (983 / 4096), .upper 2 (-1367 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (742 / 4096), .upper 2 (-1509 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1805 / 4096), .upper 1 (24 / 4096), .lower 2 (-1854 / 4096), .upper 0 (748 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1871 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (682 / 4096), .upper 2 (-1709 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (170 / 4096), .upper 2 (-1784 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1717 / 4096), .upper 1 (153 / 4096), .upper 0 (472 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1790 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (360 / 4096), .upper 2 (-1617 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1701 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (608 / 4096), .lower 1 (608 / 4096), .upper 2 (-1501 / 4096), .upper 1 (819 / 4096), .lower 2 (-1882 / 4096), .lower 2 (-1882 / 4096), .upper 0 (819 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (390 / 4096), .lower 1 (390 / 4096), .upper 2 (-1566 / 4096), .upper 1 (636 / 4096), .upper 0 (636 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (414 / 4096), .lower 1 (833 / 4096), .upper 2 (-1438 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (695 / 4096), .upper 2 (-1508 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (708 / 4096), .lower 1 (708 / 4096), .upper 2 (-1373 / 4096), .upper 1 (836 / 4096), .lower 2 (-1552 / 4096), .lower 2 (-1552 / 4096), .upper 0 (836 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (542 / 4096), .lower 1 (542 / 4096), .upper 2 (-1448 / 4096), .upper 1 (648 / 4096), .lower 2 (-1611 / 4096), .lower 2 (-1611 / 4096), .upper 0 (648 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1514 / 4096), .upper 1 (598 / 4096), .upper 0 (598 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (776 / 4096), .upper 2 (-1231 / 4096), .upper 1 (823 / 4096), .lower 2 (-1288 / 4096), .upper 0 (1292 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (444 / 4096), .upper 2 (-1394 / 4096), .upper 1 (468 / 4096), .lower 2 (-1428 / 4096), .upper 0 (806 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending5865 : List Cell :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 4]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 5]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![1, 1, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩] : List Cell) ++
    pending5566.drop 6

def leaves5797to5865 : List Box := []

def visits5866to5922 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (784 / 4096), .lower 1 (784 / 4096), .upper 2 (-1233 / 4096), .upper 1 (877 / 4096), .lower 2 (-1347 / 4096), .lower 2 (-1347 / 4096), .upper 0 (877 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (646 / 4096), .lower 1 (646 / 4096), .upper 2 (-1320 / 4096), .upper 1 (681 / 4096), .lower 2 (-1366 / 4096), .lower 2 (-1366 / 4096), .upper 0 (681 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (652 / 4096), .lower 1 (946 / 4096), .upper 2 (-1156 / 4096), .upper 0 (1517 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (480 / 4096), .lower 1 (839 / 4096), .upper 2 (-1252 / 4096), .upper 0 (1884 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (844 / 4096), .lower 1 (844 / 4096), .upper 2 (-1075 / 4096), .upper 0 (1442 / 4096), .upper 1 (1442 / 4096), .upper 1 (951 / 4096), .lower 2 (-1193 / 4096), .lower 2 (-1193 / 4096), .upper 0 (951 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (723 / 4096), .lower 1 (723 / 4096), .upper 2 (-1180 / 4096), .upper 0 (1780 / 4096), .upper 1 (1780 / 4096), .upper 1 (736 / 4096), .lower 2 (-1196 / 4096), .lower 2 (-1196 / 4096), .upper 0 (736 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1267 / 4096), .upper 1 (660 / 4096), .upper 0 (660 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1408 / 4096), .upper 1 (548 / 4096), .upper 0 (548 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (1046 / 4096), .upper 2 (-1046 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (549 / 4096), .upper 2 (-1390 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1110 / 4096), .upper 2 (-1110 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (1068 / 4096), .upper 2 (-1068 / 4096), .upper 0 (1832 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (872 / 4096), .upper 2 (-1262 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1111 / 4096), .upper 2 (-1111 / 4096), .upper 0 (1455 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (890 / 4096), .upper 2 (-890 / 4096), .upper 0 (1499 / 4096), .upper 1 (1013 / 4096), .lower 2 (-1013 / 4096), .upper 0 (1499 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (650 / 4096), .upper 2 (-1124 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (957 / 4096), .upper 2 (-957 / 4096), .upper 0 (1227 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1154 / 4096), .upper 1 (381 / 4096), .lower 2 (-1746 / 4096), .upper 0 (1043 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (816 / 4096), .upper 2 (-816 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (661 / 4096), .lower 1 (661 / 4096), .upper 2 (-661 / 4096), .upper 0 (1437 / 4096), .upper 1 (1437 / 4096), .upper 1 (1437 / 4096), .lower 2 (-1437 / 4096), .lower 2 (-1437 / 4096), .upper 0 (1437 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (279 / 4096), .lower 1 (279 / 4096), .upper 2 (-964 / 4096), .upper 1 (819 / 4096), .lower 2 (-1737 / 4096), .lower 2 (-1737 / 4096), .upper 0 (819 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (768 / 4096), .upper 2 (-768 / 4096), .upper 0 (1152 / 4096), .upper 1 (821 / 4096), .lower 2 (-821 / 4096), .upper 0 (1152 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (511 / 4096), .lower 1 (511 / 4096), .upper 2 (-511 / 4096), .upper 0 (1223 / 4096), .upper 1 (1223 / 4096), .upper 1 (1223 / 4096), .lower 2 (-1223 / 4096), .lower 2 (-1223 / 4096), .upper 0 (1223 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-845 / 4096), .upper 1 (845 / 4096), .upper 0 (845 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (287 / 4096), .upper 2 (-287 / 4096), .upper 1 (1126 / 4096), .lower 2 (-1126 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (307 / 4096), .lower 1 (307 / 4096), .upper 2 (-307 / 4096), .upper 0 (1192 / 4096), .upper 1 (1192 / 4096), .upper 1 (1192 / 4096), .lower 2 (-1192 / 4096), .lower 2 (-1192 / 4096), .upper 0 (1192 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-717 / 4096), .upper 0 (1998 / 4096), .upper 1 (1998 / 4096), .upper 1 (566 / 4096), .lower 2 (-1435 / 4096), .lower 2 (-1435 / 4096), .upper 0 (566 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (470 / 4096), .upper 2 (-470 / 4096), .upper 0 (915 / 4096), .upper 1 (1557 / 4096), .upper 1 (693 / 4096), .lower 2 (-693 / 4096), .upper 0 (915 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (1396 / 4096), .upper 1 (1396 / 4096), .upper 1 (1396 / 4096), .lower 2 (-1396 / 4096), .lower 2 (-1396 / 4096), .upper 0 (1396 / 4096)], .excludeGeometry .threePath⟩]

def leaves5866to5922 : List Box := []

def pending5922 : List Cell :=
  pending5566.drop 12

def visits5923to5944 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1077 / 4096), .upper 1 (-1077 / 4096), .lower 2 (1077 / 4096)], .splitTwists ![1562 / 4096, -1563 / 4096, 1562 / 4096]⟩,
  ⟨[], .trial 13 94 LeafCutoff.upper⟩,
  ⟨[], .trial 13 94 LeafCutoff.upper⟩,
  ⟨[], .trial 13 60 LeafCutoff.upper⟩,
  ⟨[], .trial 13 115 LeafCutoff.upper⟩,
  ⟨[], .trial 13 94 LeafCutoff.upper⟩,
  ⟨[], .trial 13 103 LeafCutoff.upper⟩,
  ⟨[], .trial 13 60 LeafCutoff.upper⟩,
  ⟨[], .trial 13 94 LeafCutoff.upper⟩,
  ⟨[.lower 0 (816 / 4096), .upper 1 (-816 / 4096), .lower 2 (1376 / 4096)], .splitTwists ![1432 / 4096, -1432 / 4096, 1712 / 4096]⟩,
  ⟨[], .trial 10 94 LeafCutoff.upper⟩,
  ⟨[], .trial 10 115 LeafCutoff.upper⟩,
  ⟨[], .trial 10 60 LeafCutoff.upper⟩,
  ⟨[], .trial 10 115 LeafCutoff.upper⟩,
  ⟨[], .trial 10 56 LeafCutoff.upper⟩,
  ⟨[], .trial 10 94 LeafCutoff.upper⟩,
  ⟨[], .trial 10 60 LeafCutoff.upper⟩,
  ⟨[], .trial 10 94 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩]

def pending5944 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 0, 0]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 0, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 0]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![0, 0, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![0, 1, 0]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![0, 1, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![1, 0, 0]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![1, 0, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![1, 1, 0]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 50, ![1, 1, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 25, ![0, 0, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 25, ![0, 1, 0]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 25, ![0, 1, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 25, ![1, 0, 0]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 25, ![1, 0, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 25, ![1, 1, 0]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 25, ![1, 1, 1]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩] ++ pending5922.drop 1

def leaves5923to5944 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1077 / 4096, 1562 / 4096⟩, ⟨-2048 / 4096, -1563 / 4096⟩, ⟨1077 / 4096, 1562 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1077 / 4096, 1562 / 4096⟩, ⟨-2048 / 4096, -1563 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1077 / 4096, 1562 / 4096⟩, ⟨-1563 / 4096, -1077 / 4096⟩, ⟨1077 / 4096, 1562 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1077 / 4096, 1562 / 4096⟩, ⟨-1563 / 4096, -1077 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1563 / 4096⟩, ⟨1077 / 4096, 1562 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1563 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨-1563 / 4096, -1077 / 4096⟩, ⟨1077 / 4096, 1562 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 0]⟩, ![⟨1562 / 4096, 2048 / 4096⟩, ⟨-1563 / 4096, -1077 / 4096⟩, ⟨1562 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 1]⟩, ![⟨816 / 4096, 1432 / 4096⟩, ⟨-2048 / 4096, -1432 / 4096⟩, ⟨1376 / 4096, 1712 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 1]⟩, ![⟨816 / 4096, 1432 / 4096⟩, ⟨-2048 / 4096, -1432 / 4096⟩, ⟨1712 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 1]⟩, ![⟨816 / 4096, 1432 / 4096⟩, ⟨-1432 / 4096, -816 / 4096⟩, ⟨1376 / 4096, 1712 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 1]⟩, ![⟨816 / 4096, 1432 / 4096⟩, ⟨-1432 / 4096, -816 / 4096⟩, ⟨1712 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 1]⟩, ![⟨1432 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1432 / 4096⟩, ⟨1376 / 4096, 1712 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 1]⟩, ![⟨1432 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1432 / 4096⟩, ⟨1712 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 1]⟩, ![⟨1432 / 4096, 2048 / 4096⟩, ⟨-1432 / 4096, -816 / 4096⟩, ⟨1376 / 4096, 1712 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 1]⟩, ![⟨1432 / 4096, 2048 / 4096⟩, ⟨-1432 / 4096, -816 / 4096⟩, ⟨1712 / 4096, 2048 / 4096⟩]⟩] : List Cell).map Cell.box

def visits5945to5962 : List Visit := [
  ⟨[.lower 0 (431 / 4096), .upper 1 (-1197 / 4096), .lower 2 (1197 / 4096)], .splitTwists ![1239 / 4096, -1623 / 4096, 1622 / 4096]⟩,
  ⟨[], .trial 6 44 LeafCutoff.upper⟩,
  ⟨[], .trial 6 134 LeafCutoff.upper⟩,
  ⟨[], .trial 6 60 LeafCutoff.upper⟩,
  ⟨[], .trial 6 115 LeafCutoff.upper⟩,
  ⟨[], .trial 6 94 LeafCutoff.upper⟩,
  ⟨[], .trial 6 94 LeafCutoff.upper⟩,
  ⟨[], .trial 6 60 LeafCutoff.upper⟩,
  ⟨[], .trial 6 94 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (994 / 4096), .upper 1 (-994 / 4096), .lower 2 (994 / 4096)], .trial 3 94 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (401 / 4096), .upper 1 (-401 / 4096), .lower 2 (1577 / 4096)], .splitTwists ![1224 / 4096, -1225 / 4096, 1812 / 4096]⟩,
  ⟨[], .trial 7 44 LeafCutoff.upper⟩,
  ⟨[], .trial 7 25 LeafCutoff.upper⟩,
  ⟨[], .trial 7 96 LeafCutoff.upper⟩]

def pending5962 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨401 / 4096, 1224 / 4096⟩, ⟨-1225 / 4096, -401 / 4096⟩, ⟨1812 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨1224 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1225 / 4096⟩, ⟨1577 / 4096, 1812 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨1224 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1225 / 4096⟩, ⟨1812 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨1224 / 4096, 2048 / 4096⟩, ⟨-1225 / 4096, -401 / 4096⟩, ⟨1577 / 4096, 1812 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨1224 / 4096, 2048 / 4096⟩, ⟨-1225 / 4096, -401 / 4096⟩, ⟨1812 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 0, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 0, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩] ++ pending5944.drop 6

def leaves5945to5962 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 1239 / 4096⟩, ⟨-2048 / 4096, -1623 / 4096⟩, ⟨1197 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 1239 / 4096⟩, ⟨-2048 / 4096, -1623 / 4096⟩, ⟨1622 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 1239 / 4096⟩, ⟨-1623 / 4096, -1197 / 4096⟩, ⟨1197 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨431 / 4096, 1239 / 4096⟩, ⟨-1623 / 4096, -1197 / 4096⟩, ⟨1622 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1239 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1623 / 4096⟩, ⟨1197 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1239 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1623 / 4096⟩, ⟨1622 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1239 / 4096, 2048 / 4096⟩, ⟨-1623 / 4096, -1197 / 4096⟩, ⟨1197 / 4096, 1622 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 1]⟩, ![⟨1239 / 4096, 2048 / 4096⟩, ⟨-1623 / 4096, -1197 / 4096⟩, ⟨1622 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 1]⟩, ![⟨994 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -994 / 4096⟩, ⟨994 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨401 / 4096, 1224 / 4096⟩, ⟨-2048 / 4096, -1225 / 4096⟩, ⟨1577 / 4096, 1812 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨401 / 4096, 1224 / 4096⟩, ⟨-2048 / 4096, -1225 / 4096⟩, ⟨1812 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨401 / 4096, 1224 / 4096⟩, ⟨-1225 / 4096, -401 / 4096⟩, ⟨1577 / 4096, 1812 / 4096⟩]⟩] : List Cell).map Cell.box

def visits5963to5974 : List Visit := [
  ⟨[], .trial 7 115 LeafCutoff.upper⟩,
  ⟨[], .trial 7 56 LeafCutoff.upper⟩,
  ⟨[], .trial 7 93 LeafCutoff.upper⟩,
  ⟨[], .trial 7 96 LeafCutoff.upper⟩,
  ⟨[], .trial 7 94 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1723 / 4096)], .splitTwists ![1024 / 4096, -1024 / 4096, 1885 / 4096]⟩,
  ⟨[], .trial 11 60 LeafCutoff.upper⟩,
  ⟨[], .trial 11 27 LeafCutoff.upper⟩,
  ⟨[], .trial 11 27 LeafCutoff.upper⟩,
  ⟨[], .trial 11 27 LeafCutoff.upper⟩,
  ⟨[], .trial 11 60 LeafCutoff.upper⟩,
  ⟨[], .trial 11 93 LeafCutoff.upper⟩]

def pending5974 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨1723 / 4096, 1885 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨1885 / 4096, 2048 / 4096⟩]⟩] ++ pending5962.drop 6

def leaves5963to5974 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨401 / 4096, 1224 / 4096⟩, ⟨-1225 / 4096, -401 / 4096⟩, ⟨1812 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨1224 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1225 / 4096⟩, ⟨1577 / 4096, 1812 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨1224 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1225 / 4096⟩, ⟨1812 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨1224 / 4096, 2048 / 4096⟩, ⟨-1225 / 4096, -401 / 4096⟩, ⟨1577 / 4096, 1812 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 2]⟩, ![⟨1224 / 4096, 2048 / 4096⟩, ⟨-1225 / 4096, -401 / 4096⟩, ⟨1812 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-2048 / 4096, -1024 / 4096⟩, ⟨1723 / 4096, 1885 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-2048 / 4096, -1024 / 4096⟩, ⟨1885 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨1723 / 4096, 1885 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨1885 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1024 / 4096⟩, ⟨1723 / 4096, 1885 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, -1024 / 4096⟩, ⟨1885 / 4096, 2048 / 4096⟩]⟩] : List Cell).map Cell.box

def visits5975to5983 : List Visit := [
  ⟨[], .trial 11 85 LeafCutoff.upper⟩,
  ⟨[], .trial 11 85 LeafCutoff.upper⟩,
  ⟨[.upper 1 (-982 / 4096), .lower 2 (1435 / 4096)], .splitTwists ![1024 / 4096, -1515 / 4096, 1741 / 4096]⟩,
  ⟨[], .trial 4 60 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![512 / 4096, -1782 / 4096, 1894 / 4096]⟩,
  ⟨[], .trial 4 12 LeafCutoff.upper⟩,
  ⟨[.lower 1 (-1820 / 4096), .upper 2 (1947 / 4096)], .trial 4 12 LeafCutoff.upper⟩,
  ⟨[], .trial 4 60 LeafCutoff.upper⟩,
  ⟨[], .trial 4 12 LeafCutoff.upper⟩]

def leaves5975to5983 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨1723 / 4096, 1885 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 0, 3]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨-1024 / 4096, 0 / 4096⟩, ⟨1885 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 1024 / 4096⟩, ⟨-2048 / 4096, -1515 / 4096⟩, ⟨1435 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨-2048 / 4096, -1782 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨-1820 / 4096, -1782 / 4096⟩, ⟨1894 / 4096, 1947 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨-1782 / 4096, -1515 / 4096⟩, ⟨1741 / 4096, 1894 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨0 / 4096, 512 / 4096⟩, ⟨-1782 / 4096, -1515 / 4096⟩, ⟨1894 / 4096, 2048 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5567to5612 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5567to5612 pending5566)
      pending5612 leaves5567to5612 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5613to5669 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5613to5669 pending5612)
      pending5669 leaves5613to5669 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5670to5707 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5670to5707 pending5669)
      pending5707 leaves5670to5707 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5708to5755 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5708to5755 pending5707)
      pending5755 leaves5708to5755 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5756to5796 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5756to5796 pending5755)
      pending5796 leaves5756to5796 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5797to5865 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5797to5865 pending5796)
      pending5865 leaves5797to5865 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5866to5922 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5866to5922 pending5865)
      pending5922 leaves5866to5922 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5923to5944 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5923to5944 pending5922)
      pending5944 leaves5923to5944 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5945to5962 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5945to5962 pending5944)
      pending5962 leaves5945to5962 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5963to5974 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5963to5974 pending5962)
      pending5974 leaves5963to5974 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate5975to5983 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits5975to5983 pending5974)
      pending5983 leaves5975to5983 = true := by
  decide +kernel

def visits : List Visit := visits5567to5612 ++
  visits5613to5669 ++
  visits5670to5707 ++
  visits5708to5755 ++
  visits5756to5796 ++
  visits5797to5865 ++
  visits5866to5922 ++
  visits5923to5944 ++
  visits5945to5962 ++
  visits5963to5974 ++
  visits5975to5983

def leaves : List Box := leaves5567to5612 ++
  leaves5613to5669 ++
  leaves5670to5707 ++
  leaves5708to5755 ++
  leaves5756to5796 ++
  leaves5797to5865 ++
  leaves5866to5922 ++
  leaves5923to5944 ++
  leaves5945to5962 ++
  leaves5963to5974 ++
  leaves5975to5983

set_option maxRecDepth 4096 in
/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending5566 pending5983 visits leaves := by
  have step5612 : Segment problem Order22Data.data
      pending5566 pending5612 visits5567to5612 leaves5567to5612 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5567to5612)
  have step5669 : Segment problem Order22Data.data
      pending5612 pending5669 visits5613to5669 leaves5613to5669 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5613to5669)
  have step5707 : Segment problem Order22Data.data
      pending5669 pending5707 visits5670to5707 leaves5670to5707 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5670to5707)
  have step5755 : Segment problem Order22Data.data
      pending5707 pending5755 visits5708to5755 leaves5708to5755 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5708to5755)
  have step5796 : Segment problem Order22Data.data
      pending5755 pending5796 visits5756to5796 leaves5756to5796 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5756to5796)
  have step5865 : Segment problem Order22Data.data
      pending5796 pending5865 visits5797to5865 leaves5797to5865 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5797to5865)
  have step5922 : Segment problem Order22Data.data
      pending5865 pending5922 visits5866to5922 leaves5866to5922 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5866to5922)
  have step5944 : Segment problem Order22Data.data
      pending5922 pending5944 visits5923to5944 leaves5923to5944 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5923to5944)
  have step5962 : Segment problem Order22Data.data
      pending5944 pending5962 visits5945to5962 leaves5945to5962 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5945to5962)
  have step5974 : Segment problem Order22Data.data
      pending5962 pending5974 visits5963to5974 leaves5963to5974 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5963to5974)
  have step5983 : Segment problem Order22Data.data
      pending5974 pending5983 visits5975to5983 leaves5975to5983 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate5975to5983)
  have joined : Segment problem Order22Data.data pending5566 pending5983 visits leaves := by
    intro tail more h
    unfold visits leaves
    exact Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append step5612 step5669)
        step5707)
        step5755)
        step5796)
        step5865)
        step5922)
        step5944)
        step5962)
        step5974)
        step5983 (tail := tail) (more := more) h
  intro tail more h
  exact joined (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits5567to5983

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits5567to5983.segment
