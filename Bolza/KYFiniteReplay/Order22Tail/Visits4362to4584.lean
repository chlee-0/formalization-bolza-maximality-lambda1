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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits4362to4584

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits4362to4371 : List Visit := [
  ⟨[], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[.upper 0 (1624 / 4096), .upper 1 (1624 / 4096)], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[], .trial 2 55 LeafCutoff.upper⟩,
  ⟨[], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[], .trial 2 119 LeafCutoff.upper⟩,
  ⟨[], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[], .trial 2 75 LeafCutoff.upper⟩,
  ⟨[], .trial 2 64 LeafCutoff.upper⟩]

def pending4371 : List Cell :=
  pending4361.drop 10

def leaves4362to4371 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1553 / 4096, 1718 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1388 / 4096, 1624 / 4096⟩, ⟨1388 / 4096, 1624 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 1718 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1718 / 4096, 2048 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1718 / 4096, 2048 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1718 / 4096, 2048 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1718 / 4096, 2048 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 2048 / 4096⟩, ⟨1388 / 4096, 2048 / 4096⟩, ⟨1665 / 4096, 2048 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4372to4383 : List Visit := [
  ⟨[.lower 0 (261 / 4096), .lower 1 (261 / 4096), .lower 2 (1476 / 4096), .upper 0 (1664 / 4096), .upper 1 (1664 / 4096)], .splitTwists ![962 / 4096, 962 / 4096, 1762 / 4096]⟩,
  ⟨[], .trial 5 85 LeafCutoff.upper⟩,
  ⟨[], .trial 5 85 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![611 / 4096, 1313 / 4096, 1619 / 4096]⟩,
  ⟨[], .trial 5 27 LeafCutoff.upper⟩,
  ⟨[], .trial 5 27 LeafCutoff.upper⟩,
  ⟨[], .trial 5 27 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1493 / 4096)], .trial 5 27 LeafCutoff.upper⟩,
  ⟨[], .trial 5 48 LeafCutoff.upper⟩,
  ⟨[], .trial 5 48 LeafCutoff.upper⟩,
  ⟨[], .trial 5 9 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1493 / 4096)], .trial 5 14 LeafCutoff.upper⟩]

def pending4383 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 962 / 4096⟩, ⟨962 / 4096, 1664 / 4096⟩, ⟨1762 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1664 / 4096⟩, ⟨261 / 4096, 962 / 4096⟩, ⟨1476 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1664 / 4096⟩, ⟨261 / 4096, 962 / 4096⟩, ⟨1762 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1664 / 4096⟩, ⟨962 / 4096, 1664 / 4096⟩, ⟨1476 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1664 / 4096⟩, ⟨962 / 4096, 1664 / 4096⟩, ⟨1762 / 4096, 2048 / 4096⟩]⟩] ++ pending4371.drop 1

def leaves4372to4383 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 962 / 4096⟩, ⟨261 / 4096, 962 / 4096⟩, ⟨1476 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 962 / 4096⟩, ⟨261 / 4096, 962 / 4096⟩, ⟨1762 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 611 / 4096⟩, ⟨962 / 4096, 1313 / 4096⟩, ⟨1476 / 4096, 1619 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 611 / 4096⟩, ⟨962 / 4096, 1313 / 4096⟩, ⟨1619 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 611 / 4096⟩, ⟨1313 / 4096, 1664 / 4096⟩, ⟨1476 / 4096, 1619 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 611 / 4096⟩, ⟨1313 / 4096, 1493 / 4096⟩, ⟨1619 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨611 / 4096, 962 / 4096⟩, ⟨962 / 4096, 1313 / 4096⟩, ⟨1476 / 4096, 1619 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨611 / 4096, 962 / 4096⟩, ⟨962 / 4096, 1313 / 4096⟩, ⟨1619 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨611 / 4096, 962 / 4096⟩, ⟨1313 / 4096, 1664 / 4096⟩, ⟨1476 / 4096, 1619 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨611 / 4096, 962 / 4096⟩, ⟨1313 / 4096, 1493 / 4096⟩, ⟨1619 / 4096, 1762 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4384to4394 : List Visit := [
  ⟨[.upper 1 (1375 / 4096)], .splitTwists ![611 / 4096, 1168 / 4096, 1905 / 4096]⟩,
  ⟨[], .trial 5 27 LeafCutoff.upper⟩,
  ⟨[], .trial 5 27 LeafCutoff.upper⟩,
  ⟨[], .trial 5 27 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1294 / 4096)], .trial 5 27 LeafCutoff.upper⟩,
  ⟨[], .trial 5 48 LeafCutoff.upper⟩,
  ⟨[], .trial 5 63 LeafCutoff.upper⟩,
  ⟨[], .trial 5 48 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1294 / 4096)], .trial 5 63 LeafCutoff.upper⟩,
  ⟨[], .trial 5 85 LeafCutoff.upper⟩,
  ⟨[.upper 0 (1375 / 4096)], .trial 5 85 LeafCutoff.upper⟩]

def pending4394 : List Cell :=
  pending4383.drop 3

def leaves4384to4394 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 611 / 4096⟩, ⟨962 / 4096, 1168 / 4096⟩, ⟨1762 / 4096, 1905 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 611 / 4096⟩, ⟨962 / 4096, 1168 / 4096⟩, ⟨1905 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 611 / 4096⟩, ⟨1168 / 4096, 1375 / 4096⟩, ⟨1762 / 4096, 1905 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨261 / 4096, 611 / 4096⟩, ⟨1168 / 4096, 1294 / 4096⟩, ⟨1905 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨611 / 4096, 962 / 4096⟩, ⟨962 / 4096, 1168 / 4096⟩, ⟨1762 / 4096, 1905 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨611 / 4096, 962 / 4096⟩, ⟨962 / 4096, 1168 / 4096⟩, ⟨1905 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨611 / 4096, 962 / 4096⟩, ⟨1168 / 4096, 1375 / 4096⟩, ⟨1762 / 4096, 1905 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨611 / 4096, 962 / 4096⟩, ⟨1168 / 4096, 1294 / 4096⟩, ⟨1905 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1664 / 4096⟩, ⟨261 / 4096, 962 / 4096⟩, ⟨1476 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1375 / 4096⟩, ⟨261 / 4096, 962 / 4096⟩, ⟨1762 / 4096, 2048 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4395to4419 : List Visit := [
  ⟨[], .splitTwists ![1313 / 4096, 1313 / 4096, 1619 / 4096]⟩,
  ⟨[], .trial 5 36 LeafCutoff.upper⟩,
  ⟨[], .trial 5 36 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1604 / 4096), .upper 1 (1379 / 4096)], .trial 5 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 2 (1541 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1612 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (1322 / 4096), .upper 2 (1486 / 4096)], .trial 5 58 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1553 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1493 / 4096)], .trial 5 37 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1604 / 4096), .upper 0 (1379 / 4096)], .trial 5 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 2 (1541 / 4096), .upper 0 (1578 / 4096), .upper 1 (1172 / 4096)], .trial 5 85 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1612 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (1322 / 4096), .upper 2 (1486 / 4096)], .trial 5 58 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1553 / 4096), .upper 1 (1046 / 4096)], .excludeGeometry (.twoPath 2 0)⟩,
  ⟨[.upper 0 (1493 / 4096)], .trial 5 37 LeafCutoff.upper⟩,
  ⟨[], .trial 5 54 LeafCutoff.upper⟩,
  ⟨[.upper 0 (1493 / 4096), .upper 1 (1493 / 4096)], .trial 5 63 LeafCutoff.upper⟩]

def pending4419 : List Cell :=
  pending4394.drop 1

def leaves4395to4419 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1313 / 4096⟩, ⟨962 / 4096, 1313 / 4096⟩, ⟨1476 / 4096, 1619 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1313 / 4096⟩, ⟨962 / 4096, 1313 / 4096⟩, ⟨1619 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 6]⟩, ![⟨962 / 4096, 1313 / 4096⟩, ⟨1313 / 4096, 1379 / 4096⟩, ⟨1604 / 4096, 1619 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 6]⟩, ![⟨962 / 4096, 1313 / 4096⟩, ⟨1313 / 4096, 1322 / 4096⟩, ⟨1476 / 4096, 1486 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1313 / 4096⟩, ⟨1313 / 4096, 1493 / 4096⟩, ⟨1619 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 6]⟩, ![⟨1313 / 4096, 1379 / 4096⟩, ⟨962 / 4096, 1313 / 4096⟩, ⟨1604 / 4096, 1619 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 6]⟩, ![⟨1313 / 4096, 1578 / 4096⟩, ⟨962 / 4096, 1172 / 4096⟩, ⟨1541 / 4096, 1619 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 6]⟩, ![⟨1313 / 4096, 1322 / 4096⟩, ⟨962 / 4096, 1313 / 4096⟩, ⟨1476 / 4096, 1486 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨1313 / 4096, 1493 / 4096⟩, ⟨962 / 4096, 1313 / 4096⟩, ⟨1619 / 4096, 1762 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨1313 / 4096, 1664 / 4096⟩, ⟨1313 / 4096, 1664 / 4096⟩, ⟨1476 / 4096, 1619 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨1313 / 4096, 1493 / 4096⟩, ⟨1313 / 4096, 1493 / 4096⟩, ⟨1619 / 4096, 1762 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4420to4474 : List Visit := [
  ⟨[.upper 0 (1375 / 4096), .upper 1 (1375 / 4096)], .trial 5 50 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (1430 / 4096), .lower 2 (1430 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1350 / 4096), .lower 2 (1521 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1448 / 4096), .lower 2 (1448 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (611 / 4096), .lower 1 (1433 / 4096), .lower 2 (1433 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (506 / 4096), .lower 1 (1394 / 4096), .lower 2 (1480 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (375 / 4096), .lower 1 (1443 / 4096), .lower 2 (1443 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (829 / 4096), .lower 1 (1434 / 4096), .lower 2 (1434 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (793 / 4096), .lower 1 (1415 / 4096), .lower 2 (1458 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (757 / 4096), .lower 1 (1440 / 4096), .lower 2 (1440 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (916 / 4096), .lower 1 (1435 / 4096), .lower 2 (1435 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (900 / 4096), .lower 1 (1425 / 4096), .lower 2 (1447 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (884 / 4096), .lower 1 (1437 / 4096), .lower 2 (1437 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (941 / 4096), .lower 1 (1426 / 4096), .lower 2 (1426 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (926 / 4096), .lower 1 (1416 / 4096), .lower 2 (1438 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (910 / 4096), .lower 1 (1429 / 4096), .lower 2 (1429 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (851 / 4096), .lower 1 (1397 / 4096), .lower 2 (1441 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (817 / 4096), .lower 1 (1422 / 4096), .lower 2 (1422 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (676 / 4096), .lower 1 (1357 / 4096), .lower 2 (1446 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (586 / 4096), .lower 1 (1408 / 4096), .lower 2 (1408 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1274 / 4096), .lower 2 (1455 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1380 / 4096), .lower 2 (1380 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1085 / 4096), .lower 2 (1470 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1321 / 4096), .lower 2 (1321 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (299 / 4096), .lower 1 (1103 / 4096), .lower 2 (1103 / 4096)], .splitTwists ![1173 / 4096, 1575 / 4096, 1575 / 4096]⟩,
  ⟨[], .splitTwists ![736 / 4096, 1339 / 4096, 1339 / 4096]⟩,
  ⟨[], .trial 1 117 LeafCutoff.upper⟩,
  ⟨[], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[], .trial 1 145 LeafCutoff.upper⟩,
  ⟨[], .trial 1 84 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (1280 / 4096)], .trial 1 85 LeafCutoff.upper⟩,
  ⟨[.lower 1 (1192 / 4096), .lower 2 (1386 / 4096), .upper 1 (1302 / 4096), .upper 2 (1512 / 4096)], .trial 1 85 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1308 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (947 / 4096), .lower 1 (1196 / 4096)], .splitLengths⟩,
  ⟨[.lower 0 (1055 / 4096), .lower 1 (1281 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1002 / 4096), .lower 1 (1239 / 4096)], .trial 1 36 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩]

def pending4474 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![6, 9, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1196 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 8]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1196 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1196 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 8]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1196 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1196 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1575 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 1173 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1575 / 4096⟩, ⟨1103 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1575 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 2048 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩, ⟨1103 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨1173 / 4096, 2048 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩, ⟨1575 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 3, 2]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 3, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩, ⟨0 / 4096, 2048 / 4096⟩]⟩] ++ pending4419.drop 3

def leaves4420to4474 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 3]⟩, ![⟨962 / 4096, 1375 / 4096⟩, ⟨962 / 4096, 1375 / 4096⟩, ⟨1762 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨299 / 4096, 736 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 2, 2]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩, ⟨1103 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1280 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1192 / 4096, 1302 / 4096⟩, ⟨1386 / 4096, 1512 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 8]⟩, ![⟨1055 / 4096, 1173 / 4096⟩, ⟨1281 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 9]⟩, ![⟨1002 / 4096, 1173 / 4096⟩, ⟨1239 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4475to4492 : List Visit := [
  ⟨[.lower 1 (1297 / 4096), .upper 2 (1441 / 4096)], .trial 1 97 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1130 / 4096), .lower 1 (1240 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1082 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1031 / 4096), .lower 1 (1257 / 4096), .upper 2 (1546 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 0 (824 / 4096)], .splitTwists ![998 / 4096, 1221 / 4096, 1457 / 4096]⟩,
  ⟨[], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1330 / 4096)], .splitLengths⟩,
  ⟨[.lower 0 (946 / 4096), .upper 1 (1282 / 4096), .upper 2 (1530 / 4096)], .trial 1 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (886 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (888 / 4096), .lower 1 (1255 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (824 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[.lower 0 (977 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (978 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (922 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending4492 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩] ++ pending4474.drop 6

def leaves4475to4492 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![6, 9, 9]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1297 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1441 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 8]⟩, ![⟨1130 / 4096, 1173 / 4096⟩, ⟨1240 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 9]⟩, ![⟨1082 / 4096, 1173 / 4096⟩, ⟨1196 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 9]⟩, ![⟨1031 / 4096, 1173 / 4096⟩, ⟨1257 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1546 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 998 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 10]⟩, ![⟨946 / 4096, 998 / 4096⟩, ⟨1221 / 4096, 1282 / 4096⟩, ⟨1457 / 4096, 1530 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4493to4501 : List Visit := [
  ⟨[], .trial 1 84 LeafCutoff.upper⟩,
  ⟨[], .trial 1 71 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1387 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1433 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1255 / 4096), .lower 2 (1349 / 4096), .upper 1 (1271 / 4096), .upper 2 (1366 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1397 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1031 / 4096), .lower 2 (1350 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1398 / 4096), .upper 1 (1270 / 4096), .upper 2 (1452 / 4096)], .distortion 1 LeafCutoff.upper⟩]

def pending4501 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 10]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 11]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩] ++ pending4492.drop 3

def leaves4493to4501 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1103 / 4096, 1221 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 10]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1387 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 9, 10]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1255 / 4096, 1271 / 4096⟩, ⟨1349 / 4096, 1366 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1031 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1339 / 4096⟩, ⟨1350 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 11]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1270 / 4096⟩, ⟨1398 / 4096, 1452 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4502to4513 : List Visit := [
  ⟨[.upper 1 (1325 / 4096), .upper 2 (1453 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1362 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1330 / 4096)], .splitLengths⟩,
  ⟨[.upper 1 (1282 / 4096), .upper 2 (1530 / 4096)], .trial 1 106 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (1255 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (1031 / 4096)], .splitTwists ![1102 / 4096, 1275 / 4096, 1516 / 4096]⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1279 / 4096), .upper 2 (1520 / 4096)], .distortion 1 LeafCutoff.upper⟩]

def pending4513 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1102 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1275 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1102 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1275 / 4096⟩, ⟨1516 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1102 / 4096, 1173 / 4096⟩, ⟨1275 / 4096, 1330 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1102 / 4096, 1173 / 4096⟩, ⟨1275 / 4096, 1330 / 4096⟩, ⟨1516 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 11]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1330 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 10]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1330 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 11]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1330 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩] ++ pending4501.drop 3

def leaves4502to4513 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![7, 9, 10]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1325 / 4096⟩, ⟨1339 / 4096, 1453 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 8, 10]⟩, ![⟨998 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1282 / 4096⟩, ⟨1457 / 4096, 1530 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1031 / 4096, 1102 / 4096⟩, ⟨1221 / 4096, 1275 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1031 / 4096, 1102 / 4096⟩, ⟨1221 / 4096, 1275 / 4096⟩, ⟨1516 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1031 / 4096, 1102 / 4096⟩, ⟨1275 / 4096, 1330 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1031 / 4096, 1102 / 4096⟩, ⟨1275 / 4096, 1279 / 4096⟩, ⟨1516 / 4096, 1520 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4514to4531 : List Visit := [
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1279 / 4096), .upper 2 (1520 / 4096)], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1230 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1280 / 4096)], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (1308 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (947 / 4096), .lower 2 (1196 / 4096)], .trial 1 8 LeafCutoff.upper⟩,
  ⟨[.lower 0 (824 / 4096), .lower 2 (1312 / 4096), .upper 1 (1483 / 4096)], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (1230 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def pending4531 : List Cell :=
  pending4513.drop 10

def leaves4514to4531 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1102 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1275 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1102 / 4096, 1173 / 4096⟩, ⟨1221 / 4096, 1275 / 4096⟩, ⟨1516 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1102 / 4096, 1173 / 4096⟩, ⟨1275 / 4096, 1330 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 8, 10]⟩, ![⟨1102 / 4096, 1173 / 4096⟩, ⟨1275 / 4096, 1279 / 4096⟩, ⟨1516 / 4096, 1520 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1280 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨947 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1196 / 4096, 1339 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨824 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1483 / 4096⟩, ⟨1312 / 4096, 1339 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4532to4562 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .splitTwists ![954 / 4096, 1457 / 4096, 1457 / 4096]⟩,
  ⟨[], .trial 1 9 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (873 / 4096), .lower 1 (1360 / 4096), .upper 1 (1434 / 4096), .upper 2 (1539 / 4096)], .trial 1 135 LeafCutoff.upper⟩,
  ⟨[.lower 0 (806 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1372 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[.lower 0 (912 / 4096), .upper 1 (1354 / 4096), .upper 2 (1473 / 4096)], .trial 1 113 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (849 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .trial 1 9 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1491 / 4096), .upper 2 (1491 / 4096)], .splitLengths⟩,
  ⟨[.lower 0 (873 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (806 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeGeometry (.separating 0)⟩,
  ⟨[.lower 0 (912 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (849 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (1360 / 4096), .lower 2 (1360 / 4096)], .trial 1 82 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1410 / 4096), .upper 1 (1349 / 4096), .upper 2 (1421 / 4096)], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1372 / 4096), .lower 2 (1372 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (971 / 4096)], .trial 1 33 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1374 / 4096), .upper 1 (1437 / 4096)], .trial 1 68 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (1347 / 4096), .upper 2 (1347 / 4096)], .trial 1 58 LeafCutoff.upper⟩]

def pending4562 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 5, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 5, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 4, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 4]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 5, 5]⟩, ![⟨736 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1575 / 4096⟩]⟩] ++ pending4531.drop 1

def leaves4532to4562 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨736 / 4096, 954 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 8, 8]⟩, ![⟨873 / 4096, 954 / 4096⟩, ⟨1360 / 4096, 1434 / 4096⟩, ⟨1457 / 4096, 1539 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 9]⟩, ![⟨912 / 4096, 954 / 4096⟩, ⟨1339 / 4096, 1354 / 4096⟩, ⟨1457 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 4, 4]⟩, ![⟨736 / 4096, 954 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 8, 8]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1360 / 4096, 1457 / 4096⟩, ⟨1360 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 8, 9]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1349 / 4096⟩, ⟨1410 / 4096, 1421 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨971 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 9]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1437 / 4096⟩, ⟨1374 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 9, 9]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1347 / 4096⟩, ⟨1339 / 4096, 1347 / 4096⟩]⟩] : List Cell).map Cell.box

def visits4563to4584 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (1360 / 4096), .upper 1 (1434 / 4096), .upper 2 (1539 / 4096)], .trial 1 85 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (1372 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (971 / 4096)], .trial 1 36 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1354 / 4096), .upper 2 (1473 / 4096)], .trial 1 85 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1360 / 4096), .upper 1 (1539 / 4096), .upper 2 (1434 / 4096)], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1410 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (1372 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (971 / 4096)], .splitTwists ![1072 / 4096, 1516 / 4096, 1398 / 4096]⟩,
  ⟨[], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[], .trial 1 58 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1557 / 4096), .upper 2 (1434 / 4096)], .trial 1 26 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .distortion 1 LeafCutoff.upper⟩,
  ⟨[], .trial 1 58 LeafCutoff.upper⟩]

def leaves4563to4584 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![4, 8, 8]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1360 / 4096, 1434 / 4096⟩, ⟨1457 / 4096, 1539 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨971 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1457 / 4096⟩, ⟨1457 / 4096, 1575 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 9]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1339 / 4096, 1354 / 4096⟩, ⟨1457 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 8, 8]⟩, ![⟨954 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1539 / 4096⟩, ⟨1360 / 4096, 1434 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨971 / 4096, 1072 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩, ⟨1339 / 4096, 1398 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨971 / 4096, 1072 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩, ⟨1398 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨971 / 4096, 1072 / 4096⟩, ⟨1516 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1398 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨971 / 4096, 1072 / 4096⟩, ⟨1516 / 4096, 1557 / 4096⟩, ⟨1398 / 4096, 1434 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨1072 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩, ⟨1339 / 4096, 1398 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨1072 / 4096, 1173 / 4096⟩, ⟨1457 / 4096, 1516 / 4096⟩, ⟨1398 / 4096, 1457 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 8, 8]⟩, ![⟨1072 / 4096, 1173 / 4096⟩, ⟨1516 / 4096, 1575 / 4096⟩, ⟨1339 / 4096, 1398 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4362to4371 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4362to4371 pending4361)
      pending4371 leaves4362to4371 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4372to4383 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4372to4383 pending4371)
      pending4383 leaves4372to4383 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4384to4394 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4384to4394 pending4383)
      pending4394 leaves4384to4394 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4395to4419 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4395to4419 pending4394)
      pending4419 leaves4395to4419 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4420to4474 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4420to4474 pending4419)
      pending4474 leaves4420to4474 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4475to4492 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4475to4492 pending4474)
      pending4492 leaves4475to4492 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4493to4501 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4493to4501 pending4492)
      pending4501 leaves4493to4501 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4502to4513 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4502to4513 pending4501)
      pending4513 leaves4502to4513 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4514to4531 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4514to4531 pending4513)
      pending4531 leaves4514to4531 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4532to4562 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4532to4562 pending4531)
      pending4562 leaves4532to4562 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate4563to4584 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits4563to4584 pending4562)
      pending4584 leaves4563to4584 = true := by
  decide +kernel

def visits : List Visit := visits4362to4371 ++ visits4372to4383 ++ visits4384to4394 ++ visits4395to4419 ++ visits4420to4474 ++ visits4475to4492 ++ visits4493to4501 ++ visits4502to4513 ++ visits4514to4531 ++ visits4532to4562 ++ visits4563to4584

def leaves : List Box := leaves4362to4371 ++ leaves4372to4383 ++ leaves4384to4394 ++ leaves4395to4419 ++ leaves4420to4474 ++ leaves4475to4492 ++ leaves4493to4501 ++ leaves4502to4513 ++ leaves4514to4531 ++ leaves4532to4562 ++ leaves4563to4584

/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending4361 pending4584 visits leaves := by
  have step4371 : Segment problem Order22Data.data
      pending4361 pending4371 visits4362to4371 leaves4362to4371 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4362to4371)
  have step4383 : Segment problem Order22Data.data
      pending4371 pending4383 visits4372to4383 leaves4372to4383 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4372to4383)
  have step4394 : Segment problem Order22Data.data
      pending4383 pending4394 visits4384to4394 leaves4384to4394 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4384to4394)
  have step4419 : Segment problem Order22Data.data
      pending4394 pending4419 visits4395to4419 leaves4395to4419 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4395to4419)
  have step4474 : Segment problem Order22Data.data
      pending4419 pending4474 visits4420to4474 leaves4420to4474 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4420to4474)
  have step4492 : Segment problem Order22Data.data
      pending4474 pending4492 visits4475to4492 leaves4475to4492 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4475to4492)
  have step4501 : Segment problem Order22Data.data
      pending4492 pending4501 visits4493to4501 leaves4493to4501 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4493to4501)
  have step4513 : Segment problem Order22Data.data
      pending4501 pending4513 visits4502to4513 leaves4502to4513 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4502to4513)
  have step4531 : Segment problem Order22Data.data
      pending4513 pending4531 visits4514to4531 leaves4514to4531 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4514to4531)
  have step4562 : Segment problem Order22Data.data
      pending4531 pending4562 visits4532to4562 leaves4532to4562 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4532to4562)
  have step4584 : Segment problem Order22Data.data
      pending4562 pending4584 visits4563to4584 leaves4563to4584 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate4563to4584)
  intro tail more h
  exact Segment.append step4371 (Segment.append step4383 (Segment.append step4394 (Segment.append step4419 (Segment.append step4474 (Segment.append step4492 (Segment.append step4501 (Segment.append step4513 (Segment.append step4531 (Segment.append step4562 (step4584)))))))))) (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits4362to4584

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits4362to4584.segment
