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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits3818to3958

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits3818to3823 : List Visit := [
  ⟨[], .trial 4 92 LeafCutoff.upper⟩,
  ⟨[], .trial 4 55 LeafCutoff.upper⟩,
  ⟨[], .trial 4 54 LeafCutoff.upper⟩,
  ⟨[], .trial 4 55 LeafCutoff.upper⟩,
  ⟨[], .trial 4 75 LeafCutoff.upper⟩,
  ⟨[], .trial 4 63 LeafCutoff.upper⟩]

def pending3823 : List Cell :=
  pending3817.drop 6

def leaves3818to3823 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 1536 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1515 / 4096, 1781 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1435 / 4096, 1588 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1536 / 4096, 2048 / 4096⟩, ⟨1781 / 4096, 2048 / 4096⟩, ⟨1588 / 4096, 1741 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 2]⟩, ![⟨1024 / 4096, 2048 / 4096⟩, ⟨1515 / 4096, 2048 / 4096⟩, ⟨1741 / 4096, 2048 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3824to3839 : List Visit := [
  ⟨[.lower 1 (698 / 4096), .lower 2 (1603 / 4096), .upper 1 (1271 / 4096)], .trial 8 85 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (729 / 4096), .lower 1 (729 / 4096), .lower 2 (1282 / 4096)], .splitTwists ![1388 / 4096, 1388 / 4096, 1665 / 4096]⟩,
  ⟨[], .splitTwists ![1058 / 4096, 1058 / 4096, 1473 / 4096]⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 85 LeafCutoff.upper⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (991 / 4096)], .trial 2 27 LeafCutoff.upper⟩,
  ⟨[.lower 0 (866 / 4096), .lower 2 (1527 / 4096)], .trial 2 27 LeafCutoff.upper⟩,
  ⟨[.lower 0 (872 / 4096), .lower 1 (1152 / 4096)], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1055 / 4096)], .trial 2 113 LeafCutoff.upper⟩]

def pending3839 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1388 / 4096⟩, ⟨729 / 4096, 1388 / 4096⟩, ⟨1665 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 2048 / 4096⟩, ⟨1282 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 2048 / 4096⟩, ⟨1665 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 2048 / 4096⟩, ⟨729 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 2048 / 4096⟩, ⟨729 / 4096, 1388 / 4096⟩, ⟨1665 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 2048 / 4096⟩, ⟨1388 / 4096, 2048 / 4096⟩, ⟨1282 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1388 / 4096, 2048 / 4096⟩, ⟨1388 / 4096, 2048 / 4096⟩, ⟨1665 / 4096, 2048 / 4096⟩]⟩] ++ pending3823.drop 4

def leaves3824to3839 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 3]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨698 / 4096, 1271 / 4096⟩, ⟨1603 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨991 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨866 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1527 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨872 / 4096, 1058 / 4096⟩, ⟨1152 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1055 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3840to3854 : List Visit := [
  ⟨[.lower 0 (944 / 4096)], .trial 2 4 LeafCutoff.upper⟩,
  ⟨[], .trial 2 85 LeafCutoff.upper⟩,
  ⟨[], .trial 2 85 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1437 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 1 (1152 / 4096), .lower 2 (1361 / 4096)], .trial 2 68 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1458 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1223 / 4096, 1223 / 4096, 1377 / 4096]⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 126 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending3854 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩] ++ pending3839.drop 4

def leaves3840to3854 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨944 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1437 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1152 / 4096, 1388 / 4096⟩, ⟨1361 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1458 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3855to3866 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1387 / 4096)], .splitTwists ![1223 / 4096, 1223 / 4096, 1430 / 4096]⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 84 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending3866 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩] ++ pending3854.drop 5

def leaves3855to3866 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1282 / 4096, 1377 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1377 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1387 / 4096, 1430 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3867to3880 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1527 / 4096)], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[.lower 1 (1152 / 4096)], .trial 2 71 LeafCutoff.upper⟩,
  ⟨[], .trial 2 36 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitTwists ![1223 / 4096, 1223 / 4096, 1569 / 4096]⟩,
  ⟨[], .trial 2 106 LeafCutoff.upper⟩,
  ⟨[], .trial 2 106 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1153 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1104 / 4096)], .distortion 2 LeafCutoff.upper⟩]

def pending3880 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 6, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩] ++ pending3866.drop 2

def leaves3867to3880 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1430 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1527 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1152 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 8]⟩, ![⟨1153 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1104 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3881to3894 : List Visit := [
  ⟨[.lower 0 (1106 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 36 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1176 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1129 / 4096)], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (1153 / 4096)], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1104 / 4096)], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1106 / 4096)], .trial 2 36 LeafCutoff.upper⟩,
  ⟨[], .trial 2 36 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1176 / 4096)], .trial 2 113 LeafCutoff.upper⟩]

def pending3894 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] ++ pending3880.drop 7

def leaves3881to3894 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 8]⟩, ![⟨1106 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 8]⟩, ![⟨1176 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 9]⟩, ![⟨1129 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 8]⟩, ![⟨1153 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 6, 9]⟩, ![⟨1104 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 8]⟩, ![⟨1106 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![6, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 8]⟩, ![⟨1176 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3895to3906 : List Visit := [
  ⟨[.lower 0 (1129 / 4096)], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .trial 2 106 LeafCutoff.upper⟩,
  ⟨[], .trial 2 88 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1223 / 4096, 1223 / 4096, 1569 / 4096]⟩,
  ⟨[], .trial 2 71 LeafCutoff.upper⟩,
  ⟨[], .trial 2 71 LeafCutoff.upper⟩,
  ⟨[], .trial 2 36 LeafCutoff.upper⟩,
  ⟨[], .trial 2 36 LeafCutoff.upper⟩,
  ⟨[], .trial 2 71 LeafCutoff.upper⟩,
  ⟨[], .trial 2 71 LeafCutoff.upper⟩]

def pending3906 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] ++ pending3894.drop 6

def leaves3895to3906 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![7, 7, 9]⟩, ![⟨1129 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1223 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3907to3920 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 51 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1058 / 4096, 1058 / 4096, 1856 / 4096]⟩,
  ⟨[], .trial 2 85 LeafCutoff.upper⟩,
  ⟨[], .trial 2 85 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (991 / 4096)], .trial 2 27 LeafCutoff.upper⟩,
  ⟨[.lower 0 (866 / 4096)], .trial 2 27 LeafCutoff.upper⟩,
  ⟨[.lower 0 (872 / 4096), .lower 1 (1152 / 4096)], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1313 / 4096)], .trial 2 48 LeafCutoff.upper⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (1055 / 4096)], .trial 2 113 LeafCutoff.upper⟩,
  ⟨[.lower 0 (944 / 4096)], .trial 2 4 LeafCutoff.upper⟩]

def pending3920 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩] ++ pending3906.drop 3

def leaves3907to3920 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1473 / 4096, 1569 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1223 / 4096, 1388 / 4096⟩, ⟨1569 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨991 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 5]⟩, ![⟨866 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨872 / 4096, 1058 / 4096⟩, ⟨1152 / 4096, 1388 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1313 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1055 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨944 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3921to3930 : List Visit := [
  ⟨[], .trial 2 49 LeafCutoff.upper⟩,
  ⟨[], .trial 2 85 LeafCutoff.upper⟩,
  ⟨[], .trial 2 85 LeafCutoff.upper⟩,
  ⟨[], .trial 2 37 LeafCutoff.upper⟩,
  ⟨[], .trial 2 63 LeafCutoff.upper⟩,
  ⟨[], .splitTwists ![1058 / 4096, 1718 / 4096, 1473 / 4096]⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 14 LeafCutoff.upper⟩]

def pending3930 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩] ++ pending3920.drop 6

def leaves3921to3930 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨729 / 4096, 1058 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1665 / 4096, 1856 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1058 / 4096, 1388 / 4096⟩, ⟨1856 / 4096, 2048 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 2]⟩, ![⟨729 / 4096, 1058 / 4096⟩, ⟨1718 / 4096, 2048 / 4096⟩, ⟨1473 / 4096, 1665 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3931to3942 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1437 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.lower 2 (1361 / 4096)], .splitTwists ![1223 / 4096, 1553 / 4096, 1417 / 4096]⟩,
  ⟨[], .trial 2 9 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1437 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[], .trial 2 68 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1448 / 4096), .upper 1 (1445 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[.lower 0 (1078 / 4096)], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1448 / 4096)], .trial 2 58 LeafCutoff.upper⟩]

def pending3942 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1361 / 4096, 1417 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1361 / 4096, 1417 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1361 / 4096, 1417 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1223 / 4096, 1388 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 2, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 2, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![3, 3, 5]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1282 / 4096, 1473 / 4096⟩]⟩] ++ pending3930.drop 1

def leaves3931to3942 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 200, ![2, 2, 4]⟩, ![⟨1058 / 4096, 1388 / 4096⟩, ⟨1388 / 4096, 1718 / 4096⟩, ⟨1437 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1361 / 4096, 1417 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1437 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1445 / 4096⟩, ⟨1448 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 8]⟩, ![⟨1078 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 6, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1553 / 4096⟩, ⟨1448 / 4096, 1473 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3943to3949 : List Visit := [
  ⟨[], .splitTwists ![1140 / 4096, 1470 / 4096, 1445 / 4096]⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .trial 2 26 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩]

def pending3949 : List Cell :=
  [
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩] ++ pending3942.drop 1

def leaves3943to3949 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1058 / 4096, 1140 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1470 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩] : List Cell).map Cell.box

def visits3950to3958 : List Visit := [
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[], .distortion 2 LeafCutoff.upper⟩,
  ⟨[.upper 1 (1539 / 4096)], .trial 2 9 LeafCutoff.upper⟩,
  ⟨[], .trial 2 42 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1437 / 4096)], .trial 2 58 LeafCutoff.upper⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.upper 1 (1644 / 4096)], .trial 2 42 LeafCutoff.upper⟩,
  ⟨[.lower 2 (1448 / 4096)], .excludeGeometry (.twoPath 1 2)⟩]

def leaves3950to3958 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1417 / 4096, 1445 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 8]⟩, ![⟨1140 / 4096, 1223 / 4096⟩, ⟨1470 / 4096, 1553 / 4096⟩, ⟨1445 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![5, 7, 9]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1388 / 4096, 1539 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 200, ![2, 3, 4]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1361 / 4096, 1417 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 6, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1718 / 4096⟩, ⟨1437 / 4096, 1473 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 400, ![4, 7, 8]⟩, ![⟨1058 / 4096, 1223 / 4096⟩, ⟨1553 / 4096, 1644 / 4096⟩, ⟨1417 / 4096, 1473 / 4096⟩]⟩] : List Cell).map Cell.box

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3818to3823 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3818to3823 pending3817)
      pending3823 leaves3818to3823 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3824to3839 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3824to3839 pending3823)
      pending3839 leaves3824to3839 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3840to3854 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3840to3854 pending3839)
      pending3854 leaves3840to3854 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3855to3866 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3855to3866 pending3854)
      pending3866 leaves3855to3866 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3867to3880 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3867to3880 pending3866)
      pending3880 leaves3867to3880 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3881to3894 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3881to3894 pending3880)
      pending3894 leaves3881to3894 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3895to3906 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3895to3906 pending3894)
      pending3906 leaves3895to3906 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3907to3920 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3907to3920 pending3906)
      pending3920 leaves3907to3920 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3921to3930 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3921to3930 pending3920)
      pending3930 leaves3921to3930 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3931to3942 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3931to3942 pending3930)
      pending3942 leaves3931to3942 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3943to3949 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3943to3949 pending3942)
      pending3949 leaves3943to3949 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate3950to3958 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits3950to3958 pending3949)
      pending3958 leaves3950to3958 = true := by
  decide +kernel

def visits : List Visit := visits3818to3823 ++ visits3824to3839 ++ visits3840to3854 ++ visits3855to3866 ++ visits3867to3880 ++ visits3881to3894 ++ visits3895to3906 ++ visits3907to3920 ++ visits3921to3930 ++ visits3931to3942 ++ visits3943to3949 ++ visits3950to3958

def leaves : List Box := leaves3818to3823 ++ leaves3824to3839 ++ leaves3840to3854 ++ leaves3855to3866 ++ leaves3867to3880 ++ leaves3881to3894 ++ leaves3895to3906 ++ leaves3907to3920 ++ leaves3921to3930 ++ leaves3931to3942 ++ leaves3943to3949 ++ leaves3950to3958

/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending3817 pending3958 visits leaves := by
  have step3823 : Segment problem Order22Data.data
      pending3817 pending3823 visits3818to3823 leaves3818to3823 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3818to3823)
  have step3839 : Segment problem Order22Data.data
      pending3823 pending3839 visits3824to3839 leaves3824to3839 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3824to3839)
  have step3854 : Segment problem Order22Data.data
      pending3839 pending3854 visits3840to3854 leaves3840to3854 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3840to3854)
  have step3866 : Segment problem Order22Data.data
      pending3854 pending3866 visits3855to3866 leaves3855to3866 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3855to3866)
  have step3880 : Segment problem Order22Data.data
      pending3866 pending3880 visits3867to3880 leaves3867to3880 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3867to3880)
  have step3894 : Segment problem Order22Data.data
      pending3880 pending3894 visits3881to3894 leaves3881to3894 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3881to3894)
  have step3906 : Segment problem Order22Data.data
      pending3894 pending3906 visits3895to3906 leaves3895to3906 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3895to3906)
  have step3920 : Segment problem Order22Data.data
      pending3906 pending3920 visits3907to3920 leaves3907to3920 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3907to3920)
  have step3930 : Segment problem Order22Data.data
      pending3920 pending3930 visits3921to3930 leaves3921to3930 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3921to3930)
  have step3942 : Segment problem Order22Data.data
      pending3930 pending3942 visits3931to3942 leaves3931to3942 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3931to3942)
  have step3949 : Segment problem Order22Data.data
      pending3942 pending3949 visits3943to3949 leaves3943to3949 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3943to3949)
  have step3958 : Segment problem Order22Data.data
      pending3949 pending3958 visits3950to3958 leaves3950to3958 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate3950to3958)
  intro tail more h
  exact Segment.append step3823 (Segment.append step3839 (Segment.append step3854 (Segment.append step3866 (Segment.append step3880 (Segment.append step3894 (Segment.append step3906 (Segment.append step3920 (Segment.append step3930 (Segment.append step3942 (Segment.append step3949 (step3958))))))))))) (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits3818to3958

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits3818to3958.segment
