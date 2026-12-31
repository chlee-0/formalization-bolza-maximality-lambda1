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

namespace Bolza.KYFiniteReplay.Order22Tail.Visits6610to6936

open Basic (Cell Problem)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (Admissible)
open Replay (Visit)
open ReplaySegment (Segment)
open Order22OpeningCheck (compareResult compareResult_sound)
open Boundaries

def visits6610to6655 : List Visit := [
  ⟨[.upper 1 (-58 / 4096), .upper 2 (-1727 / 4096), .upper 0 (1508 / 4096), .lower 1 (-793 / 4096)], .trial 12 85 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (-420 / 4096), .upper 2 (-1959 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-227 / 4096), .upper 2 (-1976 / 4096), .lower 1 (-241 / 4096), .lower 2 (-2013 / 4096), .upper 0 (652 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-607 / 4096), .upper 2 (-1936 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-495 / 4096), .upper 2 (-1954 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (-436 / 4096), .upper 2 (-1960 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-357 / 4096), .upper 2 (-1968 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-535 / 4096), .upper 2 (-1948 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-474 / 4096), .upper 2 (-1957 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-375 / 4096), .upper 2 (-1949 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-281 / 4096), .upper 2 (-1957 / 4096), .lower 1 (-304 / 4096), .lower 2 (-2020 / 4096), .upper 0 (551 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-487 / 4096), .upper 2 (-1937 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-420 / 4096), .upper 2 (-1946 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1955 / 4096), .lower 1 (-274 / 4096), .upper 0 (571 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-521 / 4096), .upper 2 (-1915 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-387 / 4096), .upper 2 (-1932 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1949 / 4096), .lower 1 (-216 / 4096), .upper 0 (618 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-579 / 4096), .upper 2 (-1868 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-308 / 4096), .upper 2 (-1904 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1915 / 4096), .lower 1 (-380 / 4096), .upper 0 (581 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1933 / 4096), .lower 1 (-308 / 4096), .upper 0 (500 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-418 / 4096), .upper 2 (-1892 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-231 / 4096), .upper 2 (-1911 / 4096), .lower 1 (-259 / 4096), .lower 2 (-1982 / 4096), .upper 0 (541 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1893 / 4096), .lower 1 (-416 / 4096), .upper 0 (514 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1911 / 4096), .lower 1 (-344 / 4096), .upper 0 (437 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-278 / 4096), .upper 2 (-1870 / 4096), .lower 1 (-364 / 4096), .upper 0 (555 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1889 / 4096), .lower 1 (-293 / 4096), .upper 0 (475 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1906 / 4096), .lower 1 (-283 / 4096), .upper 0 (472 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-382 / 4096), .upper 2 (-1822 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1861 / 4096), .lower 1 (-194 / 4096), .upper 0 (554 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1619 / 4096), .upper 0 (1009 / 4096), .lower 1 (-1009 / 4096)], .trial 9 143 LeafCutoff.upper⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1823 / 4096), .lower 1 (-505 / 4096), .upper 0 (505 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1862 / 4096), .lower 1 (-355 / 4096), .upper 0 (355 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1775 / 4096), .lower 1 (-402 / 4096), .upper 0 (589 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1817 / 4096), .lower 1 (-261 / 4096), .upper 0 (432 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1726 / 4096), .lower 1 (-480 / 4096), .upper 0 (480 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1770 / 4096), .lower 1 (-334 / 4096), .upper 0 (334 / 4096)], .excludeGeometry .threePath⟩]

def pending6655 : List Cell :=
  pending6609.drop 6

def leaves6610to6655 : List Box :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![0, 1, 4]⟩, ![⟨0 / 4096, 1508 / 4096⟩, ⟨-793 / 4096, -58 / 4096⟩, ⟨-2048 / 4096, -1727 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![1, 1, 4]⟩, ![⟨0 / 4096, 1009 / 4096⟩, ⟨-1009 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, -1619 / 4096⟩]⟩] : List Cell).map Cell.box

def visits6656to6715 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[], .excludeGeometry (.separating 2)⟩,
  ⟨[.upper 2 (-2020 / 4096), .lower 1 (-186 / 4096), .upper 0 (378 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-2044 / 4096), .lower 1 (-60 / 4096), .upper 0 (238 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1980 / 4096), .lower 1 (-253 / 4096), .upper 0 (253 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-2006 / 4096), .lower 1 (-123 / 4096), .upper 0 (123 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-2029 / 4096), .lower 1 (-121 / 4096), .upper 0 (121 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1896 / 4096), .lower 1 (-170 / 4096), .upper 0 (557 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1953 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1809 / 4096), .lower 1 (-312 / 4096), .upper 0 (312 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1874 / 4096), .lower 1 (-56 / 4096), .lower 2 (-2004 / 4096), .lower 2 (-2004 / 4096), .upper 0 (56 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (-852 / 4096), .upper 2 (-1613 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-518 / 4096), .upper 2 (-1722 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-1151 / 4096), .upper 2 (-1488 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-947 / 4096), .upper 2 (-1613 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (-872 / 4096), .upper 2 (-1617 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-733 / 4096), .upper 2 (-1675 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-1035 / 4096), .upper 2 (-1558 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-925 / 4096), .upper 2 (-1619 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (120 / 4096), .upper 1 (-752 / 4096), .upper 2 (-1560 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-588 / 4096), .upper 2 (-1622 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-940 / 4096), .upper 2 (-1499 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-819 / 4096), .upper 2 (-1565 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1622 / 4096), .lower 1 (-425 / 4096), .upper 0 (815 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-983 / 4096), .upper 2 (-1367 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-742 / 4096), .upper 2 (-1509 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1805 / 4096), .lower 1 (-24 / 4096), .lower 2 (-1854 / 4096), .upper 0 (748 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1871 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-682 / 4096), .upper 2 (-1709 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-170 / 4096), .upper 2 (-1784 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1717 / 4096), .lower 1 (-153 / 4096), .upper 0 (472 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1790 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-360 / 4096), .upper 2 (-1617 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1701 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (608 / 4096), .upper 1 (-608 / 4096), .upper 2 (-1501 / 4096), .lower 1 (-819 / 4096), .lower 2 (-1882 / 4096), .lower 2 (-1882 / 4096), .upper 0 (819 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (390 / 4096), .upper 1 (-390 / 4096), .upper 2 (-1566 / 4096), .lower 1 (-636 / 4096), .upper 0 (636 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (414 / 4096), .upper 1 (-833 / 4096), .upper 2 (-1438 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-695 / 4096), .upper 2 (-1508 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (708 / 4096), .upper 1 (-708 / 4096), .upper 2 (-1373 / 4096), .lower 1 (-836 / 4096), .lower 2 (-1552 / 4096), .lower 2 (-1552 / 4096), .upper 0 (836 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (542 / 4096), .upper 1 (-542 / 4096), .upper 2 (-1448 / 4096), .lower 1 (-648 / 4096), .lower 2 (-1611 / 4096), .lower 2 (-1611 / 4096), .upper 0 (648 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1514 / 4096), .lower 1 (-598 / 4096), .upper 0 (598 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-776 / 4096), .upper 2 (-1231 / 4096), .lower 1 (-823 / 4096), .lower 2 (-1288 / 4096), .upper 0 (1292 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-444 / 4096), .upper 2 (-1394 / 4096), .lower 1 (-468 / 4096), .lower 2 (-1428 / 4096), .upper 0 (806 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩]

def pending6715 : List Cell :=
  ([
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 4]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩,
  ⟨⟨273 / 100, 13 / 100, ![3, 3, 5]⟩, ![⟨0 / 4096, 2048 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩, ⟨-2048 / 4096, 0 / 4096⟩]⟩] : List Cell) ++
    pending6609.drop 12

def leaves6656to6715 : List Box := []

def visits6716to6772 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (784 / 4096), .upper 1 (-784 / 4096), .upper 2 (-1233 / 4096), .lower 1 (-877 / 4096), .lower 2 (-1347 / 4096), .lower 2 (-1347 / 4096), .upper 0 (877 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (646 / 4096), .upper 1 (-646 / 4096), .upper 2 (-1320 / 4096), .lower 1 (-681 / 4096), .lower 2 (-1366 / 4096), .lower 2 (-1366 / 4096), .upper 0 (681 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (652 / 4096), .upper 1 (-946 / 4096), .upper 2 (-1156 / 4096), .upper 0 (1517 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 0 (480 / 4096), .upper 1 (-839 / 4096), .upper 2 (-1252 / 4096), .upper 0 (1884 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (844 / 4096), .upper 1 (-844 / 4096), .upper 2 (-1075 / 4096), .upper 0 (1442 / 4096), .lower 1 (-1442 / 4096), .lower 1 (-951 / 4096), .lower 2 (-1193 / 4096), .lower 2 (-1193 / 4096), .upper 0 (951 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (723 / 4096), .upper 1 (-723 / 4096), .upper 2 (-1180 / 4096), .upper 0 (1780 / 4096), .lower 1 (-1780 / 4096), .lower 1 (-736 / 4096), .lower 2 (-1196 / 4096), .lower 2 (-1196 / 4096), .upper 0 (736 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1267 / 4096), .lower 1 (-660 / 4096), .upper 0 (660 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1408 / 4096), .lower 1 (-548 / 4096), .upper 0 (548 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (-1046 / 4096), .upper 2 (-1046 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-549 / 4096), .upper 2 (-1390 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-1110 / 4096), .upper 2 (-1110 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (-1068 / 4096), .upper 2 (-1068 / 4096), .upper 0 (1832 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-872 / 4096), .upper 2 (-1262 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-1111 / 4096), .upper 2 (-1111 / 4096), .upper 0 (1455 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (-890 / 4096), .upper 2 (-890 / 4096), .upper 0 (1499 / 4096), .lower 1 (-1013 / 4096), .lower 2 (-1013 / 4096), .upper 0 (1499 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (-650 / 4096), .upper 2 (-1124 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-957 / 4096), .upper 2 (-957 / 4096), .upper 0 (1227 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1154 / 4096), .lower 1 (-381 / 4096), .lower 2 (-1746 / 4096), .upper 0 (1043 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-816 / 4096), .upper 2 (-816 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (661 / 4096), .upper 1 (-661 / 4096), .upper 2 (-661 / 4096), .upper 0 (1437 / 4096), .lower 1 (-1437 / 4096), .lower 1 (-1437 / 4096), .lower 2 (-1437 / 4096), .lower 2 (-1437 / 4096), .upper 0 (1437 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 0 (279 / 4096), .upper 1 (-279 / 4096), .upper 2 (-964 / 4096), .lower 1 (-819 / 4096), .lower 2 (-1737 / 4096), .lower 2 (-1737 / 4096), .upper 0 (819 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-768 / 4096), .upper 2 (-768 / 4096), .upper 0 (1152 / 4096), .lower 1 (-821 / 4096), .lower 2 (-821 / 4096), .upper 0 (1152 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 0 (511 / 4096), .upper 1 (-511 / 4096), .upper 2 (-511 / 4096), .upper 0 (1223 / 4096), .lower 1 (-1223 / 4096), .lower 1 (-1223 / 4096), .lower 2 (-1223 / 4096), .lower 2 (-1223 / 4096), .upper 0 (1223 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-845 / 4096), .lower 1 (-845 / 4096), .upper 0 (845 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-287 / 4096), .upper 2 (-287 / 4096), .lower 1 (-1126 / 4096), .lower 2 (-1126 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 0 (307 / 4096), .upper 1 (-307 / 4096), .upper 2 (-307 / 4096), .upper 0 (1192 / 4096), .lower 1 (-1192 / 4096), .lower 1 (-1192 / 4096), .lower 2 (-1192 / 4096), .lower 2 (-1192 / 4096), .upper 0 (1192 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-717 / 4096), .upper 0 (1998 / 4096), .lower 1 (-1998 / 4096), .lower 1 (-566 / 4096), .lower 2 (-1435 / 4096), .lower 2 (-1435 / 4096), .upper 0 (566 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-470 / 4096), .upper 2 (-470 / 4096), .upper 0 (915 / 4096), .lower 1 (-1557 / 4096), .lower 1 (-693 / 4096), .lower 2 (-693 / 4096), .upper 0 (915 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (1396 / 4096), .lower 1 (-1396 / 4096), .lower 1 (-1396 / 4096), .lower 2 (-1396 / 4096), .lower 2 (-1396 / 4096), .upper 0 (1396 / 4096)], .excludeGeometry .threePath⟩]

def pending6772 : List Cell :=
  pending6609.drop 19

def leaves6716to6772 : List Box := []

def visits6773to6853 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1925 / 4096), .upper 1 (42 / 4096), .upper 2 (2020 / 4096), .upper 2 (2020 / 4096), .upper 0 (42 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (1995 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1767 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1862 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (1601 / 4096), .upper 1 (14 / 4096), .upper 2 (1621 / 4096), .upper 2 (1621 / 4096), .upper 0 (14 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (1723 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1802 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1180 / 4096), .upper 1 (63 / 4096), .upper 2 (1256 / 4096), .upper 0 (2030 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (1520 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (572 / 4096), .upper 1 (1055 / 4096), .upper 2 (1682 / 4096), .upper 2 (1682 / 4096), .upper 0 (1055 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (1200 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1925 / 4096), .upper 1 (42 / 4096), .lower 2 (-2020 / 4096), .lower 2 (-2020 / 4096), .upper 0 (42 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1995 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1767 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1862 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1601 / 4096), .upper 1 (14 / 4096), .lower 2 (-1621 / 4096), .lower 2 (-1621 / 4096), .upper 0 (14 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1723 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1802 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1180 / 4096), .upper 1 (63 / 4096), .lower 2 (-1256 / 4096), .upper 0 (2030 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1520 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-572 / 4096), .upper 1 (1055 / 4096), .lower 2 (-1682 / 4096), .lower 2 (-1682 / 4096), .upper 0 (1055 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1200 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 2 (1925 / 4096), .lower 1 (-42 / 4096), .upper 2 (2020 / 4096), .upper 2 (2020 / 4096), .upper 0 (42 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (1995 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1767 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1862 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (1601 / 4096), .lower 1 (-14 / 4096), .upper 2 (1621 / 4096), .upper 2 (1621 / 4096), .upper 0 (14 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (1723 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1802 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1180 / 4096), .lower 1 (-63 / 4096), .upper 2 (1256 / 4096), .upper 0 (2030 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (1520 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 2 (572 / 4096), .lower 1 (-1055 / 4096), .upper 2 (1682 / 4096), .upper 2 (1682 / 4096), .upper 0 (1055 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (1200 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 2 (-1925 / 4096), .lower 1 (-42 / 4096), .lower 2 (-2020 / 4096), .lower 2 (-2020 / 4096), .upper 0 (42 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1995 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1767 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1862 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-1601 / 4096), .lower 1 (-14 / 4096), .lower 2 (-1621 / 4096), .lower 2 (-1621 / 4096), .upper 0 (14 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1723 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1802 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1180 / 4096), .lower 1 (-63 / 4096), .lower 2 (-1256 / 4096), .upper 0 (2030 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1520 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 2 (-572 / 4096), .lower 1 (-1055 / 4096), .lower 2 (-1682 / 4096), .lower 2 (-1682 / 4096), .upper 0 (1055 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-1200 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1441 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1441 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1441 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1441 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (422 / 4096), .lower 2 (422 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1155 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (584 / 4096), .lower 2 (584 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1091 / 4096), .upper 2 (1091 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (733 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (1885 / 4096), .upper 1 (500 / 4096), .upper 2 (500 / 4096)], .excludeGeometry .threePath⟩]

def pending6853 : List Cell :=
  pending6609.drop 28

def leaves6773to6853 : List Box := []

def visits6854to6926 : List Visit := [
  ⟨[], .splitLengths⟩,
  ⟨[.lower 1 (422 / 4096), .upper 2 (-422 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1155 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (584 / 4096), .upper 2 (-584 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (1091 / 4096), .lower 2 (-1091 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-733 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (1885 / 4096), .upper 1 (500 / 4096), .lower 2 (-500 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (-422 / 4096), .lower 2 (422 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (1155 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-584 / 4096), .lower 2 (584 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (-1091 / 4096), .upper 2 (1091 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (733 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (-1885 / 4096), .lower 1 (-500 / 4096), .upper 2 (500 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 1 (-422 / 4096), .upper 2 (-422 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-1155 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 1 (-584 / 4096), .upper 2 (-584 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 1 (-1091 / 4096), .lower 2 (-1091 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 2 (-733 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.lower 1 (-1885 / 4096), .lower 1 (-500 / 4096), .lower 2 (-500 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 2 (754 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-754 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.lower 2 (754 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 2 (-754 / 4096)], .excludeGeometry (.twoPath 1 2)⟩,
  ⟨[.upper 1 (254 / 4096), .upper 2 (254 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (254 / 4096), .lower 2 (-254 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (-254 / 4096), .upper 2 (254 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (-254 / 4096), .lower 2 (-254 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 0 (1466 / 4096), .upper 1 (1466 / 4096), .upper 1 (1466 / 4096), .upper 2 (1466 / 4096), .upper 2 (1466 / 4096), .upper 0 (1466 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (1060 / 4096), .upper 2 (854 / 4096), .upper 2 (854 / 4096), .upper 0 (1060 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (1458 / 4096), .upper 1 (1103 / 4096), .upper 1 (620 / 4096), .upper 2 (620 / 4096), .upper 0 (1458 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (788 / 4096), .upper 1 (788 / 4096), .upper 1 (788 / 4096), .upper 2 (788 / 4096), .upper 2 (788 / 4096), .upper 0 (788 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 0 (1466 / 4096), .upper 1 (1466 / 4096), .upper 1 (1466 / 4096), .lower 2 (-1466 / 4096), .lower 2 (-1466 / 4096), .upper 0 (1466 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (1060 / 4096), .lower 2 (-854 / 4096), .lower 2 (-854 / 4096), .upper 0 (1060 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (1458 / 4096), .upper 1 (1103 / 4096), .upper 1 (620 / 4096), .lower 2 (-620 / 4096), .upper 0 (1458 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (788 / 4096), .upper 1 (788 / 4096), .upper 1 (788 / 4096), .lower 2 (-788 / 4096), .lower 2 (-788 / 4096), .upper 0 (788 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 0 (1466 / 4096), .lower 1 (-1466 / 4096), .lower 1 (-1466 / 4096), .upper 2 (1466 / 4096), .upper 2 (1466 / 4096), .upper 0 (1466 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (-1060 / 4096), .upper 2 (854 / 4096), .upper 2 (854 / 4096), .upper 0 (1060 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (1458 / 4096), .lower 1 (-1103 / 4096), .lower 1 (-620 / 4096), .upper 2 (620 / 4096), .upper 0 (1458 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (788 / 4096), .lower 1 (-788 / 4096), .lower 1 (-788 / 4096), .upper 2 (788 / 4096), .upper 2 (788 / 4096), .upper 0 (788 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .splitLengths⟩,
  ⟨[.upper 0 (1466 / 4096), .lower 1 (-1466 / 4096), .lower 1 (-1466 / 4096), .lower 2 (-1466 / 4096), .lower 2 (-1466 / 4096), .upper 0 (1466 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (-1060 / 4096), .lower 2 (-854 / 4096), .lower 2 (-854 / 4096), .upper 0 (1060 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (1458 / 4096), .lower 1 (-1103 / 4096), .lower 1 (-620 / 4096), .lower 2 (-620 / 4096), .upper 0 (1458 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[], .excludeOrder⟩,
  ⟨[.upper 0 (788 / 4096), .lower 1 (-788 / 4096), .lower 1 (-788 / 4096), .lower 2 (-788 / 4096), .lower 2 (-788 / 4096), .upper 0 (788 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (1133 / 4096), .upper 2 (752 / 4096), .upper 2 (752 / 4096), .upper 0 (1133 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (1133 / 4096), .lower 2 (-752 / 4096), .lower 2 (-752 / 4096), .upper 0 (1133 / 4096)], .excludeGeometry .threePath⟩]

def pending6926 : List Cell :=
  pending6609.drop 45

def leaves6854to6926 : List Box := []

def visits6927to6936 : List Visit := [
  ⟨[.lower 1 (-1133 / 4096), .upper 2 (752 / 4096), .upper 2 (752 / 4096), .upper 0 (1133 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (-1133 / 4096), .lower 2 (-752 / 4096), .lower 2 (-752 / 4096), .upper 0 (1133 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (1262 / 4096), .upper 1 (387 / 4096), .upper 2 (387 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 1 (1262 / 4096), .upper 1 (387 / 4096), .lower 2 (-387 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (-1262 / 4096), .lower 1 (-387 / 4096), .upper 2 (387 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.lower 1 (-1262 / 4096), .lower 1 (-387 / 4096), .lower 2 (-387 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 0 (629 / 4096), .upper 1 (629 / 4096), .upper 1 (629 / 4096), .upper 2 (629 / 4096), .upper 2 (629 / 4096), .upper 0 (629 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 0 (629 / 4096), .upper 1 (629 / 4096), .upper 1 (629 / 4096), .lower 2 (-629 / 4096), .lower 2 (-629 / 4096), .upper 0 (629 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 0 (629 / 4096), .lower 1 (-629 / 4096), .lower 1 (-629 / 4096), .upper 2 (629 / 4096), .upper 2 (629 / 4096), .upper 0 (629 / 4096)], .excludeGeometry .threePath⟩,
  ⟨[.upper 0 (629 / 4096), .lower 1 (-629 / 4096), .lower 1 (-629 / 4096), .lower 2 (-629 / 4096), .lower 2 (-629 / 4096), .upper 0 (629 / 4096)], .excludeGeometry .threePath⟩]

def leaves6927to6936 : List Box := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6610to6655 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6610to6655 pending6609)
      pending6655 leaves6610to6655 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6656to6715 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6656to6715 pending6655)
      pending6715 leaves6656to6715 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6716to6772 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6716to6772 pending6715)
      pending6772 leaves6716to6772 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6773to6853 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6773to6853 pending6772)
      pending6853 leaves6773to6853 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6854to6926 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6854to6926 pending6853)
      pending6926 leaves6854to6926 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
private theorem gate6927to6936 :
    compareResult (ReplayIntegerCheck.run Order22Data.data visits6927to6936 pending6926)
      pending6936 leaves6927to6936 = true := by
  decide +kernel

def visits : List Visit := visits6610to6655 ++
  visits6656to6715 ++
  visits6716to6772 ++
  visits6773to6853 ++
  visits6854to6926 ++
  visits6927to6936

def leaves : List Box := leaves6610to6655 ++
  leaves6656to6715 ++
  leaves6716to6772 ++
  leaves6773to6853 ++
  leaves6854to6926 ++
  leaves6927to6936

set_option maxRecDepth 4096 in
/-- Check the entire visit range between its saved preorder stacks. -/
theorem segment (problem : Problem)
    (physical : ∀ p, problem.admissible p → Admissible p) :
    Segment problem Order22Data.data pending6609 pending6936 visits leaves := by
  have step6655 : Segment problem Order22Data.data
      pending6609 pending6655 visits6610to6655 leaves6610to6655 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6610to6655)
  have step6715 : Segment problem Order22Data.data
      pending6655 pending6715 visits6656to6715 leaves6656to6715 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6656to6715)
  have step6772 : Segment problem Order22Data.data
      pending6715 pending6772 visits6716to6772 leaves6716to6772 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6716to6772)
  have step6853 : Segment problem Order22Data.data
      pending6772 pending6853 visits6773to6853 leaves6773to6853 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6773to6853)
  have step6926 : Segment problem Order22Data.data
      pending6853 pending6926 visits6854to6926 leaves6854to6926 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6854to6926)
  have step6936 : Segment problem Order22Data.data
      pending6926 pending6936 visits6927to6936 leaves6927to6936 :=
    ReplayIntegerCheck.run_sound physical (compareResult_sound gate6927to6936)
  have joined : Segment problem Order22Data.data pending6609 pending6936 visits leaves := by
    intro tail more h
    unfold visits leaves
    exact Segment.append (Segment.append (Segment.append (Segment.append (Segment.append step6655 step6715)
        step6772)
        step6853)
        step6926)
        step6936 (tail := tail) (more := more) h
  intro tail more h
  exact joined (tail := tail) (more := more) h

end Bolza.KYFiniteReplay.Order22Tail.Visits6610to6936

#print axioms Bolza.KYFiniteReplay.Order22Tail.Visits6610to6936.segment
