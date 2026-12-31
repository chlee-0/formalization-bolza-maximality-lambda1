/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNineClose
import Bolza.KYBall.KYNativeZSevenNodes00
import Bolza.KYBall.KYNativeZSevenNodes01
import Bolza.KYBall.KYNativeZSevenNodes02
import Bolza.KYBall.KYNativeZSevenNodes03
import Bolza.KYBall.KYNativeZSevenNodes04
import Bolza.KYBall.KYNativeZSevenNodes05
import Bolza.KYBall.KYNativeZSevenNodes06
import Bolza.KYBall.KYNativeZSevenNodes07
import Bolza.KYBall.KYNativeZSevenNodes08
import Bolza.KYBall.KYNativeZSevenNodes09
import Bolza.KYBall.KYNativeZSevenNodes10
import Bolza.KYBall.KYNativeZSevenNodes11
import Bolza.KYBall.KYNativeZSevenNodes12
import Bolza.KYBall.KYNativeZSevenNodes13
import Bolza.KYBall.KYNativeZSevenNodes14
import Bolza.KYBall.KYNativeZSevenNodes15
import Bolza.KYBall.KYNativeZSevenNodes16
import Bolza.KYBall.KYNativeZSevenNodes17
import Bolza.KYBall.KYNativeZSevenNodes18
import Bolza.KYBall.KYNativeZSevenNodes19
import Bolza.KYBall.KYNativeZSevenNodes20
import Bolza.KYBall.KYNativeZSevenNodes21
import Bolza.KYBall.KYNativeZSevenNodes22

/-! The seven checked sums on the interval of the scale, without a node premise. -/

namespace Bolza.KYBall.KYNativeZSevenNodes

open KYNativeZNineSums (Scale)
open KYNativeZNineSumPilot (checkNode tables_checked)
open KYNativeZNineClose (SevenSums sums_of_nodes)

theorem all_nodes : ∀ i j, checkNode i j = true := by
  intro i
  fin_cases i
  · exact KYNativeZSevenNodes00.nodes
  · exact KYNativeZSevenNodes01.nodes
  · exact KYNativeZSevenNodes02.nodes
  · exact KYNativeZSevenNodes03.nodes
  · exact KYNativeZSevenNodes04.nodes
  · exact KYNativeZSevenNodes05.nodes
  · exact KYNativeZSevenNodes06.nodes
  · exact KYNativeZSevenNodes07.nodes
  · exact KYNativeZSevenNodes08.nodes
  · exact KYNativeZSevenNodes09.nodes
  · exact KYNativeZSevenNodes10.nodes
  · exact KYNativeZSevenNodes11.nodes
  · exact KYNativeZSevenNodes12.nodes
  · exact KYNativeZSevenNodes13.nodes
  · exact KYNativeZSevenNodes14.nodes
  · exact KYNativeZSevenNodes15.nodes
  · exact KYNativeZSevenNodes16.nodes
  · exact KYNativeZSevenNodes17.nodes
  · exact KYNativeZSevenNodes18.nodes
  · exact KYNativeZSevenNodes19.nodes
  · exact KYNativeZSevenNodes20.nodes
  · exact KYNativeZSevenNodes21.nodes
  · exact KYNativeZSevenNodes22.nodes

theorem seven_sums_checked : ∀ c, Scale c → SevenSums c :=
  fun _ hc => sums_of_nodes tables_checked hc all_nodes

end Bolza.KYBall.KYNativeZSevenNodes

#print axioms Bolza.KYBall.KYNativeZSevenNodes.all_nodes
#print axioms Bolza.KYBall.KYNativeZSevenNodes.seven_sums_checked
