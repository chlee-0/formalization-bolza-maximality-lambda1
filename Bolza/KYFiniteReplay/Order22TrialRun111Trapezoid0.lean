/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0
import Bolza.KYFiniteReplay.Order22TrialRun111Trapezoid0A
import Bolza.KYFiniteReplay.Order22TrialRun111Trapezoid0B

/-! The ordered block 111 accumulator run on the shared trapezoid0 nodes. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialRun111Trapezoid0

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block111 (L c rd y0 t0)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0 (rows)
open Order22TrialResidual111 (trapezoid0)
open Order22TrialRun111Trapezoid0Models (rowModel density prepare_ok)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checkedRun : TrC4 0 (c 1) rd L y0 t0 rows trapezoid0 := by
  refine ⟨rowModel, density, prepare_ok, ?_⟩
  refine .cons Order22TrialRun111Trapezoid0A.row0 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row1 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row2 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row3 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row4 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row5 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row6 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row7 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row8 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row9 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row10 ?_
  refine .cons Order22TrialRun111Trapezoid0A.row11 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row12 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row13 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row14 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row15 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row16 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row17 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row18 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row19 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row20 ?_
  refine .cons Order22TrialRun111Trapezoid0B.row21 ?_
  exact .cons Order22TrialRun111Trapezoid0B.row22 .nil

end Bolza.KYFiniteReplay.Order22TrialRun111Trapezoid0

#print axioms Bolza.KYFiniteReplay.Order22TrialRun111Trapezoid0.checkedRun
