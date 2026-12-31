/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1
import Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid1A
import Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid1B

/-! The ordered block 114 accumulator run on the shared trapezoid1 nodes. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid1

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block114 (L c rd y1 t1)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1 (rows)
open Order22TrialResidual114 (trapezoid1)
open Order22TrialRun114Trapezoid1Models (rowModel density prepare_ok)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checkedRun : TrC4 1 (c 1) rd L y1 t1 rows trapezoid1 := by
  refine ⟨rowModel, density, prepare_ok, ?_⟩
  refine .cons Order22TrialRun114Trapezoid1A.row0 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row1 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row2 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row3 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row4 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row5 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row6 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row7 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row8 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row9 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row10 ?_
  refine .cons Order22TrialRun114Trapezoid1A.row11 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row12 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row13 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row14 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row15 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row16 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row17 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row18 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row19 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row20 ?_
  refine .cons Order22TrialRun114Trapezoid1B.row21 ?_
  exact .cons Order22TrialRun114Trapezoid1B.row22 .nil

end Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid1

#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid1.checkedRun
