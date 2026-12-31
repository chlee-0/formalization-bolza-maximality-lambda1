/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid2
import Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid2A
import Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid2B

/-! The ordered block 114 accumulator run on the shared trapezoid2 nodes. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid2

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block114 (L c rd y2 t2)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid2 (rows)
open Order22TrialResidual114 (trapezoid2)
open Order22TrialRun114Trapezoid2Models (rowModel density prepare_ok)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checkedRun : TrC4 2 (c 4) rd L y2 t2 rows trapezoid2 := by
  refine ⟨rowModel, density, prepare_ok, ?_⟩
  refine .cons Order22TrialRun114Trapezoid2A.row0 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row1 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row2 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row3 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row4 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row5 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row6 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row7 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row8 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row9 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row10 ?_
  refine .cons Order22TrialRun114Trapezoid2A.row11 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row12 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row13 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row14 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row15 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row16 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row17 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row18 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row19 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row20 ?_
  refine .cons Order22TrialRun114Trapezoid2B.row21 ?_
  exact .cons Order22TrialRun114Trapezoid2B.row22 .nil

end Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid2

#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid2.checkedRun
