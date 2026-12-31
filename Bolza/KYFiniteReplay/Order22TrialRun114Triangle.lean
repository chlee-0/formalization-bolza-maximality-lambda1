/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle
import Bolza.KYFiniteReplay.Order22TrialRun114TriangleA
import Bolza.KYFiniteReplay.Order22TrialRun114TriangleB

/-! The ordered block 114 accumulator run on the shared triangle nodes. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialRun114Triangle

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block114 (L iD y0 y1 y2)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle (rows)
open Order22TrialResidual114 (triangle)
open Order22TrialRun114TriangleModels (weight c22 c12 c11 density prepare_ok)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checkedRun : TgC4 L iD y0 y1 y2 rows triangle := by
  refine ⟨weight, c22, c12, c11, density, prepare_ok, ?_⟩
  refine .cons Order22TrialRun114TriangleA.row0 ?_
  refine .cons Order22TrialRun114TriangleA.row1 ?_
  refine .cons Order22TrialRun114TriangleA.row2 ?_
  refine .cons Order22TrialRun114TriangleA.row3 ?_
  refine .cons Order22TrialRun114TriangleA.row4 ?_
  refine .cons Order22TrialRun114TriangleA.row5 ?_
  refine .cons Order22TrialRun114TriangleA.row6 ?_
  refine .cons Order22TrialRun114TriangleA.row7 ?_
  refine .cons Order22TrialRun114TriangleA.row8 ?_
  refine .cons Order22TrialRun114TriangleA.row9 ?_
  refine .cons Order22TrialRun114TriangleA.row10 ?_
  refine .cons Order22TrialRun114TriangleA.row11 ?_
  refine .cons Order22TrialRun114TriangleB.row12 ?_
  refine .cons Order22TrialRun114TriangleB.row13 ?_
  refine .cons Order22TrialRun114TriangleB.row14 ?_
  refine .cons Order22TrialRun114TriangleB.row15 ?_
  refine .cons Order22TrialRun114TriangleB.row16 ?_
  refine .cons Order22TrialRun114TriangleB.row17 ?_
  refine .cons Order22TrialRun114TriangleB.row18 ?_
  refine .cons Order22TrialRun114TriangleB.row19 ?_
  refine .cons Order22TrialRun114TriangleB.row20 ?_
  refine .cons Order22TrialRun114TriangleB.row21 ?_
  exact .cons Order22TrialRun114TriangleB.row22 .nil

end Bolza.KYFiniteReplay.Order22TrialRun114Triangle

#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Triangle.checkedRun
