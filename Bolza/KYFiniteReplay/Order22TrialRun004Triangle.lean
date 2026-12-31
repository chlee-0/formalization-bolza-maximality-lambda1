/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle
import Bolza.KYFiniteReplay.Order22TrialRun004TriangleA
import Bolza.KYFiniteReplay.Order22TrialRun004TriangleB

/-! The ordered block 004 accumulator run on the shared triangle nodes. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialRun004Triangle

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block004 (L iD y0 y1 y2)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle (rows)
open Order22TrialResidual004 (triangle)
open Order22TrialRun004TriangleModels (weight c22 c12 c11 density prepare_ok)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checkedRun : TgC4 L iD y0 y1 y2 rows triangle := by
  refine ⟨weight, c22, c12, c11, density, prepare_ok, ?_⟩
  refine .cons Order22TrialRun004TriangleA.row0 ?_
  refine .cons Order22TrialRun004TriangleA.row1 ?_
  refine .cons Order22TrialRun004TriangleA.row2 ?_
  refine .cons Order22TrialRun004TriangleA.row3 ?_
  refine .cons Order22TrialRun004TriangleA.row4 ?_
  refine .cons Order22TrialRun004TriangleA.row5 ?_
  refine .cons Order22TrialRun004TriangleA.row6 ?_
  refine .cons Order22TrialRun004TriangleA.row7 ?_
  refine .cons Order22TrialRun004TriangleA.row8 ?_
  refine .cons Order22TrialRun004TriangleA.row9 ?_
  refine .cons Order22TrialRun004TriangleA.row10 ?_
  refine .cons Order22TrialRun004TriangleA.row11 ?_
  refine .cons Order22TrialRun004TriangleB.row12 ?_
  refine .cons Order22TrialRun004TriangleB.row13 ?_
  refine .cons Order22TrialRun004TriangleB.row14 ?_
  refine .cons Order22TrialRun004TriangleB.row15 ?_
  refine .cons Order22TrialRun004TriangleB.row16 ?_
  refine .cons Order22TrialRun004TriangleB.row17 ?_
  refine .cons Order22TrialRun004TriangleB.row18 ?_
  refine .cons Order22TrialRun004TriangleB.row19 ?_
  refine .cons Order22TrialRun004TriangleB.row20 ?_
  refine .cons Order22TrialRun004TriangleB.row21 ?_
  exact .cons Order22TrialRun004TriangleB.row22 .nil

end Bolza.KYFiniteReplay.Order22TrialRun004Triangle

#print axioms Bolza.KYFiniteReplay.Order22TrialRun004Triangle.checkedRun
