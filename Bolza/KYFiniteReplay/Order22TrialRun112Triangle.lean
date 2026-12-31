/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle
import Bolza.KYFiniteReplay.Order22TrialRun112TriangleA
import Bolza.KYFiniteReplay.Order22TrialRun112TriangleB

/-! The ordered block 112 accumulator run on the shared triangle nodes. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialRun112Triangle

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block112 (L iD y0 y1 y2)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle (rows)
open Order22TrialResidual112 (triangle)
open Order22TrialRun112TriangleModels (weight c22 c12 c11 density prepare_ok)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checkedRun : TgC4 L iD y0 y1 y2 rows triangle := by
  refine ⟨weight, c22, c12, c11, density, prepare_ok, ?_⟩
  refine .cons Order22TrialRun112TriangleA.row0 ?_
  refine .cons Order22TrialRun112TriangleA.row1 ?_
  refine .cons Order22TrialRun112TriangleA.row2 ?_
  refine .cons Order22TrialRun112TriangleA.row3 ?_
  refine .cons Order22TrialRun112TriangleA.row4 ?_
  refine .cons Order22TrialRun112TriangleA.row5 ?_
  refine .cons Order22TrialRun112TriangleA.row6 ?_
  refine .cons Order22TrialRun112TriangleA.row7 ?_
  refine .cons Order22TrialRun112TriangleA.row8 ?_
  refine .cons Order22TrialRun112TriangleA.row9 ?_
  refine .cons Order22TrialRun112TriangleA.row10 ?_
  refine .cons Order22TrialRun112TriangleA.row11 ?_
  refine .cons Order22TrialRun112TriangleB.row12 ?_
  refine .cons Order22TrialRun112TriangleB.row13 ?_
  refine .cons Order22TrialRun112TriangleB.row14 ?_
  refine .cons Order22TrialRun112TriangleB.row15 ?_
  refine .cons Order22TrialRun112TriangleB.row16 ?_
  refine .cons Order22TrialRun112TriangleB.row17 ?_
  refine .cons Order22TrialRun112TriangleB.row18 ?_
  refine .cons Order22TrialRun112TriangleB.row19 ?_
  refine .cons Order22TrialRun112TriangleB.row20 ?_
  refine .cons Order22TrialRun112TriangleB.row21 ?_
  exact .cons Order22TrialRun112TriangleB.row22 .nil

end Bolza.KYFiniteReplay.Order22TrialRun112Triangle

#print axioms Bolza.KYFiniteReplay.Order22TrialRun112Triangle.checkedRun
