/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleData
import Bolza.KYFiniteReplay.Order22TrialRun113TriangleModels
import Bolza.KYFiniteReplay.Order22TrialResidual113

/-! Block 113 triangle accumulator checks, rows 0–11. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000

namespace Bolza.KYFiniteReplay.Order22TrialRun113TriangleA

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleData
open Order22TrialResidual113 (triangle)
open Order22TrialRun113TriangleModels (weight c22 c12 c11 density)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.TrianglePhysicalRow0 (n0)

theorem row0 :
    rowS (tgStep weight c22 c12 c11 density) n0
      (fun p => eqAc p (triangle.getD 0 ac0)) = true := by
  decide +kernel

theorem row1 :
    rowS (tgStep weight c22 c12 c11 density) n1
      (fun p => eqAc p (triangle.getD 1 ac0)) = true := by
  decide +kernel

theorem row2 :
    rowS (tgStep weight c22 c12 c11 density) n2
      (fun p => eqAc p (triangle.getD 2 ac0)) = true := by
  decide +kernel

theorem row3 :
    rowS (tgStep weight c22 c12 c11 density) n3
      (fun p => eqAc p (triangle.getD 3 ac0)) = true := by
  decide +kernel

theorem row4 :
    rowS (tgStep weight c22 c12 c11 density) n4
      (fun p => eqAc p (triangle.getD 4 ac0)) = true := by
  decide +kernel

theorem row5 :
    rowS (tgStep weight c22 c12 c11 density) n5
      (fun p => eqAc p (triangle.getD 5 ac0)) = true := by
  decide +kernel

theorem row6 :
    rowS (tgStep weight c22 c12 c11 density) n6
      (fun p => eqAc p (triangle.getD 6 ac0)) = true := by
  decide +kernel

theorem row7 :
    rowS (tgStep weight c22 c12 c11 density) n7
      (fun p => eqAc p (triangle.getD 7 ac0)) = true := by
  decide +kernel

theorem row8 :
    rowS (tgStep weight c22 c12 c11 density) n8
      (fun p => eqAc p (triangle.getD 8 ac0)) = true := by
  decide +kernel

theorem row9 :
    rowS (tgStep weight c22 c12 c11 density) n9
      (fun p => eqAc p (triangle.getD 9 ac0)) = true := by
  decide +kernel

theorem row10 :
    rowS (tgStep weight c22 c12 c11 density) n10
      (fun p => eqAc p (triangle.getD 10 ac0)) = true := by
  decide +kernel

theorem row11 :
    rowS (tgStep weight c22 c12 c11 density) n11
      (fun p => eqAc p (triangle.getD 11 ac0)) = true := by
  decide +kernel


end Bolza.KYFiniteReplay.Order22TrialRun113TriangleA

#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row0
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row1
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row2
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row3
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row4
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row5
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row6
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row7
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row8
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row9
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row10
#print axioms Bolza.KYFiniteReplay.Order22TrialRun113TriangleA.row11
