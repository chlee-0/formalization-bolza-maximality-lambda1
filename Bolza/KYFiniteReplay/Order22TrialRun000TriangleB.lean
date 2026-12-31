/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleData
import Bolza.KYFiniteReplay.Order22TrialTriangleRow000
import Bolza.KYFiniteReplay.Order22TrialResidual000

/-! Block 000 triangle accumulator checks, rows 12–22. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000

namespace Bolza.KYFiniteReplay.Order22TrialRun000TriangleB

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleData
open Order22TrialResidual000 (triangle)
open Bolza.KYFiniteReplay.Order22TrialTriangleRow000 (weight c22 c12 c11 density)

theorem row12 :
    rowS (tgStep weight c22 c12 c11 density) n12
      (fun p => eqAc p (triangle.getD 12 ac0)) = true := by
  decide +kernel

theorem row13 :
    rowS (tgStep weight c22 c12 c11 density) n13
      (fun p => eqAc p (triangle.getD 13 ac0)) = true := by
  decide +kernel

theorem row14 :
    rowS (tgStep weight c22 c12 c11 density) n14
      (fun p => eqAc p (triangle.getD 14 ac0)) = true := by
  decide +kernel

theorem row15 :
    rowS (tgStep weight c22 c12 c11 density) n15
      (fun p => eqAc p (triangle.getD 15 ac0)) = true := by
  decide +kernel

theorem row16 :
    rowS (tgStep weight c22 c12 c11 density) n16
      (fun p => eqAc p (triangle.getD 16 ac0)) = true := by
  decide +kernel

theorem row17 :
    rowS (tgStep weight c22 c12 c11 density) n17
      (fun p => eqAc p (triangle.getD 17 ac0)) = true := by
  decide +kernel

theorem row18 :
    rowS (tgStep weight c22 c12 c11 density) n18
      (fun p => eqAc p (triangle.getD 18 ac0)) = true := by
  decide +kernel

theorem row19 :
    rowS (tgStep weight c22 c12 c11 density) n19
      (fun p => eqAc p (triangle.getD 19 ac0)) = true := by
  decide +kernel

theorem row20 :
    rowS (tgStep weight c22 c12 c11 density) n20
      (fun p => eqAc p (triangle.getD 20 ac0)) = true := by
  decide +kernel

theorem row21 :
    rowS (tgStep weight c22 c12 c11 density) n21
      (fun p => eqAc p (triangle.getD 21 ac0)) = true := by
  decide +kernel

theorem row22 :
    rowS (tgStep weight c22 c12 c11 density) n22
      (fun p => eqAc p (triangle.getD 22 ac0)) = true := by
  decide +kernel

end Bolza.KYFiniteReplay.Order22TrialRun000TriangleB

#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row12
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row13
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row14
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row15
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row16
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row17
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row18
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row19
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row20
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row21
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000TriangleB.row22
