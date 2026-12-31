/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0Data
import Bolza.KYFiniteReplay.Order22TrialResidual000

/-! The block 000 residual accumulators for trapezoid 0 rows
1–11. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000

namespace Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A

open PaperSkeleton.IntegratedChart.LengthTaylor
open PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block000 (L c rd)
open PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0Row0 (r R0 j0)
open PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0Data
open Order22TrialResidual000 (trapezoid0)

theorem row1 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 1 0) n1
      (fun p => eqAc p (trapezoid0.getD 1 ac0)) = true := by
  decide +kernel

theorem row2 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 2 0) n2
      (fun p => eqAc p (trapezoid0.getD 2 ac0)) = true := by
  decide +kernel

theorem row3 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 3 0) n3
      (fun p => eqAc p (trapezoid0.getD 3 ac0)) = true := by
  decide +kernel

theorem row4 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 4 0) n4
      (fun p => eqAc p (trapezoid0.getD 4 ac0)) = true := by
  decide +kernel

theorem row5 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 5 0) n5
      (fun p => eqAc p (trapezoid0.getD 5 ac0)) = true := by
  decide +kernel

theorem row6 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 6 0) n6
      (fun p => eqAc p (trapezoid0.getD 6 ac0)) = true := by
  decide +kernel

theorem row7 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 7 0) n7
      (fun p => eqAc p (trapezoid0.getD 7 ac0)) = true := by
  decide +kernel

theorem row8 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 8 0) n8
      (fun p => eqAc p (trapezoid0.getD 8 ac0)) = true := by
  decide +kernel

theorem row9 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 9 0) n9
      (fun p => eqAc p (trapezoid0.getD 9 ac0)) = true := by
  decide +kernel

theorem row10 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 10 0) n10
      (fun p => eqAc p (trapezoid0.getD 10 ac0)) = true := by
  decide +kernel

theorem row11 :
    trR4 0 (c 0) rd (L.ka.tr 5) (L.iT.tr 5) j0 R0 (r.getD 11 0) n11
      (fun p => eqAc p (trapezoid0.getD 11 ac0)) = true := by
  decide +kernel

end Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A

#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row1
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row2
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row3
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row4
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row5
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row6
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row7
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row8
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row9
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row10
#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0A.row11
