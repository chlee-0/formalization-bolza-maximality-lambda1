/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1Data
import Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1Models
import Bolza.KYFiniteReplay.Order22TrialResidual013
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0Row0

/-! Block 013 trapezoid1 accumulator checks, rows 0–11. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000

namespace Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1Data
open Order22TrialResidual013 (trapezoid1)
open Order22TrialRun013Trapezoid1Models (rowModel density)
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block013 (L c rd)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0Row0 (r)

theorem row0 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 0 0) n0
      (fun p => eqAc p (trapezoid1.getD 0 ac0)) = true := by
  decide +kernel

theorem row1 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 1 0) n1
      (fun p => eqAc p (trapezoid1.getD 1 ac0)) = true := by
  decide +kernel

theorem row2 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 2 0) n2
      (fun p => eqAc p (trapezoid1.getD 2 ac0)) = true := by
  decide +kernel

theorem row3 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 3 0) n3
      (fun p => eqAc p (trapezoid1.getD 3 ac0)) = true := by
  decide +kernel

theorem row4 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 4 0) n4
      (fun p => eqAc p (trapezoid1.getD 4 ac0)) = true := by
  decide +kernel

theorem row5 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 5 0) n5
      (fun p => eqAc p (trapezoid1.getD 5 ac0)) = true := by
  decide +kernel

theorem row6 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 6 0) n6
      (fun p => eqAc p (trapezoid1.getD 6 ac0)) = true := by
  decide +kernel

theorem row7 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 7 0) n7
      (fun p => eqAc p (trapezoid1.getD 7 ac0)) = true := by
  decide +kernel

theorem row8 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 8 0) n8
      (fun p => eqAc p (trapezoid1.getD 8 ac0)) = true := by
  decide +kernel

theorem row9 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 9 0) n9
      (fun p => eqAc p (trapezoid1.getD 9 ac0)) = true := by
  decide +kernel

theorem row10 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 10 0) n10
      (fun p => eqAc p (trapezoid1.getD 10 ac0)) = true := by
  decide +kernel

theorem row11 :
    trR4 1 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 11 0) n11
      (fun p => eqAc p (trapezoid1.getD 11 ac0)) = true := by
  decide +kernel


end Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A

#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row0
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row1
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row2
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row3
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row4
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row5
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row6
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row7
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row8
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row9
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row10
#print axioms Bolza.KYFiniteReplay.Order22TrialRun013Trapezoid1A.row11
