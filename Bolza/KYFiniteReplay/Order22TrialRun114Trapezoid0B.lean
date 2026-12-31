/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0Data
import Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0Models
import Bolza.KYFiniteReplay.Order22TrialResidual114
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0Row0

/-! Block 114 trapezoid0 accumulator checks, rows 12–22. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000

namespace Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0Data
open Order22TrialResidual114 (trapezoid0)
open Order22TrialRun114Trapezoid0Models (rowModel density)
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block114 (L c rd)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0Row0 (r n0)

theorem row12 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 12 0) n12
      (fun p => eqAc p (trapezoid0.getD 12 ac0)) = true := by
  decide +kernel

theorem row13 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 13 0) n13
      (fun p => eqAc p (trapezoid0.getD 13 ac0)) = true := by
  decide +kernel

theorem row14 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 14 0) n14
      (fun p => eqAc p (trapezoid0.getD 14 ac0)) = true := by
  decide +kernel

theorem row15 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 15 0) n15
      (fun p => eqAc p (trapezoid0.getD 15 ac0)) = true := by
  decide +kernel

theorem row16 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 16 0) n16
      (fun p => eqAc p (trapezoid0.getD 16 ac0)) = true := by
  decide +kernel

theorem row17 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 17 0) n17
      (fun p => eqAc p (trapezoid0.getD 17 ac0)) = true := by
  decide +kernel

theorem row18 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 18 0) n18
      (fun p => eqAc p (trapezoid0.getD 18 ac0)) = true := by
  decide +kernel

theorem row19 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 19 0) n19
      (fun p => eqAc p (trapezoid0.getD 19 ac0)) = true := by
  decide +kernel

theorem row20 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 20 0) n20
      (fun p => eqAc p (trapezoid0.getD 20 ac0)) = true := by
  decide +kernel

theorem row21 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 21 0) n21
      (fun p => eqAc p (trapezoid0.getD 21 ac0)) = true := by
  decide +kernel

theorem row22 :
    trR4 0 (c 1) rd (L.ka.tr 5) (L.iT.tr 5) density rowModel (r.getD 22 0) n22
      (fun p => eqAc p (trapezoid0.getD 22 ac0)) = true := by
  decide +kernel


end Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B

#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row12
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row13
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row14
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row15
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row16
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row17
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row18
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row19
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row20
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row21
#print axioms Bolza.KYFiniteReplay.Order22TrialRun114Trapezoid0B.row22
