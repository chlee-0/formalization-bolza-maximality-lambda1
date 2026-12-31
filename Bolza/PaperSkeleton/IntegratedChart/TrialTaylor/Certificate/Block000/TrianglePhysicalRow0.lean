/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleData
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0

/-! The first physical triangle row from the shared trial tables. -/

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.TrianglePhysicalRow0

open LengthTaylor
open LengthTaylor.Certificate (leg ps)
open LengthMap (tgW)
open TrialTaylor.Rule (nf)

private def first : Ba × Ba := ps.headD (Ba.i 0, Ba.i 0)
private def second : Ba × Ba := ps.getD 1 (Ba.i 0, Ba.i 0)

set_option maxHeartbeats 1000000000 in
theorem node_check : tgTab ps first n0 = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
theorem wrong_node_check : tgTab ps second n0 = false := by
  decide +kernel

theorem node_table {nd wg : Fin 23 → ℝ}
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    (hFit : List.Forall₂ (fun t i => Fit t (nd i) (wg i)) leg (List.ofFn id)) :
    TabG [n0] [(cols nd wg).map fun q =>
      (tgW ((1 + nd 0) / 2) q.1, nf none ((1 + nd 0) / 2, wg 0 / 2) q)] := by
  have hCols := Trapezoid0PhysicalRow0.fitted_node_balls hn hFit
  have hFirst : In2 first ((1 + nd 0) / 2, wg 0 / 2) := by
    have h := hCols
    rw [cols, List.ofFn_succ] at h
    change List.Forall₂ In2 (first :: ps.tail) (((1 + nd 0) / 2, wg 0 / 2) :: _) at h
    cases h with
    | cons h _ => exact h
  exact .cons (tgTab_ok hCols hFirst node_check) .nil

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.TrianglePhysicalRow0

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.TrianglePhysicalRow0.node_check
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.TrianglePhysicalRow0.wrong_node_check
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.TrianglePhysicalRow0.node_table
