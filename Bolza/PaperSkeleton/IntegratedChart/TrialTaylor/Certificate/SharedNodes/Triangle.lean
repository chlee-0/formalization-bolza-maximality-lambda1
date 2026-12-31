/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.TrianglePhysicalRow0

/-! The complete shared triangle table on the fitted rule. -/

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle

open LengthTaylor

open LengthTaylor.Certificate (leg ps)
open TriangleData
open Block000.TrianglePhysicalRow0 (n0)

/-- The 23 rows in fitted rule order. -/
def rows : List (List Nt) :=
  [n0, n1, n2,
   n3, n4, n5,
   n6, n7, n8,
   n9, n10, n11,
   n12, n13, n14,
   n15, n16, n17,
   n18, n19, n20,
   n21, n22]

set_option maxHeartbeats 4000000 in
private theorem checks :
    List.Forall₂ (fun p t => tgTab ps p t = true) ps rows := by
  refine .cons Block000.TrianglePhysicalRow0.node_check ?_
  refine .cons TriangleCheckA.row1 ?_
  refine .cons TriangleCheckA.row2 ?_
  refine .cons TriangleCheckA.row3 ?_
  refine .cons TriangleCheckA.row4 ?_
  refine .cons TriangleCheckA.row5 ?_
  refine .cons TriangleCheckA.row6 ?_
  refine .cons TriangleCheckA.row7 ?_
  refine .cons TriangleCheckA.row8 ?_
  refine .cons TriangleCheckA.row9 ?_
  refine .cons TriangleCheckA.row10 ?_
  refine .cons TriangleCheckA.row11 ?_
  refine .cons TriangleCheckB.row12 ?_
  refine .cons TriangleCheckB.row13 ?_
  refine .cons TriangleCheckB.row14 ?_
  refine .cons TriangleCheckB.row15 ?_
  refine .cons TriangleCheckB.row16 ?_
  refine .cons TriangleCheckB.row17 ?_
  refine .cons TriangleCheckB.row18 ?_
  refine .cons TriangleCheckB.row19 ?_
  refine .cons TriangleCheckB.row20 ?_
  refine .cons TriangleCheckB.row21 ?_
  exact .cons TriangleCheckB.row22 .nil

theorem table {nd wg : Fin 23 → ℝ}
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    (hFit : List.Forall₂ (fun t i => Fit t (nd i) (wg i)) leg (List.ofFn id)) :
    TabG rows (LengthMap.Reduced.nG nd wg) :=
  tabG_ok (Block000.Trapezoid0PhysicalRow0.fitted_node_balls hn hFit) checks

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle.table
