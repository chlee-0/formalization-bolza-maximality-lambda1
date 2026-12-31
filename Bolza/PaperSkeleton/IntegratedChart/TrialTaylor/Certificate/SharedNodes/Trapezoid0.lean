/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0CheckA
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0CheckB

/-! The first complete shared trapezoid table on the fitted rule. -/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0

open LengthTaylor

open LengthTaylor.Certificate (leg ps)
open Block000.Trapezoid0Row0 (r n0)
open Trapezoid0Data

/-- The 23 rows in the order of the fitted rule. -/
def rows : List (ℤ × List Nt) :=
  [(r.getD 0 0, n0), (r.getD 1 0, n1), (r.getD 2 0, n2),
   (r.getD 3 0, n3), (r.getD 4 0, n4), (r.getD 5 0, n5),
   (r.getD 6 0, n6), (r.getD 7 0, n7), (r.getD 8 0, n8),
   (r.getD 9 0, n9), (r.getD 10 0, n10), (r.getD 11 0, n11),
   (r.getD 12 0, n12), (r.getD 13 0, n13), (r.getD 14 0, n14),
   (r.getD 15 0, n15), (r.getD 16 0, n16), (r.getD 17 0, n17),
   (r.getD 18 0, n18), (r.getD 19 0, n19), (r.getD 20 0, n20),
   (r.getD 21 0, n21), (r.getD 22 0, n22)]

set_option maxHeartbeats 4000000 in
private theorem checks :
    List.Forall₂ (fun p t => trTab 0 ps p t.1 t.2 = true) ps rows := by
  refine .cons Block000.Trapezoid0PhysicalRow0.node_check ?_
  refine .cons Trapezoid0CheckA.row1 ?_
  refine .cons Trapezoid0CheckA.row2 ?_
  refine .cons Trapezoid0CheckA.row3 ?_
  refine .cons Trapezoid0CheckA.row4 ?_
  refine .cons Trapezoid0CheckA.row5 ?_
  refine .cons Trapezoid0CheckA.row6 ?_
  refine .cons Trapezoid0CheckA.row7 ?_
  refine .cons Trapezoid0CheckA.row8 ?_
  refine .cons Trapezoid0CheckA.row9 ?_
  refine .cons Trapezoid0CheckA.row10 ?_
  refine .cons Trapezoid0CheckA.row11 ?_
  refine .cons Trapezoid0CheckB.row12 ?_
  refine .cons Trapezoid0CheckB.row13 ?_
  refine .cons Trapezoid0CheckB.row14 ?_
  refine .cons Trapezoid0CheckB.row15 ?_
  refine .cons Trapezoid0CheckB.row16 ?_
  refine .cons Trapezoid0CheckB.row17 ?_
  refine .cons Trapezoid0CheckB.row18 ?_
  refine .cons Trapezoid0CheckB.row19 ?_
  refine .cons Trapezoid0CheckB.row20 ?_
  refine .cons Trapezoid0CheckB.row21 ?_
  exact .cons Trapezoid0CheckB.row22 .nil

theorem table {nd wg : Fin 23 → ℝ}
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    (hFit : List.Forall₂ (fun t i => Fit t (nd i) (wg i)) leg (List.ofFn id)) :
    TabT rows (LengthMap.Reduced.nT nd wg 0) :=
  tabT_ok (Block000.Trapezoid0PhysicalRow0.fitted_node_balls hn hFit) checks

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid0.table
