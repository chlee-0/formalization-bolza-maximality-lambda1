/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleData
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0

/-! Kernel checks for shared triangle rows 1–11. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA

open LengthTaylor

open LengthTaylor.Certificate (ps)
open TriangleData

theorem row1 :
    tgTab ps (ps.getD 1 (Ba.i 0, Ba.i 0)) n1 = true := by
  decide +kernel

theorem row2 :
    tgTab ps (ps.getD 2 (Ba.i 0, Ba.i 0)) n2 = true := by
  decide +kernel

theorem row3 :
    tgTab ps (ps.getD 3 (Ba.i 0, Ba.i 0)) n3 = true := by
  decide +kernel

theorem row4 :
    tgTab ps (ps.getD 4 (Ba.i 0, Ba.i 0)) n4 = true := by
  decide +kernel

theorem row5 :
    tgTab ps (ps.getD 5 (Ba.i 0, Ba.i 0)) n5 = true := by
  decide +kernel

theorem row6 :
    tgTab ps (ps.getD 6 (Ba.i 0, Ba.i 0)) n6 = true := by
  decide +kernel

theorem row7 :
    tgTab ps (ps.getD 7 (Ba.i 0, Ba.i 0)) n7 = true := by
  decide +kernel

theorem row8 :
    tgTab ps (ps.getD 8 (Ba.i 0, Ba.i 0)) n8 = true := by
  decide +kernel

theorem row9 :
    tgTab ps (ps.getD 9 (Ba.i 0, Ba.i 0)) n9 = true := by
  decide +kernel

theorem row10 :
    tgTab ps (ps.getD 10 (Ba.i 0, Ba.i 0)) n10 = true := by
  decide +kernel

theorem row11 :
    tgTab ps (ps.getD 11 (Ba.i 0, Ba.i 0)) n11 = true := by
  decide +kernel

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row1
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row2
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row3
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row4
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row5
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row6
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row7
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row8
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row9
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row10
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckA.row11
