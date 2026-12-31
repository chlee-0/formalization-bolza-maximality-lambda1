/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleData
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0

/-! Kernel checks for shared triangle rows 12–22. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB

open LengthTaylor

open LengthTaylor.Certificate (ps)
open TriangleData

theorem row12 :
    tgTab ps (ps.getD 12 (Ba.i 0, Ba.i 0)) n12 = true := by
  decide +kernel

theorem row13 :
    tgTab ps (ps.getD 13 (Ba.i 0, Ba.i 0)) n13 = true := by
  decide +kernel

theorem row14 :
    tgTab ps (ps.getD 14 (Ba.i 0, Ba.i 0)) n14 = true := by
  decide +kernel

theorem row15 :
    tgTab ps (ps.getD 15 (Ba.i 0, Ba.i 0)) n15 = true := by
  decide +kernel

theorem row16 :
    tgTab ps (ps.getD 16 (Ba.i 0, Ba.i 0)) n16 = true := by
  decide +kernel

theorem row17 :
    tgTab ps (ps.getD 17 (Ba.i 0, Ba.i 0)) n17 = true := by
  decide +kernel

theorem row18 :
    tgTab ps (ps.getD 18 (Ba.i 0, Ba.i 0)) n18 = true := by
  decide +kernel

theorem row19 :
    tgTab ps (ps.getD 19 (Ba.i 0, Ba.i 0)) n19 = true := by
  decide +kernel

theorem row20 :
    tgTab ps (ps.getD 20 (Ba.i 0, Ba.i 0)) n20 = true := by
  decide +kernel

theorem row21 :
    tgTab ps (ps.getD 21 (Ba.i 0, Ba.i 0)) n21 = true := by
  decide +kernel

theorem row22 :
    tgTab ps (ps.getD 22 (Ba.i 0, Ba.i 0)) n22 = true := by
  decide +kernel

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row12
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row13
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row14
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row15
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row16
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row17
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row18
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row19
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row20
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row21
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.TriangleCheckB.row22
