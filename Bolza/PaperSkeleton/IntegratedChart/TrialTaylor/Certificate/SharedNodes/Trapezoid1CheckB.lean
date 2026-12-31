/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1Data
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0

/-! Kernel checks for shared trapezoid1 rows 12–22. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB

open LengthTaylor

open LengthTaylor.Certificate (ps)
open Trapezoid1Data
open Block000.Trapezoid0Row0 (r)

theorem row12 :
    trTab 1 ps (ps.getD 12 (Ba.i 0, Ba.i 0)) (r.getD 12 0) n12 = true := by
  decide +kernel

theorem row13 :
    trTab 1 ps (ps.getD 13 (Ba.i 0, Ba.i 0)) (r.getD 13 0) n13 = true := by
  decide +kernel

theorem row14 :
    trTab 1 ps (ps.getD 14 (Ba.i 0, Ba.i 0)) (r.getD 14 0) n14 = true := by
  decide +kernel

theorem row15 :
    trTab 1 ps (ps.getD 15 (Ba.i 0, Ba.i 0)) (r.getD 15 0) n15 = true := by
  decide +kernel

theorem row16 :
    trTab 1 ps (ps.getD 16 (Ba.i 0, Ba.i 0)) (r.getD 16 0) n16 = true := by
  decide +kernel

theorem row17 :
    trTab 1 ps (ps.getD 17 (Ba.i 0, Ba.i 0)) (r.getD 17 0) n17 = true := by
  decide +kernel

theorem row18 :
    trTab 1 ps (ps.getD 18 (Ba.i 0, Ba.i 0)) (r.getD 18 0) n18 = true := by
  decide +kernel

theorem row19 :
    trTab 1 ps (ps.getD 19 (Ba.i 0, Ba.i 0)) (r.getD 19 0) n19 = true := by
  decide +kernel

theorem row20 :
    trTab 1 ps (ps.getD 20 (Ba.i 0, Ba.i 0)) (r.getD 20 0) n20 = true := by
  decide +kernel

theorem row21 :
    trTab 1 ps (ps.getD 21 (Ba.i 0, Ba.i 0)) (r.getD 21 0) n21 = true := by
  decide +kernel

theorem row22 :
    trTab 1 ps (ps.getD 22 (Ba.i 0, Ba.i 0)) (r.getD 22 0) n22 = true := by
  decide +kernel

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row12
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row13
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row14
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row15
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row16
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row17
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row18
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row19
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row20
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row21
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckB.row22
