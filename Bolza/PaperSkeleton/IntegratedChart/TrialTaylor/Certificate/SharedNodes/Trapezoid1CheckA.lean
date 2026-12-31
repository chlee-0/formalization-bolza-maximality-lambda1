/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1Data
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0

/-! Kernel checks for shared trapezoid1 rows 0–11. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000000
namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA

open LengthTaylor

open LengthTaylor.Certificate (ps)
open Trapezoid1Data
open Block000.Trapezoid0Row0 (r)

theorem row0 :
    trTab 1 ps (ps.getD 0 (Ba.i 0, Ba.i 0)) (r.getD 0 0) n0 = true := by
  decide +kernel

theorem row1 :
    trTab 1 ps (ps.getD 1 (Ba.i 0, Ba.i 0)) (r.getD 1 0) n1 = true := by
  decide +kernel

theorem row2 :
    trTab 1 ps (ps.getD 2 (Ba.i 0, Ba.i 0)) (r.getD 2 0) n2 = true := by
  decide +kernel

theorem row3 :
    trTab 1 ps (ps.getD 3 (Ba.i 0, Ba.i 0)) (r.getD 3 0) n3 = true := by
  decide +kernel

theorem row4 :
    trTab 1 ps (ps.getD 4 (Ba.i 0, Ba.i 0)) (r.getD 4 0) n4 = true := by
  decide +kernel

theorem row5 :
    trTab 1 ps (ps.getD 5 (Ba.i 0, Ba.i 0)) (r.getD 5 0) n5 = true := by
  decide +kernel

theorem row6 :
    trTab 1 ps (ps.getD 6 (Ba.i 0, Ba.i 0)) (r.getD 6 0) n6 = true := by
  decide +kernel

theorem row7 :
    trTab 1 ps (ps.getD 7 (Ba.i 0, Ba.i 0)) (r.getD 7 0) n7 = true := by
  decide +kernel

theorem row8 :
    trTab 1 ps (ps.getD 8 (Ba.i 0, Ba.i 0)) (r.getD 8 0) n8 = true := by
  decide +kernel

theorem row9 :
    trTab 1 ps (ps.getD 9 (Ba.i 0, Ba.i 0)) (r.getD 9 0) n9 = true := by
  decide +kernel

theorem row10 :
    trTab 1 ps (ps.getD 10 (Ba.i 0, Ba.i 0)) (r.getD 10 0) n10 = true := by
  decide +kernel

theorem row11 :
    trTab 1 ps (ps.getD 11 (Ba.i 0, Ba.i 0)) (r.getD 11 0) n11 = true := by
  decide +kernel

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row0
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row1
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row2
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row3
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row4
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row5
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row6
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row7
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row8
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row9
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row10
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Trapezoid1CheckA.row11
