/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.TrianglePhysicalRow0
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.TrialPackedBlock
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle
import Bolza.KYFiniteReplay.Order22TrialRun000TriangleA
import Bolza.KYFiniteReplay.Order22TrialRun000TriangleB

/-! The block 000 accumulator run on the shared triangle nodes. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialTriangleRow000

open PaperSkeleton.IntegratedChart
open LengthTaylor
open LengthTaylor.Certificate (leg)
open LengthTaylor.Certificate.Block000 (L iD y0 y1 y2)
open LengthMap (tgW)
open TrialTaylor.Rule (nf)
open TrialTaylor.Certificate.Block000.TrianglePhysicalRow0 (n0 node_table)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem evaluate_ok :
    rowS (tgStep weight c22 c12 c11 density) n0 (fun a => eqAc a accumulator) = true := by
  decide +kernel

/-- The first triangle row of the fitted rule has the stored residual. -/
theorem physical_residual {nd wg : Fin 23 → ℝ}
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    (hFit : List.Forall₂ (fun t i => Fit t (nd i) (wg i)) leg (List.ofFn id))
    {ξ : Fin 3 → ℝ} (hξ : ∀ i, |ξ i| ≤ 1) {T δ Y0 Y1 Y2 : ℝ}
    (hL : L.ok ξ T) (hD : M ξ 5 iD δ)
    (h0 : M ξ 5 y0 Y0) (h1 : M ξ 5 y1 Y1) (h2 : M ξ 5 y2 Y2) :
    List.Forall₂ (Res ξ) [accumulator]
      (tgN T δ (4 * Y0) (4 * Y1) (4 * Y2)
        [(cols nd wg).map fun q =>
          (tgW ((1 + nd 0) / 2) q.1, nf none ((1 + nd 0) / 2, wg 0 / 2) q)]) := by
  have checkedRow : TgC4 L iD y0 y1 y2 [n0] [accumulator] :=
    ⟨weight, c22, c12, c11, density, prepare_ok, .cons evaluate_ok .nil⟩
  exact checkedRow.ok hξ hL hD h0 h1 h2 (node_table hn hFit)

end Bolza.KYFiniteReplay.Order22TrialTriangleRow000

#print axioms Bolza.KYFiniteReplay.Order22TrialTriangleRow000.evaluate_ok
#print axioms Bolza.KYFiniteReplay.Order22TrialTriangleRow000.physical_residual

namespace Bolza.KYFiniteReplay.Order22TrialRun000Triangle

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor

open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes.Triangle (rows)
open Order22TrialResidual000 (triangle)
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block000 (L iD y0 y1 y2)
open Order22TrialTriangleRow000 (weight c22 c12 c11 density prepare_ok evaluate_ok)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checkedRun : TgC4 L iD y0 y1 y2 rows triangle := by
  refine ⟨weight, c22, c12, c11, density, prepare_ok, ?_⟩
  refine .cons evaluate_ok ?_
  refine .cons Order22TrialRun000TriangleA.row1 ?_
  refine .cons Order22TrialRun000TriangleA.row2 ?_
  refine .cons Order22TrialRun000TriangleA.row3 ?_
  refine .cons Order22TrialRun000TriangleA.row4 ?_
  refine .cons Order22TrialRun000TriangleA.row5 ?_
  refine .cons Order22TrialRun000TriangleA.row6 ?_
  refine .cons Order22TrialRun000TriangleA.row7 ?_
  refine .cons Order22TrialRun000TriangleA.row8 ?_
  refine .cons Order22TrialRun000TriangleA.row9 ?_
  refine .cons Order22TrialRun000TriangleA.row10 ?_
  refine .cons Order22TrialRun000TriangleA.row11 ?_
  refine .cons Order22TrialRun000TriangleB.row12 ?_
  refine .cons Order22TrialRun000TriangleB.row13 ?_
  refine .cons Order22TrialRun000TriangleB.row14 ?_
  refine .cons Order22TrialRun000TriangleB.row15 ?_
  refine .cons Order22TrialRun000TriangleB.row16 ?_
  refine .cons Order22TrialRun000TriangleB.row17 ?_
  refine .cons Order22TrialRun000TriangleB.row18 ?_
  refine .cons Order22TrialRun000TriangleB.row19 ?_
  refine .cons Order22TrialRun000TriangleB.row20 ?_
  refine .cons Order22TrialRun000TriangleB.row21 ?_
  exact .cons Order22TrialRun000TriangleB.row22 .nil

end Bolza.KYFiniteReplay.Order22TrialRun000Triangle

#print axioms Bolza.KYFiniteReplay.Order22TrialRun000Triangle.checkedRun
