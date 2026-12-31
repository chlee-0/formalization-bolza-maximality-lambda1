/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.TrialPackedBlock
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.NodeTables
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0Row0
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate

/-! Verify the physical node enclosures for the first trapezoid row.
The check uses the shared fitted rule. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0Row0

open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block000 (L y0 t0 c rd)
open Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Model (Nf)

set_option maxHeartbeats 2000000 in
/-- The stored accumulator encloses the residual sums for the first row.
The real node enclosures enter through `TabT` for this row. -/
theorem residual {ξ : Fin 3 → ℝ} (hξ : ∀ i, |ξ i| ≤ 1) {T l u : ℝ}
    (hL : L.ok ξ T) (hy : M ξ 5 y0 (ch4 l)) (ht : M ξ 5 t0 (th4 l))
    (hl : Ne (c 0) rd (ξ 0) l) (hLen : |l| ≤ 4) {ns : List (Nw × Nf)}
    (hNodes : TabT [(r.getD 0 0, n0)] [(u, ns)]) :
    List.Forall₂ (Res ξ) [s0_0] (trN T l [(u, ns)]) := by
  have checkedRow : TrC4 0 (c 0) rd L y0 t0 [(r.getD 0 0, n0)] [s0_0] :=
    ⟨R0, j0, prepare_ok, .cons evaluate_ok .nil⟩
  exact checkedRow.ok hξ hL hy ht hl hLen hNodes

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0Row0

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0Row0.residual

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0

open LengthTaylor
open LengthTaylor.Certificate (leg ps ps_eq)
open LengthTaylor.Certificate.Block000 (L y0 t0 c rd)
open LengthMap (trW)
open TrialTaylor.Rule (nf)
open Trapezoid0Row0 (r n0 s0_0)

private def first : Ba × Ba := ps.headD (Ba.i 0, Ba.i 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem node_check : trTab 0 ps first (r.getD 0 0) n0 = true := by
  decide +kernel

/-- The same fitted Legendre nodes are enclosed in the ball list used
by the length and trial certificates. -/
theorem fitted_node_balls {nd wg : Fin 23 → ℝ}
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    (hFit : List.Forall₂ (fun t i => Fit t (nd i) (wg i)) leg (List.ofFn id)) :
    List.Forall₂ In2 ps (cols nd wg) := by
  rw [← ps_eq, cols,
    show (List.ofFn fun i => ((1 + nd i) / 2, wg i / 2)) =
        (List.ofFn fun i : Fin 23 => i).map (fun i => ((1 + nd i) / 2, wg i / 2)) by
      rw [List.map_ofFn]; rfl,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hFit.imp fun _ i fit => rowBall_ok fit (hn i)

theorem node_table {nd wg : Fin 23 → ℝ}
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    (hFit : List.Forall₂ (fun t i => Fit t (nd i) (wg i)) leg (List.ofFn id)) :
    TabT [(r.getD 0 0, n0)] [((1 + nd 0) / 2,
      (cols nd wg).map fun q => (trW q.1, nf (some 0) ((1 + nd 0) / 2, wg 0 / 2) q))] := by
  have hCols := fitted_node_balls hn hFit
  have hFirst : In2 first ((1 + nd 0) / 2, wg 0 / 2) := by
    have h := hCols
    rw [cols, List.ofFn_succ] at h
    change List.Forall₂ In2 (first :: ps.tail) (((1 + nd 0) / 2, wg 0 / 2) :: _) at h
    cases h with
    | cons h _ => exact h
  exact .cons (trTab_ok hCols hFirst node_check) .nil

/-- The checked first-row accumulator on the fitted physical rule. -/
theorem physical_residual {nd wg : Fin 23 → ℝ}
    (hn : ∀ i, nd i ∈ Set.Icc (-1 : ℝ) 1)
    (hFit : List.Forall₂ (fun t i => Fit t (nd i) (wg i)) leg (List.ofFn id))
    {ξ : Fin 3 → ℝ} (hξ : ∀ i, |ξ i| ≤ 1) {T l : ℝ}
    (hL : L.ok ξ T) (hy : M ξ 5 y0 (ch4 l)) (ht : M ξ 5 t0 (th4 l))
    (hl : Ne (c 0) rd (ξ 0) l) (hLen : |l| ≤ 4) :
    List.Forall₂ (Res ξ) [s0_0] (trN T l [((1 + nd 0) / 2,
      (cols nd wg).map fun q => (trW q.1, nf (some 0) ((1 + nd 0) / 2, wg 0 / 2) q))]) :=
  Trapezoid0Row0.residual hξ hL hy ht hl hLen (node_table hn hFit)

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0.node_check
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0.node_table
#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.Block000.Trapezoid0PhysicalRow0.physical_residual
