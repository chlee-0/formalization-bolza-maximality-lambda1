/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Base
import Mathlib.Tactic.Ring

/-! Reflection and shift identities before integration. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Parity

open TrialRows (Piece Plane)
open KYFiniteReplay.Analytic (Basis trialColumn)
open KYFiniteReplay.Basic (Trial)
open PaperSkeleton.Theta (Triple)
open LengthMap.Program (om Jl)
open Base

/-- In transported frame coordinates the sum of the two sheet densities
is the shifted even density and the unshifted odd density. -/
theorem two_sheet_density (l : Fin 3 → ℝ) (s : Piece) (x : Plane)
    (u : Triple) (z : Trial) (c : ℝ) :
    shiftedDensity l s x 1 (sheetJet false (trialColumn u z) s x) c +
      shiftedDensity l s x 1 (sheetJet true (trialColumn u z) s x) c =
    evenShift l (fun i => trialColumn u z (.inl i)) c s x +
      oddUnshifted l (fun i => trialColumn u z (.inr i)) s x := by
  let a := blockJet Sum.inl (fun i => trialColumn u z (.inl i)) s x
  let b := blockJet Sum.inr (fun i => trialColumn u z (.inr i)) s x
  change shiftedDensity l s x 1 (a + b) c + shiftedDensity l s x 1 (a - b) c =
    shiftedDensity l s x 2 a c + shiftedDensity l s x 2 b 0
  simp only [shiftedDensity, kinetic, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The native integral sees just the five even coefficients. -/
theorem two_sheet_mean_density (l : Fin 3 → ℝ) (s : Piece) (x : Plane)
    (u : Triple) (z : Trial) :
    areaDensity l s x * (sheetJet false (trialColumn u z) s x).1 +
      areaDensity l s x * (sheetJet true (trialColumn u z) s x).1 =
      mean (fun i => TrialRows.meanEntry l i s x) (fun i => trialColumn u z (.inl i)) := by
  let a := blockJet Sum.inl (fun i => trialColumn u z (.inl i)) s x
  let b := blockJet Sum.inr (fun i => trialColumn u z (.inr i)) s x
  change areaDensity l s x * (a.1 + b.1) + areaDensity l s x * (a.1 - b.1) = _
  calc
    _ = (2 * om s x * Jl l s x) * a.1 := by unfold areaDensity; ring
    _ = _ := by
      change (2 * om s x * Jl l s x) *
          (∑ i : Fin 5, trialColumn u z (.inl i) * (TrialRows.basisJet s x (.inl i)).1) = _
      unfold mean
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold TrialRows.meanEntry; ring

end Bolza.PaperSkeleton.IntegratedChart.TrialSquare.Parity
