/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeDirectionCapTransferBase
public import Bolza.GeneratorBeltramiAction
public import Bolza.NativeTraceCovariance
public import Bolza.NativeChamberSheetBudgets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The three holomorphic generators and the hyperelliptic sheet swap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeDirectionCapTransferGenerators

open GluedCurve GeneratorTransport
open NativeTraceCovariance (axes axes_index)
open NativeDirectionCapTransferBase (directionSq directionSq_eq_source sq_of_phase)

variable (G : WPNativeBolzaEvaluation.Geometry)

/-- Each generator permutes the three squared norms by its source axis permutation. -/
theorem generator_sq (g : Generator) (k : Fin 3) (p : Space) :
    directionSq G k (g.homeomorph p) = directionSq G (axes g k) p := by
  obtain ⟨phase, hPhase, _, h⟩ :=
    GeneratorBeltramiAction.cell_beltrami_at G MeasurableFrame.canonicalCover g p
  have hSign : g.sign k ^ 2 = 1 := by
    cases g <;> fin_cases k <;> norm_num [Generator.sign, Octahedral.charX, Octahedral.charZ]
  rw [directionSq_eq_source, directionSq_eq_source, axes_index]
  exact sq_of_phase hPhase hSign (h k)

/-- The square of the reciprocal generator preserves each squared norm. -/
theorem deck_sq (k : Fin 3) (p : Space) :
    directionSq G k (NativeChamberSheetBudgets.hyperellipticDiffeo p) = directionSq G k p := by
  rw [NativeChamberSheetBudgets.hyperellipticDiffeo_apply]
  change directionSq G k (Generator.reciprocal.homeomorph (Generator.reciprocal.homeomorph p)) =
    directionSq G k p
  exact (generator_sq G .reciprocal k _).trans (generator_sq G .reciprocal k p)

end Bolza.NativeDirectionCapTransferGenerators
