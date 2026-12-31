/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.Matching
public import Bolza.SphereGeneratorAction
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.CycleEdges

open Set
open Matching (edge)
open SphereMarking (Sphere)

def cycle : Sphere ≃ₜ Sphere := SphereGeneratorAction.sphereAction .cycle

/-- In the fixed marking, the sphere three-cycle carries edge 01 to 23,
then to 45, then back to 01. -/
theorem cycle_edge (i : Fin 3) : cycle '' edge i = edge (i + 1) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    fin_cases i <;> exact hq
  · intro hp
    refine ⟨cycle.symm p, ?_, cycle.apply_symm_apply p⟩
    fin_cases i <;> exact hp

end Bolza.PaperSkeleton.BolzaFN.C7Theta.CycleEdges
