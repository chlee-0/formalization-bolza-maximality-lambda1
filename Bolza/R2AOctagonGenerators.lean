/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2AOctagonGenerators.MatrixRelations
public import Bolza.R2AOctagonGenerators.SidePairings
public import Bolza.R2AOctagonGenerators.CyclicKernel
import Mathlib.Tactic.FinCases

/-! The exact generators and the abstract kernel step for the octagon construction.

The construction refers to the cited
identification of the Bolza curve with the opposite-side octagon quotient.
The concrete triangle presentation, realization of the character, and comparison
with the Bolza curve remain subsequent steps.
-/

@[expose] public section
noncomputable section

namespace Bolza.R2AOctagonGenerators

open scoped MatrixGroups
open Bolza.BolzaQuaternionOrder
open Bolza.R2AOctagonGenerators.MatrixBase
open Bolza.R2AOctagonGenerators.SidePairings

/-- The existing quaternion-order subgroup uses exactly these four conjugates. -/
theorem lambdaB_eq_closure :
    lambdaB = Subgroup.closure
      (Set.range fun j : Fin 4 => (R ^ j.val)⁻¹ * D * R ^ j.val) := by
  unfold lambdaB
  apply congrArg Subgroup.closure
  ext g
  simp only [sides, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, g0_eq_conj.symm⟩
    · exact ⟨1, g1_eq_conj.symm⟩
    · exact ⟨2, g2_eq_conj.symm⟩
    · exact ⟨3, g3_eq_conj.symm⟩
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl g0_eq_conj.symm
    · exact Or.inr (Or.inl g1_eq_conj.symm)
    · exact Or.inr (Or.inr (Or.inl g2_eq_conj.symm))
    · exact Or.inr (Or.inr (Or.inr g3_eq_conj.symm))

end Bolza.R2AOctagonGenerators
