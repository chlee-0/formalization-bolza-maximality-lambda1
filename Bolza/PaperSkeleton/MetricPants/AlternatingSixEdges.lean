/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPants.Gluing
import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.AlternatingSixEdges

open HyperbolicPants.Gluing

/-- Place cuff data on even indices and seam data on the intervening
odd indices in the model's six-edge order. -/
def alternate {Y : Type*} (cuff seam : Fin 3 → Y) (j : Fin 6) : Y :=
  let i : Fin 3 := ⟨j.val / 2, by omega⟩
  if j.val % 2 = 0 then cuff i else seam i

@[simp]
theorem alternate_cuff {Y : Type*} (cuff seam : Fin 3 → Y) (i : Fin 3) :
    alternate cuff seam (cuffIndex i) = cuff i := by fin_cases i <;> rfl

@[simp]
theorem alternate_seam {Y : Type*} (cuff seam : Fin 3 → Y) (i : Fin 3) :
    alternate cuff seam (seamIndex i) = seam i := by fin_cases i <;> rfl

theorem cuff_or_seam (j : Fin 6) : (∃ i, j = cuffIndex i) ∨ (∃ i, j = seamIndex i) := by
  fin_cases j
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨2, rfl⟩

theorem seamIndex_next (i : Fin 3) : seamIndex i + 1 = cuffIndex (i + 1) := by
  fin_cases i <;> rfl

end Bolza.PaperSkeleton.MetricPants.AlternatingSixEdges
