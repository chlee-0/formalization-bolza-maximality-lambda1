/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorFlatBoundary
public import Bolza.HyperbolicPants.Gluing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorFlatSeams

open Set
open HyperbolicPants.Gluing (seamIndex cuffIndex)
open HyperellipticQuotientG9SeparatorHalfRectangle (flatHalf)
open HyperellipticQuotientG9SeparatorFlatBoundary

/-- The three marked seam arcs are the two bottom intervals and the
top interval, in the alternating hexagon order. -/
theorem flat_seams_iff (p : flatHalf) :
    ((p.val.2 = 0 ∧ (1 / 2 : ℝ) ≤ |p.val.1 - 1|) ∨ p.val.2 = 1) ↔
      ∃ (i : Fin 3) (t : unitInterval), side (seamIndex i) t = p.val := by
  constructor
  · rintro (⟨hy, hx⟩ | hy)
    · rw [le_abs'] at hx
      rcases hx with hx | hx
      · let t : unitInterval := ⟨1 - 2 * p.val.1,
          ⟨by linarith, by linarith [p.property.1.1]⟩⟩
        refine ⟨0, t, ?_⟩
        change side 1 t = p.val
        rw [(side_values t).2.1]
        exact Prod.ext (by dsimp [t]; linarith) hy.symm
      · let t : unitInterval := ⟨2 * (2 - p.val.1),
          ⟨by linarith [p.property.1.2], by linarith⟩⟩
        refine ⟨2, t, ?_⟩
        change side 5 t = p.val
        rw [(side_values t).2.2.2.2.2]
        exact Prod.ext (by dsimp [t]; linarith) hy.symm
    · let t : unitInterval := ⟨p.val.1 / 2,
        ⟨by linarith [p.property.1.1], by linarith [p.property.1.2]⟩⟩
      refine ⟨1, t, ?_⟩
      change side 3 t = p.val
      rw [(side_values t).2.2.2.1]
      exact Prod.ext (by dsimp [t]; linarith) hy.symm
  · rintro ⟨i, t, h⟩
    rw [← h]
    fin_cases i
    · change ((side 1 t).2 = 0 ∧ (1 / 2 : ℝ) ≤ |(side 1 t).1 - 1|) ∨ (side 1 t).2 = 1
      rw [(side_values t).2.1]
      exact Or.inl ⟨rfl, le_abs'.mpr (Or.inl (by linarith [t.property.1]))⟩
    · change ((side 3 t).2 = 0 ∧ (1 / 2 : ℝ) ≤ |(side 3 t).1 - 1|) ∨ (side 3 t).2 = 1
      rw [(side_values t).2.2.2.1]
      exact Or.inr rfl
    · change ((side 5 t).2 = 0 ∧ (1 / 2 : ℝ) ≤ |(side 5 t).1 - 1|) ∨ (side 5 t).2 = 1
      rw [(side_values t).2.2.2.2.2]
      exact Or.inl ⟨rfl, le_abs'.mpr (Or.inr (by linarith [t.property.2]))⟩

/-- The two cut banks are the vertical cuff sides with opposite orientations. -/
theorem flat_cuff_values (t : unitInterval) :
    side (cuffIndex 1) t = (0, t.val) ∧ side (cuffIndex 2) t = (2, 1 - t.val) := by
  exact ⟨(side_values t).2.2.1, (side_values t).2.2.2.2.1⟩

end Bolza.HyperellipticQuotientG9SeparatorFlatSeams
