/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesBandHeight

/-- Rescale a band into the lower or upper half of the joined annulus. -/
noncomputable def height (upper : Bool) (t : unitInterval) : unitInterval :=
  ⟨((t : ℝ) + (if upper then 1 else 0)) / 2, by
    have h₀ := t.property.1
    have h₁ := t.property.2
    cases upper
    · change (0 : ℝ) ≤ ((t : ℝ) + 0) / 2 ∧ ((t : ℝ) + 0) / 2 ≤ 1
      exact ⟨by linarith, by linarith⟩
    · change (0 : ℝ) ≤ ((t : ℝ) + 1) / 2 ∧ ((t : ℝ) + 1) / 2 ≤ 1
      exact ⟨by linarith, by linarith⟩⟩

theorem height_continuous (upper : Bool) : Continuous (height upper) :=
  ((continuous_subtypeVal.add continuous_const).div_const 2).subtype_mk _

theorem height_injective (upper : Bool) : Function.Injective (height upper) := by
  intro s t h
  have he := congrArg (fun u : unitInterval => (u : ℝ)) h
  change ((s : ℝ) + (if upper then 1 else 0)) / 2 =
    ((t : ℝ) + (if upper then 1 else 0)) / 2 at he
  exact Subtype.ext (by linarith)

theorem height_cover (t : unitInterval) : ∃ (upper : Bool) (s : unitInterval), height upper s = t := by
  have h₀ := t.property.1
  have h₁ := t.property.2
  by_cases h : (t : ℝ) ≤ 1 / 2
  · refine ⟨false, ⟨2 * (t : ℝ), by constructor <;> linarith⟩, Subtype.ext ?_⟩
    change (2 * (t : ℝ) + 0) / 2 = (t : ℝ)
    linarith
  · have ht := lt_of_not_ge h
    refine ⟨true, ⟨2 * (t : ℝ) - 1, by constructor <;> linarith⟩, Subtype.ext ?_⟩
    change (2 * (t : ℝ) - 1 + 1) / 2 = (t : ℝ)
    linarith

theorem height_join_iff (s t : unitInterval) :
    height false s = height true t ↔ s = 1 ∧ t = 0 := by
  constructor
  · intro h
    have he : ((s : ℝ) + 0) / 2 = ((t : ℝ) + 1) / 2 :=
      congrArg (fun u : unitInterval => (u : ℝ)) h
    exact ⟨Subtype.ext (by change (s : ℝ) = 1; linarith [s.property.2, t.property.1]),
      Subtype.ext (by change (t : ℝ) = 0; linarith [s.property.2, t.property.1])⟩
  · rintro ⟨rfl, rfl⟩
    exact Subtype.ext (by change ((1 : ℝ) + 0) / 2 = (0 + 1) / 2; norm_num)

end Bolza.G4TorusSidesBandHeight
