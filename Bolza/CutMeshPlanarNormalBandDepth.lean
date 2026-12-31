/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandHalfPatches
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalBandDepth

open Set
open CutMeshPlanarNormalBandHalfPatches

/-- Depth zero is the original rim side and depth one is the middle seam. -/
def bandDepth (right : Bool) (u : unitInterval) : unitInterval :=
  if right then
    ⟨1 - u.val / 2, by constructor <;> linarith [u.property.1, u.property.2]⟩
  else
    ⟨u.val / 2, by constructor <;> linarith [u.property.1, u.property.2]⟩

theorem bandDepth_continuous (right : Bool) : Continuous (bandDepth right) := by
  cases right
  · exact (continuous_subtypeVal.div_const (2 : ℝ)).subtype_mk _
  · exact (continuous_const.sub (continuous_subtypeVal.div_const (2 : ℝ))).subtype_mk _

theorem bandDepth_zero (right : Bool) : bandDepth right 0 = if right then 1 else 0 := by
  cases right <;> apply Subtype.ext <;> norm_num [bandDepth]

theorem bandDepth_one (right : Bool) : bandDepth right 1 = bandMiddle := by
  cases right <;> apply Subtype.ext <;> norm_num [bandDepth, bandMiddle]

theorem bandDepth_fibre (b c : Bool) (u v : unitInterval) :
    bandDepth b u = bandDepth c v ↔ (b = c ∧ u = v) ∨ (u = 1 ∧ v = 1) := by
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    have seam (hsum : u.val + v.val = 2) : u = 1 ∧ v = 1 := by
      have hu : u.val ≤ 1 := u.property.2
      have hv : v.val ≤ 1 := v.property.2
      constructor <;> apply Subtype.ext
      · change u.val = 1
        linarith only [hsum, hu, hv]
      · change v.val = 1
        linarith only [hsum, hu, hv]
    cases b <;> cases c
    · change u.val / 2 = v.val / 2 at hval
      exact Or.inl ⟨rfl, Subtype.ext (by linarith)⟩
    · change u.val / 2 = 1 - v.val / 2 at hval
      exact Or.inr (seam (by linarith only [hval]))
    · change 1 - u.val / 2 = v.val / 2 at hval
      exact Or.inr (seam (by linarith only [hval]))
    · change 1 - u.val / 2 = 1 - v.val / 2 at hval
      exact Or.inl ⟨rfl, Subtype.ext (by linarith)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [bandDepth_one, bandDepth_one]

theorem bandDepth_range (right : Bool) :
    range (bandDepth right) = {u | if right then bandMiddle ≤ u else u ≤ bandMiddle} := by
  ext u
  cases right
  · change u ∈ range (bandDepth false) ↔ u.val ≤ 1 / 2
    constructor
    · rintro ⟨v, rfl⟩
      change v.val / 2 ≤ 1 / 2
      linarith [v.property.2]
    · intro h
      let v : unitInterval := ⟨2 * u.val, by constructor <;> linarith [u.property.1]⟩
      refine ⟨v, Subtype.ext ?_⟩
      change (2 * u.val) / 2 = u.val
      linarith
  · change u ∈ range (bandDepth true) ↔ 1 / 2 ≤ u.val
    constructor
    · rintro ⟨v, rfl⟩
      change 1 / 2 ≤ 1 - v.val / 2
      linarith [v.property.2]
    · intro h
      let v : unitInterval := ⟨2 * (1 - u.val), by constructor <;> linarith [u.property.2]⟩
      refine ⟨v, Subtype.ext ?_⟩
      change 1 - (2 * (1 - u.val)) / 2 = u.val
      linarith

theorem bandDepth_on_rim (b : Bool) (u : unitInterval) :
    bandDepth b u = 0 ∨ bandDepth b u = 1 ↔ u = 0 := by
  constructor
  · intro h
    cases b
    · rcases h with h | h
      · have hv := congrArg Subtype.val h
        change u.val / 2 = 0 at hv
        exact Subtype.ext (by change u.val = 0; linarith)
      · have hv := congrArg Subtype.val h
        change u.val / 2 = 1 at hv
        linarith [u.property.2]
    · rcases h with h | h
      · have hv := congrArg Subtype.val h
        change 1 - u.val / 2 = 0 at hv
        linarith [u.property.2]
      · have hv := congrArg Subtype.val h
        change 1 - u.val / 2 = 1 at hv
        exact Subtype.ext (by change u.val = 0; linarith)
  · rintro rfl
    cases b
    · exact Or.inl (bandDepth_zero false)
    · exact Or.inr (bandDepth_zero true)

end Bolza.CutMeshPlanarNormalBandDepth
