/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusMarkedWindowPasting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusRadialTailParameters

open Set Function
open G4AnnulusMarkedWindowPasting

/-- Radius along the lower tail, from its original endpoint to the
first middle-window point. -/
def lowerTailRadius (t : Iic quarterLeft) : unitInterval :=
  ⟨4 * t.val.val, mul_nonneg (by norm_num) t.val.property.1, by
    have ht : t.val.val ≤ (1 / 4 : ℝ) := t.property
    linarith⟩

/-- Radius along the upper tail, traversed from the second window
point to its original slot endpoint. -/
def upperTailRadius (t : Ici quarterRight) : unitInterval :=
  ⟨4 * (1 - t.val.val), mul_nonneg (by norm_num) (sub_nonneg.mpr t.val.property.2), by
    have ht : (3 / 4 : ℝ) ≤ t.val.val := t.property
    linarith⟩

theorem lowerTailRadius_properties :
    Continuous lowerTailRadius ∧ Injective lowerTailRadius ∧
      lowerTailRadius ⟨0, quarterLeft.property.1⟩ = 0 ∧
      lowerTailRadius ⟨quarterLeft, le_rfl⟩ = 1 := by
  refine ⟨(continuous_const.mul (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _,
    ?_, ?_, ?_⟩
  · intro t u h
    have he : 4 * t.val.val = 4 * u.val.val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (by linarith))
  · apply Subtype.ext
    change (4 : ℝ) * 0 = 0
    norm_num
  · apply Subtype.ext
    change (4 : ℝ) * (1 / 4) = 1
    norm_num

theorem upperTailRadius_properties :
    Continuous upperTailRadius ∧ Injective upperTailRadius ∧
      upperTailRadius ⟨quarterRight, le_rfl⟩ = 1 ∧
      upperTailRadius ⟨1, quarterRight.property.2⟩ = 0 := by
  refine ⟨(continuous_const.mul
    (continuous_const.sub (continuous_subtypeVal.comp continuous_subtypeVal))).subtype_mk _,
    ?_, ?_, ?_⟩
  · intro t u h
    have he : 4 * (1 - t.val.val) = 4 * (1 - u.val.val) := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (by linarith))
  · apply Subtype.ext
    change (4 : ℝ) * (1 - 3 / 4) = 1
    norm_num
  · apply Subtype.ext
    change (4 : ℝ) * (1 - 1) = 0
    norm_num

end Bolza.G4AnnulusRadialTailParameters
