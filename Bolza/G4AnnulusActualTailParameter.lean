/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusForestSlotCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualTailParameter

open Set
open CutMeshPlanarNormalLevelWindow G4AnnulusForestSlotCoordinates

/-- Traverse the original tail from its window corner to its flag. -/
def tailParameter : Bool → unitInterval → unitInterval
  | false, t => ⟨(1 - t.val) / 4, by linarith only [t.property.2], by linarith only [t.property.1]⟩
  | true, t => ⟨(3 + t.val) / 4, by linarith only [t.property.1], by linarith only [t.property.2]⟩

theorem tailParameter_continuous (side : Bool) : Continuous (tailParameter side) := by
  cases side
  · exact ((continuous_const.sub continuous_subtypeVal).div_const (4 : ℝ)).subtype_mk _
  · exact ((continuous_const.add continuous_subtypeVal).div_const (4 : ℝ)).subtype_mk _

theorem tailParameter_corner (side : Bool) : tailParameter side 0 = windowParameter (tailCorner side) := by
  cases side <;> apply Subtype.ext
  · change (1 - (0 : ℝ)) / 4 = 1 / 4
    norm_num
  · change (3 + (0 : ℝ)) / 4 = 3 / 4
    norm_num

theorem tailParameter_end (side : Bool) : tailParameter side 1 = if side then 1 else 0 := by
  cases side <;> apply Subtype.ext
  · change (1 - (1 : ℝ)) / 4 = 0
    norm_num
  · change (3 + (1 : ℝ)) / 4 = 1
    norm_num

theorem tailParameter_off_window (side : Bool) {t : unitInterval} (ht : t ≠ 0)
    (v : QuarterWindow) : tailParameter side t ≠ windowParameter v := by
  intro h
  have ht' : 0 < t.val := lt_of_le_of_ne t.property.1
    (fun he => ht (Subtype.ext he.symm))
  have he := congrArg (fun u : unitInterval => u.val) h
  cases side
  · change (1 - t.val) / 4 = v.val at he
    linarith only [ht', v.property.1, he]
  · change (3 + t.val) / 4 = v.val at he
    linarith only [ht', v.property.2, he]

end Bolza.G4AnnulusActualTailParameter
