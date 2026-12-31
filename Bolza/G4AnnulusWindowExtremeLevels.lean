/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalBandHalfPatches
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusWindowExtremeLevels

open Set
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalLevelWindow

/-- The two window endpoints are exactly the two transverse band ends.
The order is allowed to reverse when the original slots reverse their
orientation relative to the band levels. -/
theorem window_endpoints_are_extreme_levels {r : ℝ} (hr : 0 < r)
    (L : LevelInterval r ≃ₜ QuarterWindow) :
    let l : QuarterWindow := ⟨1 / 4, le_rfl, by norm_num⟩
    let h : QuarterWindow := ⟨3 / 4, by norm_num, le_rfl⟩
    ∃ s : Bool, L.symm l = extremeLevel hr s ∧ L.symm h = extremeLevel hr (!s) := by
  let l : QuarterWindow := ⟨1 / 4, le_rfl, by norm_num⟩
  let h : QuarterWindow := ⟨3 / 4, by norm_num, le_rfl⟩
  let f (x : QuarterWindow) := (L.symm x).val
  letI quarterEndsOrdered : Fact ((1 / 4 : ℝ) ≤ 3 / 4) := ⟨by norm_num⟩
  have hc : Continuous f := continuous_subtypeVal.comp L.symm.continuous
  have hi : Function.Injective f := fun _ _ he => L.symm.injective (Subtype.ext he)
  have hlo (x : QuarterWindow) : l ≤ x := x.property.1
  have hhi (x : QuarterWindow) : x ≤ h := x.property.2
  have hmin (x : QuarterWindow) (hx : ∀ y, f x ≤ f y) :
      L.symm x = extremeLevel hr false := by
    have hle := hx (L (extremeLevel hr false))
    change (L.symm x).val ≤ (L.symm (L (extremeLevel hr false))).val at hle
    rw [L.symm_apply_apply] at hle
    apply Subtype.ext
    exact le_antisymm hle (L.symm x).property.1
  have hmax (x : QuarterWindow) (hx : ∀ y, f y ≤ f x) :
      L.symm x = extremeLevel hr true := by
    have hle := hx (L (extremeLevel hr true))
    change (L.symm (L (extremeLevel hr true))).val ≤ (L.symm x).val at hle
    rw [L.symm_apply_apply] at hle
    apply Subtype.ext
    exact le_antisymm (L.symm x).property.2 hle
  rcases hc.strictMono_of_inj_boundedOrder' hi with hm | hm
  · exact ⟨false, hmin l (fun x => hm.monotone (hlo x)), hmax h (fun x => hm.monotone (hhi x))⟩
  · exact ⟨true, hmax l (fun x => hm.antitone (hlo x)), hmin h (fun x => hm.antitone (hhi x))⟩

end Bolza.G4AnnulusWindowExtremeLevels
