/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalLevelWindow

open Set Topology

abbrev LevelInterval (r : ℝ) := ↥(Icc (-r) r)

abbrev QuarterWindow := ↥(Icc (1 / 4 : ℝ) (3 / 4))

def windowParameter (s : QuarterWindow) : unitInterval :=
  ⟨s.val, (by norm_num : (0 : ℝ) ≤ 1 / 4).trans s.property.1,
    s.property.2.trans (by norm_num : (3 / 4 : ℝ) ≤ 1)⟩

def levelZero {r : ℝ} (hr : 0 < r) : LevelInterval r := ⟨0, neg_nonpos.mpr hr.le, hr.le⟩

/-- The increasing affine change from the band levels to the fixed window. -/
theorem exists_level_window {r : ℝ} (hr : 0 < r) :
    ∃ E : LevelInterval r ≃ₜ QuarterWindow, StrictMono E ∧ (E (levelZero hr)).val = 1 / 2 := by
  have hd : 0 < 4 * r := mul_pos (by norm_num) hr
  let a (t : LevelInterval r) : ℝ := 1 / 2 + t.val / (4 * r)
  have ha (t : LevelInterval r) : a t ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    have hlo : -(1 / 4 : ℝ) ≤ t.val / (4 * r) :=
      (le_div_iff₀ hd).mpr (by linarith only [t.property.1])
    have hhi : t.val / (4 * r) ≤ (1 / 4 : ℝ) :=
      (div_le_iff₀ hd).mpr (by linarith only [t.property.2])
    exact ⟨by dsimp [a]; linarith only [hlo], by dsimp [a]; linarith only [hhi]⟩
  let f (t : LevelInterval r) : QuarterWindow := ⟨a t, ha t⟩
  have hfM : StrictMono f := by
    intro x y h
    have hxy : x.val < y.val := h
    change 1 / 2 + x.val / (4 * r) < 1 / 2 + y.val / (4 * r)
    linarith only [div_lt_div_of_pos_right hxy hd]
  have hfS : Function.Surjective f := by
    intro x
    have hlo : -(1 / 4 : ℝ) ≤ x.val - 1 / 2 := by linarith only [x.property.1]
    have hhi : x.val - 1 / 2 ≤ (1 / 4 : ℝ) := by linarith only [x.property.2]
    let y : LevelInterval r := ⟨(x.val - 1 / 2) * (4 * r),
      by nlinarith only [mul_le_mul_of_nonneg_right hlo hd.le],
      by nlinarith only [mul_le_mul_of_nonneg_right hhi hd.le]⟩
    refine ⟨y, Subtype.ext ?_⟩
    change 1 / 2 + ((x.val - 1 / 2) * (4 * r)) / (4 * r) = x.val
    rw [mul_div_cancel_right₀ _ hd.ne']
    ring
  have hac : Continuous a := continuous_const.add (continuous_subtypeVal.div_const _)
  letI levelsCompact : CompactSpace (LevelInterval r) := isCompact_iff_compactSpace.mp isCompact_Icc
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfM.injective, hfS⟩)
    (hac.subtype_mk _)
  refine ⟨E, hfM, ?_⟩
  change (1 / 2 : ℝ) + 0 / (4 * r) = 1 / 2
  rw [zero_div, add_zero]

/-- Reflect the transverse levels around zero. -/
def reflectLevel (r : ℝ) : LevelInterval r ≃ₜ LevelInterval r := by
  let f (x : LevelInterval r) : LevelInterval r :=
    ⟨-x.val, neg_le_neg x.property.2, by simpa only [neg_neg] using neg_le_neg x.property.1⟩
  have hInv (x : LevelInterval r) : f (f x) = x := Subtype.ext (neg_neg _)
  have hc : Continuous f := (continuous_subtypeVal.neg).subtype_mk _
  exact ⟨⟨f, f, hInv, hInv⟩, hc, hc⟩

theorem reflectLevel_strictAnti (r : ℝ) : StrictAnti (reflectLevel r) := fun _ _ h => neg_lt_neg h

theorem reflectLevel_involutive (r : ℝ) : Function.Involutive (reflectLevel r) :=
  fun _ => Subtype.ext (neg_neg _)

theorem reflectLevel_zero {r : ℝ} (hr : 0 < r) : reflectLevel r (levelZero hr) = levelZero hr :=
  Subtype.ext neg_zero

end Bolza.CutMeshPlanarNormalLevelWindow
