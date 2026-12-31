/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyCuffCylinder
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesCollarCoordinates

open Set Topology
open PaperSkeleton.BersDraft
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial)

private def signedWidth (r : ℝ) (b : Bool) : ℝ := if b then r else -r

private theorem abs_signedWidth {r : ℝ} (hr : 0 < r) (b : Bool) :
    |signedWidth r b| = r := by
  cases b
  · exact (abs_neg r).trans (abs_of_pos hr)
  · exact abs_of_pos hr

private theorem signedWidth_ne {r : ℝ} (hr : 0 < r) (b : Bool) : signedWidth r b ≠ 0 := by
  intro he
  have ha := abs_signedWidth hr b
  rw [he, abs_zero] at ha
  exact hr.ne' ha.symm

/-- The two closed half collars, parametrized starting at their common core. -/
@[no_expose] def halfRadius {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool)
    (t : unitInterval) : Radial :=
  ⟨signedWidth r b * t.val, abs_lt.mp (show |signedWidth r b * t.val| < 2 from by
    rw [abs_mul, abs_signedWidth hr b, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_right hr.le t.property.2).trans_lt hr₂)⟩

theorem halfRadius_continuous {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool) :
    Continuous (halfRadius hr hr₂ b) :=
  (continuous_const.mul continuous_subtypeVal).subtype_mk _

theorem halfRadius_injective {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool) :
    Function.Injective (halfRadius hr hr₂ b) := by
  intro s t h
  have he := congrArg (fun p : Radial => p.val) h
  change signedWidth r b * s.val = signedWidth r b * t.val at he
  exact Subtype.ext (mul_left_cancel₀ (signedWidth_ne hr b) he)

theorem halfRadius_zero {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool) :
    halfRadius hr hr₂ b 0 = CutTopologyCuffCylinder.center :=
  Subtype.ext (mul_zero _)

theorem halfRadius_abs_le {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (b : Bool) (t : unitInterval) :
    |(halfRadius hr hr₂ b t).val| ≤ r := by
  change |signedWidth r b * t.val| ≤ r
  rw [abs_mul, abs_signedWidth hr b, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right hr.le t.property.2

/-- The two closed halves exhaust the band of absolute radius at most r. -/
theorem exists_halfRadius_eq {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) (s : Radial)
    (hs : |s.val| ≤ r) : ∃ (b : Bool) (t : unitInterval), halfRadius hr hr₂ b t = s := by
  let t : unitInterval :=
    ⟨|s.val| / r, div_nonneg (abs_nonneg _) hr.le, (div_le_one hr).mpr hs⟩
  have he : r * t.val = |s.val| := by
    change r * (|s.val| / r) = |s.val|
    rw [mul_comm, div_mul_cancel₀ _ hr.ne']
  by_cases h : 0 ≤ s.val
  · exact ⟨true, t, Subtype.ext (he.trans (abs_of_nonneg h))⟩
  · refine ⟨false, t, Subtype.ext ?_⟩
    change -r * t.val = s.val
    rw [neg_mul, he, abs_of_neg (lt_of_not_ge h), neg_neg]

end Bolza.G4TorusSidesCollarCoordinates
