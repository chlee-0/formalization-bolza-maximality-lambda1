/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleImage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberSlit

open Set Metric
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleImage

/-- A chamber frontier missing a point of the round rim has its own
point off that rim. The latter can serve as a slit for every cuff arc. -/
theorem exists_chamber_slit_off_rim {S : Set ℂ}
    (A : UnitAddCircle ≃ₜ ↥(frontier S)) {w : ℂ}
    (hw : w ∈ sphere (0 : ℂ) 1) (hmiss : w ∉ frontier S) :
    ∃ z : ↥(frontier S), z.val ∉ sphere (0 : ℂ) 1 := by
  by_contra! h
  let B : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let f : ℂ → ℂ := id
  have hs : f '' frontier S ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact h ⟨x, hx⟩
  have he := image_eq_of_circle_inclusion A B f continuous_id
    (fun _ _ _ _ eq => eq) hs
  have hw' : w ∈ f '' frontier S := by rw [he]; exact hw
  obtain ⟨x, hx, hval⟩ := hw'
  exact hmiss ((show x = w from hval) ▸ hx)

end Bolza.CutMeshPlanarNormalChamberSlit
