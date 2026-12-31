/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4TorusSidesDiskChord
import Bolza.G4AnnulusFiniteCrosscut
import Bolza.G4AnnulusEqualRimDetour

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4TorusSidesDiskPositionBound

open Set Metric TauCeti
open G4TorusSidesCrosscutRim G4TorusSidesDiskChord
open G4AnnulusFiniteCrosscut G4AnnulusEqualRimDetour

/-- A crosscut can be positioned with at most one open-disk contact
with the fixed chord, including when the two rim pairs coincide. -/
theorem exists_crosscut_with_single_interior_contact {a b c d : ℂ}
    (ha : a ∈ Rim) (hb : b ∈ Rim) (hc : c ∈ Rim) (hd : d ∈ Rim)
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ w : Path a b, w.IsCrosscut (ball (0 : ℂ) 1) ∧
      ((range w ∩ range (Path.segment c d)) ∩ ball (0 : ℂ) 1).Subsingleton := by
  by_cases hmarks : ({a, b} : Set ℂ) = {c, d}
  · obtain ⟨w, hw, havoid⟩ := exists_equal_rim_detour ha hb hab hmarks
    refine ⟨w, hw, ?_⟩
    intro z hz _ _
    have hzR : z ∈ Rim := by
      rcases havoid hz.1 with h | h
      · rw [h]
        exact ha
      · rw [mem_singleton_iff.mp h]
        exact hb
    exact ((mem_ball.mp hz.2).ne (mem_sphere.mp hzR)).elim
  · exact ⟨Path.segment a b, segment_is_crosscut ha hb hab,
      (chord_intersection_subsingleton ha hb hc hd hab hcd hmarks).anti inter_subset_left⟩

end Bolza.G4TorusSidesDiskPositionBound
