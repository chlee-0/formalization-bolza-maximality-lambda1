/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs
import Mathlib.Tactic.Tauto

@[expose] public section

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.HoleLocation

open Set TauCeti
open Domain Inputs

variable (P : PlanarPantSeams)

private theorem inside_hole₁_disjoint_seams : Disjoint (inside P.C₁) P.seamTrace := by
  refine Set.disjoint_left.mpr fun z hh hm => ?_
  rcases P.seamTrace_subset hm with hu | h₀ | h₁ | h₂
  · exact hu.2 (Or.inl hh.1)
  · exact Set.disjoint_left.mp P.cuff₀_disjoint_hole₁ (P.feet₀_subset h₀) hh.1
  · exact hh.2 (P.feet₁_subset h₁)
  · exact Set.disjoint_left.mp P.holes_disjoint hh.1 (subset_filledHull (P.feet₂_subset h₂))

private theorem inside_hole₂_disjoint_seams : Disjoint (inside P.C₂) P.seamTrace := by
  refine Set.disjoint_left.mpr fun z hh hm => ?_
  rcases P.seamTrace_subset hm with hu | h₀ | h₁ | h₂
  · exact hu.2 (Or.inr hh.1)
  · exact Set.disjoint_left.mp P.cuff₀_disjoint_hole₂ (P.feet₀_subset h₀) hh.1
  · exact Set.disjoint_left.mp P.holes_disjoint (subset_filledHull (P.feet₁_subset h₁)) hh.1
  · exact hh.2 (P.feet₂_subset h₂)

theorem inside_hole₁_subset :
    inside P.C₁ ⊆ inside P.C₀ \
      (P.seamTrace ∪ (range (P.cuff₁.arc false) ∪ range (P.cuff₂.arc false))) := by
  refine fun z hz => ⟨P.hole₁_subset hz.1, ?_⟩
  rintro (hm | h₁ | h₂)
  · exact Set.disjoint_left.mp (inside_hole₁_disjoint_seams P) hz hm
  · exact hz.2 (P.cuff₁.range_subset false h₁)
  · exact Set.disjoint_left.mp P.holes_disjoint hz.1 (subset_filledHull (P.cuff₂.range_subset false h₂))

theorem inside_hole₂_subset :
    inside P.C₂ ⊆ (inside P.C₀ \
      (P.seamTrace ∪ (range (P.cuff₁.arc false) ∪ range (P.cuff₂.arc false)))) \ filledHull P.C₁ := by
  refine fun z hz => ⟨⟨P.hole₂_subset hz.1, ?_⟩, fun h₁ => ?_⟩
  · rintro (hm | h₁ | h₂)
    · exact Set.disjoint_left.mp (inside_hole₂_disjoint_seams P) hz hm
    · exact Set.disjoint_left.mp P.holes_disjoint (subset_filledHull (P.cuff₁.range_subset false h₁)) hz.1
    · exact hz.2 (P.cuff₂.range_subset false h₂)
  · exact Set.disjoint_left.mp P.holes_disjoint h₁ hz.1

theorem sdiff_cuffs_eq :
    (((inside P.C₀ \
      (P.seamTrace ∪ (range (P.cuff₁.arc false) ∪ range (P.cuff₂.arc false)))) \
      filledHull P.C₁) \ filledHull P.C₂) =
      pantInterior P.C₀ P.C₁ P.C₂ \ P.seamTrace := by
  classical
  ext z
  have h₁ : z ∈ range (P.cuff₁.arc false) → z ∈ filledHull P.C₁ :=
    fun h => subset_filledHull (P.cuff₁.range_subset false h)
  have h₂ : z ∈ range (P.cuff₂.arc false) → z ∈ filledHull P.C₂ :=
    fun h => subset_filledHull (P.cuff₂.range_subset false h)
  simp only [pantInterior, mem_sdiff, mem_union]
  tauto

end Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.HoleLocation
