/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientJointDiskRimCyclicSplices
import Bolza.G4AmbientJointDiskRimCollar
import Bolza.G4AmbientJointDiskRimCollarSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimCollaredCell

open Set TauCeti
open G4AmbientJointDiskRimSpliceCells (SectorPath)
open G4AmbientJointDiskRimCollar (exists_collar_crosscut)
open G4AmbientJointDiskRimCollarSides (collar_sides)
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Domain (inside)

/-- The pushed arc in one sector and the exact closed pieces it cuts.
The inner piece retains the old boundary trace of the band. -/
structure CollaredCell {W T : Set ℂ} {a b : ℂ} (D : SectorPath W T a b) where
  arc : Path a b
  cut : arc.IsCrosscut (inside D.rim)
  inWindow : range arc ⊆ W
  outerBank : Path a b
  innerJordan : IsJordanCurve (range arc ∪ range D.arc)
  outerJordan : IsJordanCurve (range arc ∪ range outerBank)
  cover : filledHull (range arc ∪ range D.arc) ∪ filledHull (range arc ∪ range outerBank) = D.hull
  meet : filledHull (range arc ∪ range D.arc) ∩ filledHull (range arc ∪ range outerBank) = range arc
  innerTrace : filledHull (range arc ∪ range D.arc) ∩ D.rim = range D.arc
  outerTrace : filledHull (range arc ∪ range outerBank) ∩ range D.arc ⊆ range arc

/-- Push the given marked boundary path into the sector in the same
window and read the closed pieces of the resulting collar cut. -/
theorem exists_collared_cell {W T : Set ℂ} {a b : ℂ} (D : SectorPath W T a b)
    (hW : IsOpen W) : Nonempty (CollaredCell D) := by
  obtain ⟨p, hp, hW'⟩ := exists_collar_crosscut D.jordan hW D.arc D.injective D.onRim D.inWindow
  obtain ⟨q, h₀, h₁, hcover, hmeet, ht₀, ht₁⟩ :=
    collar_sides D.jordan D.arc p D.injective D.onRim hp
  exact ⟨⟨p, hp, hW', q, h₀, h₁, hcover, hmeet, ht₀, ht₁⟩⟩

/-- A pushed arc can meet the original sector rim only at its marks. -/
theorem CollaredCell.rim_hits {W T : Set ℂ} {a b : ℂ} {D : SectorPath W T a b}
    (E : CollaredCell D) : range E.arc ∩ D.rim ⊆ {a, b} := by
  intro z hz
  by_contra hn
  have hz' : z ∈ E.arc '' Ioo (0 : unitInterval) 1 := by
    rw [Path.image_Ioo_eq_range_sdiff_endpoints E.cut.injective]
    exact ⟨hz.1, hn⟩
  obtain ⟨t, ht, rfl⟩ := hz'
  exact (E.cut.mapsTo_interior ht).2 hz.2

theorem CollaredCell.arc_subset_hull {W T : Set ℂ} {a b : ℂ}
    {D : SectorPath W T a b} (E : CollaredCell D) : range E.arc ⊆ D.hull := by
  have hc : closure (inside D.rim) = D.hull := D.jordan.closure_filledHull_sdiff
  exact E.cut.range_subset_closure.trans hc.subset

/-- Away from the two marks, the pushed arc lies in the open sector. -/
theorem CollaredCell.range_cases {W T : Set ℂ} {a b : ℂ}
    {D : SectorPath W T a b} (E : CollaredCell D) {z : ℂ} (hz : z ∈ range E.arc) :
    z ∈ inside D.rim ∨ z = a ∨ z = b := by
  by_cases he : z ∈ ({a, b} : Set ℂ)
  · exact Or.inr he
  · have hz' : z ∈ E.arc '' Ioo (0 : unitInterval) 1 := by
      rw [Path.image_Ioo_eq_range_sdiff_endpoints E.cut.injective]
      exact ⟨hz, he⟩
    obtain ⟨t, ht, rfl⟩ := hz'
    exact Or.inl (E.cut.mapsTo_interior ht)

end Bolza.G4AmbientJointDiskRimCollaredCell
