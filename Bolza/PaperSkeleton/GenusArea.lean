/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.Model
public import Bolza.ThinPartCellCW

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.GenusArea
open Model Topology MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

local notation "P" => 𝓘(ℝ, Plane)

/-- The volume transport uses the original source topology throughout. -/
theorem area_eq_native (X : Surface) :
    area X = (ThinPartAmbientVolume.metricVolume X.group X.disjoint Set.univ).toReal := by
  unfold area Model.volume
  rw [ThinPartSourceAtlasVolume.atlasVolume_eq X.group X.disjoint X.projection
    X.quotient X.projection_eq X.localDiffeo X.pullback]
  change ((ThinPartSourceVolume.metricVolume X.group X.disjoint X.quotient) Set.univ).toReal = _
  rw [ThinPartSourceVolume.total_volume X.group X.disjoint X.projection X.quotient
    X.projection_eq X.localDiffeo X.pullback]

/-- Physical atlas area on the installed source, with no area input. -/
theorem area_ge_four_pi (X : Surface) : 4 * Real.pi ≤ area X := by
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  rw [area_eq_native X]
  exact ThinPartNativeAreaThin.native_area_ge_four_pi X.group X.disjoint X.orientation

/-- The actual CW cell count converts the source area formula into the genus formula. -/
theorem area_of_genus (X : Surface) (g : ℕ) (h : HasGenus X g) :
    area X = 4 * Real.pi * ((g : ℝ) - 1) := by
  letI : CompactSpace (Ambient X.group) := X.quotient.symm.compactSpace
  let c := UpperHalfPlane.I
  let K := ThinPartCellCW.nativeCW X.group X.disjoint c
  have hEuler := h (Ambient X.group) X.quotient K
    (ThinPartCellCW.cellIndex_finite X.group X.disjoint c)
    (fun n => inferInstanceAs (IsEmpty Empty))
  change (Nat.card (ThinPartJunctionStars.quotientJunctions X.group c) : ℤ) -
    Nat.card (ThinPartCellGluing.edges X.group c) + Nat.card Unit = _ at hEuler
  rw [show Nat.card Unit = 1 by simp [Nat.card_eq_fintype_card]] at hEuler
  have hEulerR :
      (Nat.card (ThinPartJunctionStars.quotientJunctions X.group c) : ℝ) -
        Nat.card (ThinPartCellGluing.edges X.group c) + 1 = 2 - 2 * (g : ℝ) := by
    exact_mod_cast hEuler
  rw [area_eq_native X, ThinPartCellAreaCount.quotient_area_edges_vertices X.group X.disjoint c]
  linear_combination -2 * Real.pi * hEulerR

theorem genus_ge_two (X : Surface) (g : ℕ) (hg : HasGenus X g) : 2 ≤ g := by
  have ha := area_ge_four_pi X
  rw [area_of_genus X g hg] at ha
  have hp : 0 < 4 * Real.pi := by positivity
  have h : 2 ≤ (g : ℝ) := by
    have h' : (1 : ℝ) ≤ (g : ℝ) - 1 :=
      le_of_mul_le_mul_left (by simpa only [mul_one] using ha) hp
    linarith
  exact_mod_cast h

end Bolza.PaperSkeleton.GenusArea
