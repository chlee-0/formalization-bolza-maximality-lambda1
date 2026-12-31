/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyRegionCenters

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCellRegions

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletCuffs CutTopologyDirichletChambers
open CutTopologyPolygonBoundary CutTopologyRegionCenters
open ThinPartNativeHalfspaces ThinPartCellRadial
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open MetricPants.LiftedSupports (orientedScore)
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

/-- Actual interior centers for weak sign regions in the Dirichlet cell. -/
def centers (A : CuffAxes c) (x : ℍ) : Set ℍ :=
  {z | z ∈ cellWithoutCuffs c x ∧ coordinates z ∈ interior (weakRegion A x z)}

/-- Realized sign regions, with equal closed regions counted only once. -/
def regions (A : CuffAxes c) (x : ℍ) : Set (Set Plane) :=
  range (fun z : centers A x => weakRegion A x z.val)

private theorem base_score_ne_zero {A : CuffAxes c} {x z : ℍ}
    (hz : z ∈ cellWithoutCuffs c x) (p : CellWall A x) :
    affineScore (wall p) (coordinates z) ≠ 0 := by
  intro h
  rw [cellWithoutCuffs_eq A x] at hz
  exact hz.2 (mem_iUnion.mpr ⟨p, (carrier_iff_equation (wall p) z).mpr h⟩)

/-- Only finitely many sign regions are realized. Each is determined by
the signs of the finitely many lifted cuff equations at its center. -/
theorem regions_finite (A : CuffAxes c) (x : ℍ) : (regions A x).Finite := by
  classical
  letI finiteWalls : Finite (CellWall A x) := (dirichlet_meetingCuffs_finite A x).to_subtype
  let R (b : CellWall A x → Bool) : Set Plane :=
    coordinateCell X.group x ∩ ⋂ p : CellWall A x,
      {y | if b p = true then 0 ≤ affineScore (wall p) y else affineScore (wall p) y ≤ 0}
  apply (finite_range R).subset
  rintro _ ⟨z, rfl⟩
  let b (p : CellWall A x) := if 0 < affineScore (wall p) (coordinates z.val) then true else false
  refine ⟨b, ?_⟩
  have h (p : CellWall A x) :
      {y | if b p = true then 0 ≤ affineScore (wall p) y else affineScore (wall p) y ≤ 0} =
      {y | 0 ≤ orientedScore z.val (wall p) y} := by
    ext y
    change (if b p = true then 0 ≤ affineScore (wall p) y else affineScore (wall p) y ≤ 0) ↔
      0 ≤ affineScore (wall p) (coordinates z.val) * affineScore (wall p) y
    by_cases hp : 0 < affineScore (wall p) (coordinates z.val)
    · have hb : b p = true := if_pos hp
      rw [if_pos hb]
      exact (mul_nonneg_iff_of_pos_left hp).symm
    · have hlt := lt_of_le_of_ne (le_of_not_gt hp) (base_score_ne_zero z.property.1 p)
      have hb : b p ≠ true := by simp [b, hp]
      rw [if_neg hb]
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hlt.le, fun hh =>
        le_of_not_gt fun hy => (not_le_of_gt (mul_neg_of_neg_of_pos hlt hy)) hh⟩
  change coordinateCell X.group x ∩ _ = coordinateCell X.group x ∩ _
  rw [iInter_congr h]

/-- Interior-centered sign regions cover the entire closed cell. -/
theorem regions_cover (A : CuffAxes c) (x : ℍ) :
    (⋃ R : regions A x, R.val) = coordinateCell X.group x := by
  apply Set.Subset.antisymm
  · apply iUnion_subset
    rintro ⟨_, z, rfl⟩
    exact inter_subset_left
  · intro y hy
    obtain ⟨z, hz, hz', hym⟩ := exists_region_center_of_mem_cell A x hy
    exact mem_iUnion.mpr ⟨⟨weakRegion A x z, mem_range_self (⟨z, hz, hz'⟩ : centers A x)⟩, hym⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyCellRegions
