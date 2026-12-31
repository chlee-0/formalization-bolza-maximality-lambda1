/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces
import Bolza.PaperSkeleton.BersDraft.CutTopologyStrictSigns
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyRegionCenters

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletCuffs CutTopologyDirichletChambers
open CutTopologyPolygonBoundary CutTopologyActiveFaces CutTopologyStrictSigns
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartCellRadial
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open MetricPants.LiftedSupports (orientedScore)
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

private theorem continuous_affineScore (L : GeodesicLine) : Continuous (affineScore L) :=
  ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const

private theorem exists_ne_zero_score (L : GeodesicLine) : ∃ r : Plane, affineScore L r ≠ 0 := by
  by_contra! h
  have h₀ := h (0, 0)
  have h₁ := h (1, 0)
  have h₂ := h (0, 1)
  simp only [affineScore, mul_zero, mul_one, zero_add, add_zero] at h₀ h₁ h₂
  have hr : L.outward.1 = 0 := by linarith
  have ht : L.outward.2.1 = L.outward.2.2 := by linarith
  have hu := L.unit
  change L.outward.1 * L.outward.1 + L.outward.2.1 * L.outward.2.1 -
    L.outward.2.2 * L.outward.2.2 = 1 at hu
  rw [hr, ht] at hu
  linarith

private theorem score_ne_zero_of_cellWithoutCuffs {z : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    (p : CellWall A x) : affineScore (wall p) (coordinates z) ≠ 0 := by
  intro h
  rw [cellWithoutCuffs_eq A x] at hz
  exact hz.2 (mem_iUnion.mpr ⟨p, (carrier_iff_equation (wall p) z).mpr h⟩)

/-- A center in the original cell interior away from the cuffs is also
in the interior of its signed region. -/
theorem coordinates_mem_weakRegion_interior {z : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    (hi : coordinates z ∈ interior (coordinateCell X.group x)) :
    coordinates z ∈ interior (weakRegion A x z) := by
  letI finiteWalls : Finite (CellWall A x) := (dirichlet_meetingCuffs_finite A x).to_subtype
  let U := interior (coordinateCell X.group x) ∩ ⋂ p : CellWall A x, {y | 0 < orientedScore z (wall p) y}
  have hU : IsOpen U := isOpen_interior.inter (isOpen_iInter_of_finite fun p =>
    isOpen_lt continuous_const (continuous_const.mul (continuous_affineScore (wall p))))
  have hsub : U ⊆ weakRegion A x z := by
    intro y hy
    exact ⟨interior_subset hy.1, mem_iInter.mpr fun p =>
      (show 0 < orientedScore z (wall p) y from mem_iInter.mp hy.2 p).le⟩
  apply interior_maximal hsub hU
  exact ⟨hi, mem_iInter.mpr fun p => mul_self_pos.mpr (score_ne_zero_of_cellWithoutCuffs hz p)⟩

/-- Every point of the closed Dirichlet cell belongs to a weak sign region
with a center strictly inside that region and away from the cuffs. -/
theorem exists_region_center_of_mem_cell (A : CuffAxes c) (x : ℍ) {y : Plane}
    (hy : y ∈ coordinateCell X.group x) :
    ∃ z ∈ cellWithoutCuffs c x, coordinates z ∈ interior (weakRegion A x z) ∧ y ∈ weakRegion A x z := by
  letI finiteWalls : Finite (CellWall A x) := (dirichlet_meetingCuffs_finite A x).to_subtype
  let K := coordinateCell X.group x
  have hcl : y ∈ closure (interior K) := by
    change y ∈ closure (interior (coordinates '' cell X.group x))
    rw [(cell_image_convex X.group x).closure_interior_eq_closure_of_nonempty_interior
      ⟨coordinates x, center_interior X.group X.disjoint x⟩]
    exact subset_closure hy
  have hd (p : CellWall A x) : Dense {y | affineScore (wall p) y ≠ 0} := by
    obtain ⟨r, hr⟩ := exists_ne_zero_score (wall p)
    exact dense_ne_zero_of_affine _ (score_affine_two (wall p)) hr
  obtain ⟨q, hq, hs⟩ := exists_strict_signs_near K (fun p : CellWall A x => affineScore (wall p))
    (fun p => continuous_affineScore (wall p)) hd hcl
  have hqK : q ∈ coordinates '' cell X.group x := interior_subset hq
  obtain ⟨z, hz, rfl⟩ := hqK
  have hzC : z ∈ cellWithoutCuffs c x := by
    rw [cellWithoutCuffs_eq A x]
    refine ⟨hz, ?_⟩
    intro hm
    obtain ⟨p, hp⟩ := mem_iUnion.mp hm
    exact (hs p).1 ((carrier_iff_equation (wall p) z).mp hp)
  exact ⟨z, hzC, coordinates_mem_weakRegion_interior hzC hq, hy, mem_iInter.mpr fun p => (hs p).2⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyRegionCenters
