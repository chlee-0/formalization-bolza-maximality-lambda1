/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshPolygonMarks
import Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletChambers
import Bolza.HyperbolicPolygons.Hexagon
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseRegions

open Set Model Geodesics
open CutMeshPolygonMarks CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCellRegions
open CutTopologyDirichletChambers CutTopologyPolygonBoundary
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open MetricPants.LiftedSupports (orientedScore)
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem wall_score_ne_zero_of_offCuffs {w : ℍ} (hw : w ∈ cellWithoutCuffs c x)
    (L : CellWall A x) : affineScore (wall L) (coordinates w) ≠ 0 := by
  rw [cellWithoutCuffs_eq A x] at hw
  intro h
  exact hw.2 (mem_iUnion.mpr ⟨L, (carrier_iff_equation (wall L) w).mpr h⟩)

private theorem signed_product_agrees {a b d t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0)
    (hat : 0 ≤ a * t) (hbt : 0 ≤ b * t) : (0 ≤ a * d ↔ 0 ≤ b * d) := by
  have h (r : ℝ) (hr : r ≠ 0) (hrt : 0 ≤ r * t) : 0 ≤ r * d ↔ 0 ≤ d * t := by
    have hp : 0 < r * t := lt_of_le_of_ne hrt (mul_ne_zero hr ht).symm
    calc
      0 ≤ r * d ↔ 0 ≤ (r * d) * (t * t) :=
        (mul_nonneg_iff_of_pos_right (mul_self_pos.mpr ht)).symm
      _ ↔ 0 ≤ (r * t) * (d * t) := by
        rw [show (r * d) * (t * t) = (r * t) * (d * t) by ring]
      _ ↔ 0 ≤ d * t := mul_nonneg_iff_of_pos_left hp
  exact (h a ha hat).trans (h b hb hbt).symm

/-- An off-cuff point of the closed cell selects a unique closed sign
region, including a point on the Dirichlet frontier. -/
theorem region_eq_of_offCuffs_contact (P : MarkedPolygonFamily A D x) (R S : regions A x)
    {w : ℍ} (hw : w ∈ cellWithoutCuffs c x) (hR : coordinates w ∈ R.val)
    (hS : coordinates w ∈ S.val) : R = S := by
  rw [← P.region_eq R] at hR
  rw [← P.region_eq S] at hS
  apply Subtype.ext
  rw [← P.region_eq R, ← P.region_eq S]
  ext y
  simp only [weakRegion, mem_inter_iff, mem_iInter, mem_setOf_eq]
  refine and_congr Iff.rfl (forall_congr' fun L => ?_)
  exact signed_product_agrees
    (wall_score_ne_zero_of_offCuffs (P.center R).property.1 L)
    (wall_score_ne_zero_of_offCuffs (P.center S).property.1 L)
    (wall_score_ne_zero_of_offCuffs hw L) (mem_iInter.mp hR.2 L) (mem_iInter.mp hS.2 L)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseRegions
