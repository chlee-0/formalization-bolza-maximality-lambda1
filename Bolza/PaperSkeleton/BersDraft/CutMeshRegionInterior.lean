/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonInteriorDomain
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyCutCore CutTopologyDirichletChambers CutTopologyPolygonBoundary
open CutTopologyPolygonCollarSign
open ThinPartNativeHalfspaces ThinPartCellRadial
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open MetricPants.LiftedSupports (orientedScore)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

private theorem wall_score_ne_zero {z : ℍ} (hz : z ∈ cellWithoutCuffs c x) (i : CellWall A x) :
    affineScore (wall i) (coordinates z) ≠ 0 := by
  intro he
  rw [cellWithoutCuffs_eq A x] at hz
  exact hz.2 (mem_iUnion.mpr ⟨i, (carrier_iff_equation (wall i) z).mpr he⟩)

private theorem mul_nonneg_iff_of_same_test {a b t d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) (ha' : 0 ≤ a * t) (hb' : 0 ≤ b * t) :
    0 ≤ a * d ↔ 0 ≤ b * d := by
  have h (r : ℝ) (hr : r ≠ 0) (hp : 0 ≤ r * t) : 0 ≤ r * d ↔ 0 ≤ d * t := by
    have hp' : 0 < r * t := lt_of_le_of_ne hp (mul_ne_zero hr ht).symm
    calc
      0 ≤ r * d ↔ 0 ≤ (r * d) * (t * t) :=
        (mul_nonneg_iff_of_pos_right (mul_self_pos.mpr ht)).symm
      _ ↔ 0 ≤ (r * t) * (d * t) := by rw [show (r * d) * (t * t) = (r * t) * (d * t) by ring]
      _ ↔ 0 ≤ d * t := mul_nonneg_iff_of_pos_left hp'
  exact (h a ha ha').trans (h b hb hb').symm

/-- A lift in the interior of one sign region can belong to a second
closed sign region only when the regions coincide. -/
theorem weakRegion_eq_of_interior_contact {z w u : ℍ}
    (hz : z ∈ cellWithoutCuffs c x) (hw : w ∈ cellWithoutCuffs c x)
    (hu : coordinates u ∈ interior (weakRegion A x z))
    (hv : coordinates u ∈ weakRegion A x w) :
    weakRegion A x z = weakRegion A x w := by
  have hu' : coordinates u ∈ weakRegion A x z := interior_subset hu
  have huCell : u ∈ cellWithoutCuffs c x :=
    ⟨(coordinates_mem_cell X.group x u).mp hu'.1,
      projection_mem_cuffComplement_of_coordinates_mem_interior hz hu⟩
  have hs (i : CellWall A x) (y : ThinPartFermi.Plane) :
      0 ≤ orientedScore z (wall i) y ↔ 0 ≤ orientedScore w (wall i) y :=
    mul_nonneg_iff_of_same_test (wall_score_ne_zero hz i) (wall_score_ne_zero hw i)
      (wall_score_ne_zero huCell i) (mem_iInter.mp hu'.2 i) (mem_iInter.mp hv.2 i)
  ext y
  simp only [weakRegion, mem_inter_iff, mem_iInter, mem_setOf_eq]
  exact and_congr Iff.rfl (forall_congr' fun i => hs i y)

end Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior
